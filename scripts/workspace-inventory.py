#!/usr/bin/env python3
"""Read-only, paged inventory of one directory. Never descend into aliases."""

import argparse
import heapq
import json
import os
import stat
import subprocess
import sys
import time
from collections.abc import Iterator
from pathlib import Path

PAGE_LIMIT = 200
SECONDS = 25


def remaining(deadline: float) -> float:
    left = deadline - time.monotonic()
    if left <= 0:
        raise TimeoutError('inventory time limit reached; no page was produced')
    return left


def alias(info: os.stat_result) -> bool:
    return stat.S_ISLNK(info.st_mode) or bool(
        getattr(info, 'st_file_attributes', 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    )


def checked_directory(directory: Path) -> Path:
    if '..' in directory.parts:
        raise ValueError('parent components are not accepted; use an explicit directory')
    directory = Path(os.path.abspath(directory))
    for path in (*reversed(directory.parents), directory):
        info = path.lstat()
        if alias(info) or not stat.S_ISDIR(info.st_mode):
            raise ValueError(f'not an ordinary directory: {path}')
    return directory


def names_after(directory: Path, after: str | None, deadline: float) -> Iterator[str]:
    with os.scandir(directory) as entries:
        for entry in entries:
            remaining(deadline)
            if after is None or entry.name > after:
                yield entry.name


def git_status(directory: Path, names: list[str], deadline: float) -> tuple[Path, dict[str, tuple[str, str]]]:
    # Compare NUL-delimited paths, not quoted human-facing Git output.
    def run(*args: str, data: bytes = b'') -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(
            ['git', '--no-optional-locks', *args], cwd=directory,
            input=data, capture_output=True, timeout=remaining(deadline), check=False,
        )

    def paths(result: subprocess.CompletedProcess[bytes], ok: tuple[int, ...]) -> set[str]:
        if result.returncode not in ok:
            raise ValueError(result.stderr.decode('utf-8', 'replace').strip() or
                             f'Git returned {result.returncode}')
        return {os.fsdecode(name) for name in result.stdout.split(b'\0') if name}

    root = run('rev-parse', '--show-toplevel')
    if root.returncode != 0:
        raise ValueError(root.stderr.decode('utf-8', 'replace').strip() or 'Git root unavailable')
    git_root = Path(os.fsdecode(root.stdout.removesuffix(b'\n')))
    relative = directory.relative_to(git_root)
    prefix = relative.as_posix() + '/' if relative.parts else ''

    # Keep each Git invocation under Windows' command-line length limit.
    indexed: set[str] = set()
    changed: dict[str, str] = {}
    for start in range(0, len(names), 32):
        batch = names[start:start + 32]
        specs = ['./' + name for name in batch]
        indexed.update(paths(run('--literal-pathspecs', 'ls-files', '-z', '--cached', '--', *specs), (0,)))
        result = run('-c', 'core.fsmonitor=false', '--literal-pathspecs', 'status',
                     '--porcelain=v1', '-z', '--no-renames', '--untracked-files=no',
                     '--ignore-submodules=all', '--', *specs)
        matches = {prefix + name: name for name in batch}
        for record in paths(result, (0,)):
            # A leading status space is significant: the first two characters are XY.
            xy, separator, name = record[:2], record[2:3], record[3:]
            if len(xy) != 2 or separator != ' ' or name not in matches:
                raise ValueError(f'unexpected porcelain entry: {record!r}')
            changed[matches[name]] = xy

    others = ['./' + name for name in names if name not in indexed]
    ignored_paths = paths(run('check-ignore', '--no-index', '-z', '--stdin',
                              data=b''.join(os.fsencode(name) + b'\0' for name in others)),
                          (0, 1)) if others else set()
    ignored = {name.removeprefix('./') for name in ignored_paths}
    return git_root, {
        name: ('tracked' if name in indexed else 'ignored' if name in ignored else 'untracked',
               changed.get(name, '  '))
        for name in names
    }


def inventory(directory: Path, limit: int, after: str | None, with_git: bool) -> dict:
    if not 1 <= limit <= PAGE_LIMIT:
        raise ValueError(f'limit must be between 1 and {PAGE_LIMIT}')
    deadline = time.monotonic() + SECONDS
    directory = checked_directory(directory)
    selected = heapq.nsmallest(limit + 1, names_after(directory, after, deadline))
    entries = []
    ordinary_files = []
    for name in selected[:limit]:
        remaining(deadline)
        info = (directory / name).lstat()
        if alias(info):
            entries.append({'name': name, 'kind': 'alias'})
        elif stat.S_ISDIR(info.st_mode):
            entries.append({'name': name, 'kind': 'directory'})
        elif stat.S_ISREG(info.st_mode):
            entries.append({'name': name, 'kind': 'file', 'logical_bytes': info.st_size})
            ordinary_files.append(name)
        else:
            entries.append({'name': name, 'kind': 'other'})
    page = {
        'entries': entries,
        'next_after': selected[limit - 1] if len(selected) > limit else None,
        'page_logical_bytes': sum(row.get('logical_bytes', 0) for row in entries),
    }
    if with_git:
        git_root, states = git_status(directory, ordinary_files, deadline)
        page['git_root'] = str(git_root)
        for row in entries:
            if row['kind'] == 'file':
                row['git'], row['git_xy'] = states[row['name']]
    return page


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--limit', type=int, default=PAGE_LIMIT)
    parser.add_argument('--after', help='next_after from the previous page')
    parser.add_argument('--git', action='store_true', help='classify regular files with Git')
    args = parser.parse_args()
    try:
        page = inventory(args.directory, args.limit, args.after, args.git)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f'inventory incomplete: {error}', file=sys.stderr)
        return 2
    print(json.dumps(page, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
