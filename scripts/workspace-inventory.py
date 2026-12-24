#!/usr/bin/env python3
"""Read-only paged inventory. Never descend into aliases or Git metadata in tree mode."""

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
TREE_DEPTH_LIMIT = 6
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


def describe_entry(directory: Path, name: str, deadline: float) -> dict:
    remaining(deadline)
    info = (directory / name).lstat()
    if alias(info):
        return {'name': name, 'kind': 'alias'}
    if stat.S_ISDIR(info.st_mode):
        return {'name': name, 'kind': 'directory'}
    if stat.S_ISREG(info.st_mode):
        return {'name': name, 'kind': 'file', 'logical_bytes': info.st_size}
    return {'name': name, 'kind': 'other'}


def inventory(directory: Path, limit: int, after: str | None, with_git: bool) -> dict:
    if not 1 <= limit <= PAGE_LIMIT:
        raise ValueError(f'limit must be between 1 and {PAGE_LIMIT}')
    deadline = time.monotonic() + SECONDS
    directory = checked_directory(directory)
    selected = heapq.nsmallest(limit + 1, names_after(directory, after, deadline))
    entries = [describe_entry(directory, name, deadline) for name in selected[:limit]]
    ordinary_files = [row['name'] for row in entries if row['kind'] == 'file']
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


def tree_cursor(after: str | None, depth: int) -> tuple[str, ...]:
    if after is None:
        return ()
    parts = tuple(after.split('/'))
    if len(parts) > depth or any(part in ('', '.', '..') for part in parts):
        raise ValueError('invalid tree cursor; use next_after from a page of the same tree')
    return parts


def tree_rows(
    root: Path, cursor: tuple[str, ...], depth: int, limit: int, deadline: float,
) -> Iterator[tuple[Path, dict | None]]:
    count = 0

    def visit(directory: Path, prefix: tuple[str, ...]) -> Iterator[tuple[Path, dict | None]]:
        nonlocal count
        # Skipping the matching cursor prefix removes at most one sibling
        # per level. The other siblings each consume at least one slot.
        branch = cursor[len(prefix)] if cursor[:len(prefix)] == prefix and len(cursor) > len(prefix) else None
        directory = checked_directory(directory)
        names = (name for name in names_after(directory, None, deadline)
                 if branch is None or name >= branch)
        for name in heapq.nsmallest(limit + 2, names):
            key = (*prefix, name)
            if key <= cursor and key != cursor[:len(key)]:
                continue
            if key > cursor and count == limit:
                yield directory, None  # lookahead: don't stat another entry
                return
            row = describe_entry(directory, name, deadline)
            row['path'] = '/'.join(key)
            row['depth'] = len(key)
            if name.casefold() == '.git':
                row['pruned'] = 'git-metadata'
            elif row['kind'] == 'alias':
                row['pruned'] = 'alias'
            elif row['kind'] == 'directory' and len(key) == depth:
                row['pruned'] = 'depth-limit'
            if key > cursor:
                count += 1
                yield directory, row
            if row['kind'] == 'directory' and 'pruned' not in row:
                yield from visit(directory / name, key)

    return visit(root, ())


def inventory_tree(directory: Path, limit: int, after: str | None, with_git: bool, depth: int) -> dict:
    if not 1 <= limit <= PAGE_LIMIT:
        raise ValueError(f'limit must be between 1 and {PAGE_LIMIT}')
    if not 1 <= depth <= TREE_DEPTH_LIMIT:
        raise ValueError(f'depth must be between 1 and {TREE_DEPTH_LIMIT}')
    deadline = time.monotonic() + SECONDS
    directory = checked_directory(directory)
    if any(part.casefold() == '.git' for part in directory.parts):
        raise ValueError('tree root must be outside Git metadata')
    cursor = tree_cursor(after, depth)
    rows = []
    next_after = None
    families: dict[Path, list[dict]] = {}
    for parent, row in tree_rows(directory, cursor, depth, limit, deadline):
        if row is None:
            next_after = rows[-1]['path']
            break
        rows.append(row)
        if with_git and row['kind'] == 'file' and 'pruned' not in row:
            families.setdefault(parent, []).append(row)
    for parent, siblings in families.items():
        root, states = git_status(parent, [row['name'] for row in siblings], deadline)
        for row in siblings:
            row['git_root'] = str(root)
            row['git'], row['git_xy'] = states[row['name']]
    return {
        'tree_root': str(directory),
        'max_depth': depth,
        'entries': rows,
        'next_after': next_after,
        'page_logical_bytes': sum(row.get('logical_bytes', 0) for row in rows if 'pruned' not in row),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--limit', type=int, default=PAGE_LIMIT)
    parser.add_argument('--after', help='next_after from the previous page')
    parser.add_argument('--git', action='store_true', help='classify regular files with Git')
    parser.add_argument('--tree', action='store_true', help='list a bounded depth-first tree page')
    parser.add_argument('--depth', type=int, help='tree depth (default and maximum: 6)')
    args = parser.parse_args()
    try:
        if args.depth is not None and not args.tree:
            raise ValueError('--depth requires --tree')
        if args.tree:
            depth = TREE_DEPTH_LIMIT if args.depth is None else args.depth
            page = inventory_tree(args.directory, args.limit, args.after, args.git, depth)
        else:
            page = inventory(args.directory, args.limit, args.after, args.git)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f'inventory incomplete: {error}', file=sys.stderr)
        return 2
    print(json.dumps(page, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
