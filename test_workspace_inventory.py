"""Regression tests for the paged inventory CLI."""

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).parent / 'scripts/workspace-inventory.py'


class WorkspaceInventoryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()

    def cli(self, directory, *args):
        return subprocess.run(
            [sys.executable, '-B', str(SCRIPT), str(directory), *args],
            capture_output=True, text=True, timeout=30, check=False,
        )

    def page(self, directory, *args):
        result = self.cli(directory, *args)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def test_pagination_never_counts_subtree_sizes(self):
        (self.root / 'a').write_bytes(b'123')
        (self.root / 'b').mkdir()
        (self.root / 'b' / 'nested').write_bytes(b'4567')
        (self.root / '原始资料').write_bytes(b'8')
        first = self.page(self.root, '--limit', '2')
        self.assertEqual(first, {'entries': [
            {'name': 'a', 'kind': 'file', 'logical_bytes': 3},
            {'name': 'b', 'kind': 'directory'},
        ], 'next_after': 'b', 'page_logical_bytes': 3})
        second = self.page(self.root, '--limit', '2', '--after', first['next_after'])
        self.assertEqual([r['name'] for r in second['entries']], ['原始资料'])
        self.assertIsNone(second['next_after'])
        self.assertEqual(second['page_logical_bytes'], 1)

    def test_alias_is_not_followed_even_when_in_explicit_input(self):
        target = self.root / 'target'
        target.mkdir()
        (target / 'child').mkdir()
        link = self.root / 'link'
        if sys.platform == 'win32':
            result = subprocess.run(['cmd.exe', '/d', '/c', 'mklink', '/J',
                                     str(link), str(target)], capture_output=True, timeout=5, check=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.addCleanup(link.rmdir)
        else:
            link.symlink_to(target, target_is_directory=True)
        self.assertIn({'name': 'link', 'kind': 'alias'}, self.page(self.root)['entries'])
        rows = {row['path']: row for row in self.page(self.root, '--tree')['entries']}
        self.assertEqual(rows['link']['pruned'], 'alias')
        self.assertNotIn('link/child', rows)
        self.assertIn('target/child', rows)
        for path in (link, link / 'child', link / '..'):
            result = self.cli(path)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(result.stdout, '')

    @unittest.skipUnless(shutil.which('git'), 'Git not available')
    def test_git_in_subdirectory_separates_three_states(self):
        def git(*args):
            subprocess.run(['git', *args], cwd=self.root, capture_output=True, check=True, timeout=5)

        git('init', '-q')
        directory = self.root / 'sub'
        directory.mkdir()
        (self.root / '.gitignore').write_text('scratch\n', encoding='utf-8')
        for name in ['原始资料', 'work', 'scratch']:
            (directory / name).touch()
        git('add', '--', 'sub/原始资料')
        rows = self.page(directory, '--git')['entries']
        self.assertEqual({row['name']: row['git'] for row in rows},
                         {'原始资料': 'tracked', 'work': 'untracked', 'scratch': 'ignored'})

    @unittest.skipUnless(shutil.which('git'), 'Git not available')
    def test_literal_names_not_patterns(self):
        def git(*args):
            subprocess.run(['git', *args], cwd=self.root, capture_output=True, check=True, timeout=5)

        git('init', '-q')
        (self.root / '.gitignore').write_text(r'\[scratch\]' + '\n', encoding='utf-8')
        for name in ('a', '[a]', '[scratch]'):
            (self.root / name).touch()
        git('add', '--', 'a')
        rows = self.page(self.root, '--git')['entries']
        states = {row['name']: row['git'] for row in rows if row['kind'] == 'file'}
        self.assertEqual(states['a'], 'tracked')
        self.assertEqual(states['[a]'], 'untracked')
        self.assertEqual(states['[scratch]'], 'ignored')

    @unittest.skipUnless(shutil.which('git'), 'Git not available')
    def test_long_names_across_git_batches(self):
        subprocess.run(['git', 'init', '-q'], cwd=self.root, check=True, timeout=5)
        names = [f'{i:03d}-' + 'x' * 160 for i in range(200)]
        for name in names:
            (self.root / name).touch()
        selected = [names[i] for i in (0, 32, 99, 199)]
        subprocess.run(['git', 'add', '--', *selected], cwd=self.root, check=True, timeout=5)
        rows = self.page(self.root, '--git', '--after', '.git')['entries']
        self.assertEqual([row['name'] for row in rows], names)
        self.assertEqual([row['name'] for row in rows if row['git'] == 'tracked'], selected)

    @unittest.skipUnless(shutil.which('git'), 'Git not available')
    def test_git_owner_and_changes_for_literal_existing_files(self):
        def git(*args, cwd=self.root):
            subprocess.run(['git', *args], cwd=cwd, capture_output=True, check=True, timeout=5)

        git('init', '-q')
        directory = self.root / '子目录'
        directory.mkdir()
        files = ('原稿.txt', '[草稿].txt', 'restored.txt', 'untouched.txt')
        for name in files:
            (directory / name).write_text('old\n', encoding='utf-8')
        git('add', '-A')
        git('-c', 'user.name=Test', '-c', 'user.email=test@example.invalid', 'commit', '-qm', 'base')
        (directory / files[0]).write_text('staged\n', encoding='utf-8')
        git('add', '--', files[0], cwd=directory)
        (directory / files[0]).write_text('now different\n', encoding='utf-8')
        (directory / files[1]).write_text('unstaged\n', encoding='utf-8')
        git('rm', '-f', '--', files[2], cwd=directory)
        (directory / files[2]).write_text('new research\n', encoding='utf-8')

        page = self.page(directory, '--git')
        self.assertEqual(Path(page['git_root']), self.root)
        states = {row['name']: (row['git'], row['git_xy']) for row in page['entries']}
        self.assertEqual(states, {
            files[0]: ('tracked', 'MM'),
            files[1]: ('tracked', ' M'),
            files[2]: ('untracked', 'D '),
            files[3]: ('tracked', '  '),
        })

    @unittest.skipUnless(shutil.which('git'), 'Git not available')
    def test_nested_repo_root_is_reported_even_on_a_directory_only_page(self):
        nested = self.root / 'nested'
        nested.mkdir()
        for directory in (self.root, nested):
            subprocess.run(['git', 'init', '-q'], cwd=directory, check=True, timeout=5)
        (nested / 'empty').mkdir()
        page = self.page(nested, '--git', '--after', '.git')
        self.assertEqual(Path(page['git_root']), nested)
        self.assertEqual(page['entries'], [{'name': 'empty', 'kind': 'directory'}])

    def test_tree_pages_preserve_depth_first_order_and_complete_bytes(self):
        for name, data in [('a/x/hidden', b'123456'), ('a/z', b'12'), ('a-plain', b'345'),
                           ('b/document', b'6789'), ('原始资料', b'0')]:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        (self.root / '.git').mkdir()
        (self.root / '.git' / 'private').write_bytes(b'ignored')
        cursor = None
        rows = []
        total = 0
        for _ in range(12):
            options = ['--tree', '--depth', '2', '--limit', '1']
            if cursor is not None:
                options += ['--after', cursor]
            page = self.page(self.root, *options)
            self.assertEqual(page['max_depth'], 2)
            rows.extend(page['entries'])
            total += page['page_logical_bytes']
            cursor = page['next_after']
            if cursor is None:
                break
        self.assertIsNone(cursor)
        self.assertEqual([row['path'] for row in rows],
                         ['.git', 'a', 'a/x', 'a/z', 'a-plain', 'b', 'b/document', '原始资料'])
        self.assertEqual(rows[0]['pruned'], 'git-metadata')
        self.assertEqual(rows[2]['pruned'], 'depth-limit')
        self.assertEqual(total, 10)

    def test_tree_page_limit_and_later_siblings(self):
        for i in range(205):
            (self.root / f'item{i:03}').touch()
        first = self.page(self.root, '--tree')
        self.assertEqual(len(first['entries']), 200)
        self.assertEqual(first['next_after'], 'item199')
        tail = self.page(self.root, '--tree', '--after', first['next_after'])
        self.assertEqual([row['path'] for row in tail['entries']], [f'item{i:03}' for i in range(200, 205)])
        self.assertIsNone(tail['next_after'])

    def test_tree_rejects_invalid_depth_cursor_and_git_metadata_root(self):
        (self.root / '.git').mkdir()
        for root, args in [
            (self.root, ('--tree', '--depth', '0')),
            (self.root, ('--tree', '--depth', '7')),
            (self.root, ('--depth', '2')),
            (self.root, ('--tree', '--after', '../escape')),
            (self.root, ('--tree', '--depth', '2', '--after', 'a/b/c')),
            (self.root / '.git', ('--tree',)),
        ]:
            with self.subTest(args=args):
                result = self.cli(root, *args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertEqual(result.stdout, '')

    @unittest.skipUnless(shutil.which('git'), 'Git not available')
    def test_tree_keeps_nested_git_ownership_per_file(self):
        nested = self.root / 'nested'
        nested.mkdir()
        for directory in (self.root, nested):
            subprocess.run(['git', 'init', '-q'], cwd=directory, check=True, timeout=5)
            (directory / 'asset').touch()
        subprocess.run(['git', 'add', '--', 'asset'], cwd=nested, check=True, timeout=5)
        page = self.page(self.root, '--tree', '--git')
        rows = {row['path']: row for row in page['entries']}
        self.assertEqual((Path(rows['asset']['git_root']), rows['asset']['git']),
                         (self.root, 'untracked'))
        self.assertEqual((Path(rows['nested/asset']['git_root']), rows['nested/asset']['git']),
                         (nested, 'tracked'))
        self.assertEqual(rows['nested/.git']['pruned'], 'git-metadata')
        self.assertFalse(any(path.startswith(('nested/.git/', '.git/')) for path in rows))

    def test_rejects_larger_page(self):
        result = self.cli(self.root, '--limit', '201')
        self.assertEqual(result.returncode, 2)
        self.assertEqual(result.stdout, '')


if __name__ == '__main__':
    unittest.main()
