"""Regression tests for the paged inventory CLI."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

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
                                     str(link), str(target)], capture_output=True, timeout=5)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.addCleanup(link.rmdir)
        else:
            link.symlink_to(target, target_is_directory=True)
        self.assertIn({'name': 'link', 'kind': 'alias'}, self.page(self.root)['entries'])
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

    def test_rejects_larger_page(self):
        result = self.cli(self.root, '--limit', '201')
        self.assertEqual(result.returncode, 2)
        self.assertEqual(result.stdout, '')


if __name__ == '__main__':
    unittest.main()
