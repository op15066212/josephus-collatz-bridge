"""检查器的离线正反例；真实 Lean 输出由 verify.py 另验。"""
from contextlib import redirect_stdout
from io import BytesIO, StringIO, TextIOWrapper
import json
import unittest
from unittest.mock import patch

import verify


def shadowed_tests(source: str) -> list[str]:
    """Direct declarations in a root test module, before import hides duplicates."""
    import ast
    seen: dict[tuple[str, str], int] = {}
    conflicts = []
    for cls in ast.parse(source).body:
        if not isinstance(cls, ast.ClassDef):
            continue
        if ('', cls.name) in seen:
            conflicts.append(f'{cls.name}: {seen["", cls.name]} / {cls.lineno}')
        seen['', cls.name] = cls.lineno
        for node in cls.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith('test'):
                key = cls.name, node.name
                if key in seen:
                    conflicts.append(f'{cls.name}.{node.name}: {seen[key]} / {node.lineno}')
                seen[key] = node.lineno
    return conflicts


class DiscoveryTests(unittest.TestCase):
    def test_shadowed_declarations(self):
        first = 'class A:\n    def test_a(self): pass\n'
        second = '    async def test_a(self): pass\n'
        self.assertEqual(shadowed_tests(first+second), ['A.test_a: 2 / 3'])
        self.assertEqual(shadowed_tests(first+'class A: pass'), ['A: 1 / 3'])
        self.assertFalse(shadowed_tests(first+first.replace('class A', 'class B')))
        for path in sorted(verify.ROOT.glob('test*.py')):
            with self.subTest(module=path.name):
                self.assertEqual(shadowed_tests(path.read_text(encoding='utf8')), [])


class AuditTests(unittest.TestCase):
    def setUp(self):
        self.source = (verify.ROOT / 'Audit.lean').read_text(encoding='utf8')
        self.rows = []
        for line, (op, name) in verify.audit_lines(self.source).items():
            if op == '#check':
                text = name + ' (x : ℕ) : True'
            elif name == 'PairedResidues.counter128':
                text = f"'{name}' does not depend on any axioms"
            else:
                text = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            self.rows.append({'pos': {'line': line}, 'severity': 'information', 'data': text})
        self.none = next(row for row in self.rows if 'does not depend' in row['data'])

    def check(self, rows, source=None):
        with redirect_stdout(StringIO()):
            verify.check(self.source if source is None else source, '\n'.join(map(json.dumps, rows)))

    def test_both_formats_with_reordered_output(self):
        self.check(reversed(self.rows))

    def test_universe_parameters_in_type_report(self):
        rows = list(self.rows)
        row = rows[0]
        name, body = row['data'].split(' ', 1)
        for suffix in ('.{u_1}', '.{u_1, u_2}'):
            with self.subTest(suffix=suffix):
                rows[0] = dict(row, data=f'{name}{suffix} {body}')
                self.check(rows)
        for suffix in ('Extra.{u_1}', '.{}', '.{u_1, }', '.{u_1}.other'):
            with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                rows[0] = dict(row, data=f'{name}{suffix} {body}')
                self.check(rows)
    def test_type_report_wrap_after_name(self):
        rows = list(self.rows)
        row = rows[0]
        name, body = row['data'].split(' ', 1)
        rows[0] = dict(row, data=f'{name}\n  {body}')
        self.check(rows)
        rows[0] = dict(row, data=f'{name}Extra\n  {body}')
        with self.assertRaisesRegex(ValueError, '类型报告不匹配'):
            self.check(rows)

    def test_missing_duplicate_and_extra(self):
        for rows in ([], self.rows[1:], self.rows[:-1], self.rows + [self.none],
                     self.rows + [dict(self.none, pos={'line': 99999})],
                     [r for r in self.rows if r is not self.none],
                     self.rows[:-1] + [self.rows[1]]):
            with self.subTest(count=len(rows)), self.assertRaises(ValueError):
                self.check(rows)

    def test_same_count_substitution_in_source_and_reports(self):
        old = 'PairedResidues.counter128'
        new = 'PairedResidues.another'
        rows = [dict(row, data=row['data'].replace(old, new)) for row in self.rows]
        with self.assertRaises(ValueError):
            self.check(rows, self.source.replace(old, new))

    def test_required_manifest_and_commands(self):
        name = verify.REQUIRED[0]
        for token in ('#check ', '#print axioms '):
            with self.subTest(token=token), self.assertRaises(ValueError):
                self.check(self.rows, self.source.replace(token + name, '-- omitted', 1))
        with patch.object(verify, 'REQUIRED', verify.REQUIRED + (name,)):
            with self.assertRaises(ValueError):
                self.check(self.rows)
        with self.assertRaises(ValueError):
            self.check(self.rows, self.source + '\n#eval 42')

    def test_untrusted_or_malformed_reports(self):
        name = verify.REQUIRED[0]
        for deps in ('sorryAx', 'custom', 'propext, my.ax', 'propext, propext', '', 'propext,'):
            with self.subTest(deps=deps), self.assertRaises(ValueError):
                verify.check_axioms(name, f"'{name}' depends on axioms: [{deps}]")
        for row in (dict(self.rows[1], data=self.none['data']),
                    dict(self.rows[1], data=self.rows[1]['data'] + ' extra'),
                    dict(self.rows[1], data='unknown format'), dict(self.rows[1], data=None),
                    dict(self.rows[1], severity='error'), dict(self.rows[1], pos=None)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                self.check([self.rows[0], row] + self.rows[2:])
        with self.assertRaises(ValueError):
            self.check([dict(self.rows[0], data='Wrong.name : True')] + self.rows[1:])
        with self.assertRaisesRegex(ValueError, 'JSON'):
            verify.check(self.source, 'not JSON')

    def test_stale_build_never_reads_cached_declarations(self):
        for status in (1, 3):
            result = verify.subprocess.CompletedProcess(['lake'], status, stdout='stale Sample')
            with self.subTest(status=status), patch('sys.stderr', new=StringIO()), \
                    patch.object(verify.subprocess, 'run', return_value=result) as run:
                with self.assertRaises(verify.subprocess.CalledProcessError):
                    verify.main()
                self.assertEqual(run.call_count, 1)
                self.assertEqual(run.call_args.args[0], ['lake', '--no-build', 'build', 'Bridge'])
                self.assertEqual(run.call_args.kwargs['cwd'], verify.ROOT)

    def test_missing_lock_does_not_trigger_dependency_resolution(self):
        for missing in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
            with self.subTest(missing=missing), \
                    patch.object(verify.Path, 'is_file', autospec=True,
                                 side_effect=lambda path: path.name != missing), \
                    patch.object(verify.subprocess, 'run') as run:
                with self.assertRaises(FileNotFoundError) as error:
                    verify.main()
                self.assertEqual(error.exception.args[0], verify.ROOT / missing)
                run.assert_not_called()

    def test_redirected_success(self):
        output = '\n'.join(map(json.dumps, self.rows))
        result = verify.subprocess.CompletedProcess(['lean'], 0, stdout=output)
        for encoding in ('utf-8', 'cp936', 'cp1252'):
            with self.subTest(encoding=encoding), \
                    TextIOWrapper(BytesIO(), encoding=encoding, errors='strict') as sink, \
                    redirect_stdout(sink), patch.object(verify.subprocess, 'run', side_effect=[verify.subprocess.CompletedProcess(['lake'], 0), result]):
                verify.main()
                sink.flush()
                log = sink.buffer.getvalue().decode(encoding).splitlines()
                self.assertEqual(len(log), len(self.rows) + 1)
                self.assertIn('ℕ' if encoding == 'utf-8' else r'\u2115', log[0])
                self.assertIn('已逐名核对' if encoding != 'cp1252' else r'\u5df2', log[-1])
                self.assertIn(str(len(verify.REQUIRED)), log[-1])

    def test_redirected_lean_failure(self):
        result = verify.subprocess.CompletedProcess(['lean'], 7, stdout='失败 ℕ')
        for encoding in ('utf-8', 'cp936', 'cp1252'):
            with self.subTest(encoding=encoding), \
                    TextIOWrapper(BytesIO(), encoding=encoding, errors='strict') as sink, \
                    patch('sys.stderr', sink), patch.object(verify.subprocess, 'run', side_effect=[verify.subprocess.CompletedProcess(['lake'], 0), result]):
                with self.assertRaises(verify.subprocess.CalledProcessError) as error:
                    verify.main()
                self.assertEqual(error.exception.returncode, 7)
                sink.flush()
                self.assertEqual(sink.buffer.getvalue(), result.stdout.encode(encoding, 'backslashreplace'))

    def test_lean_error_is_not_a_pass(self):
        result = verify.subprocess.CompletedProcess(['lean'], 1, stdout='broken input')
        with patch.object(verify.subprocess, 'run', side_effect=[verify.subprocess.CompletedProcess(['lake'], 0), result]), \
                patch('sys.stderr', new=StringIO()), \
                self.assertRaises(verify.subprocess.CalledProcessError):
            verify.main()


if __name__ == '__main__':
    unittest.main()
