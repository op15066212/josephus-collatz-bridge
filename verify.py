"""在 lake build 后核验公开声明。仅需 Python 3.10 或更高版本的标准库。"""
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(output, names):
    lines = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    if len(names) != 23 or len(set(names)) != len(names):
        raise ValueError('Audit.lean 应包含 23 个不同的声明')
    if sorted(name for name, _ in lines) != sorted(names):
        raise ValueError('公理报告有缺失、重复或额外条目')
    for name, deps in lines:
        extra = {x.strip() for x in deps.split(',')} - ALLOWED
        if extra:
            raise ValueError(f'{name}: 发现许可范围外的公理: {extra}')


def main():
    names = re.findall(r'^#print axioms (\S+)', (ROOT / 'Audit.lean').read_text(encoding='utf8'), re.M)
    result = subprocess.run(['lake', 'env', 'lean', 'Audit.lean'], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf8')
    sys.stdout.buffer.write(result.stdout.encode('utf8'))
    result.check_returncode()
    check(result.stdout, names)
    print('已核对 23 份公开声明的公理报告。请同时检查各声明的假设。')


if __name__ == '__main__':
    main()
