"""After lake build, inspect the public API. Python 3.10+, standard library only."""
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(output, names):
    lines = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    if len(names) != 20 or len(set(names)) != len(names):
        raise ValueError('expected 20 distinct declarations in Audit.lean')
    if sorted(name for name, _ in lines) != sorted(names):
        raise ValueError('missing, duplicate or unexpected axiom report')
    for name, deps in lines:
        extra = {x.strip() for x in deps.split(',')} - ALLOWED
        if extra:
            raise ValueError(f'{name}: unexpected axioms: {extra}')


def main():
    names = re.findall(r'^#print axioms (\S+)', (ROOT / 'Audit.lean').read_text(encoding='utf8'), re.M)
    result = subprocess.run(['lake', 'env', 'lean', 'Audit.lean'], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf8')
    sys.stdout.buffer.write(result.stdout.encode('utf8'))
    result.check_returncode()
    check(result.stdout, names)
    print('Verified 20 public axiom reports. Hypotheses are part of each statement.')


if __name__ == '__main__':
    main()
