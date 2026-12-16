"""复用相邻纪录的有理夹逼，核对计数及步序反例。禁止 -O。"""
from math import gcd
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError('禁止 -O')
base = run_path(str(Path(__file__).with_name('check-record-lattice.py')))
records, floor = base['records'], base['floor']
count = multiple = 0
for u, s in zip(records, records[1:]):
    A = floor[u]+1
    for n in range(u, s):
        for J in (floor[n]+1, floor[n]+2):
            k = u*J-n*A
            assert (n+s*k)%u == 0
            assert gcd(n, 2*n-J) == gcd(n, J)
            if n%u == 0:
                assert k%u == 0
                if k == 0:
                    assert gcd(n, 2*n-J)*u == n
                    assert J == (n//u)*A
                    count += 1
                    multiple += n > u
assert (count, multiple) == (44, 8)
for start, end, repeats in [(97, 91, False), (5063, 4564, True)]:
    x = start
    word = ''
    for _ in range(16):
        word += 'O' if x%2 else 'H'
        x = (3*x+1)//2 if x%2 else x//2
    assert x == end != start and word.count('O') == 10
    assert (word[:8] == word[8:]) == repeats
    print(start, word[:8], word[8:], x)
print('zero determinant, proper multiples:', count, multiple)
