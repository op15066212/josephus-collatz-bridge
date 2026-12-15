"""First exits by Josephus indices, Python 3.8+."""

from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import runpy
import contextlib
import io

if not __debug__:
    raise RuntimeError("assertions required")
with contextlib.redirect_stdout(io.StringIO()):
    check = runpy.run_path(str(Path(__file__).with_name("check-layer-count.py")))[
        "check"
    ]


def p(k):
    a = 1
    while 3**a <= 2 ** (k + a):
        a += 1
    return F(2, 2 ** (k + a - 1)) - F(1, 3 ** (a - 1))


for k in range(30):
    assert p(k) == check(30, k)[1]
P = sum((p(k) for k in range(1, 38)), F(0))
assert (
    F(19651596234805189, 10**17)
    < P
    < P + F(1, 3 * 4**37)
    < F(19651596234805190, 10**17)
)
D = [1]
for _ in range(96):
    D.append((3 * D[-1] + 1) // 2)


def first(y, i):
    seen = set()
    while y not in seen:
        seen.add(y)
        while y % 2:
            y = (3 * y + 1) // 2
        y //= 2
        end = bisect_left(D, 2 * y + 1)
        assert end < len(D) and end >= i - 2
        if end != i:
            return len(seen), end - i
    return 0, 0


for i in [4, 5, 10, 15, 20, 25, 30, 34]:
    start = range((D[i - 1] + 1) // 2, (D[i] + 1) // 2)
    H = len(start)
    hist = Counter(first(y, i) for y in start)
    jumps = Counter()
    for (_, j), n in hist.items():
        jumps[j] += n
    for k in range(8):
        stays = check(i, k + 1)[0]
        assert abs(hist[k + 1, -1] - 2 * stays) <= 13 * (k + 1)
        assert sum(n for (t, j), n in hist.items() if t == 0 or t > k) == check(i, k)[0]
        for j in range(1, 12):
            obs = sum(n for (t, r), n in hist.items() if t == k + 1 and r >= j)
            assert abs(obs - F(stays, 2 ** (j - 1))) <= 8 * (k + 1)
            assert abs(obs - H * p(k + 1) / 2 ** (j - 1)) <= 12 * (k + 2)
    up = sum(n for j, n in jumps.items() if j > 0)
    print("exit", i, H, jumps[-2], jumps[-1], up, jumps[0])
    if i == 30:
        assert (jumps[-2], jumps[-1], up, jumps[0]) == (21279, 20378, 10188, 0)
