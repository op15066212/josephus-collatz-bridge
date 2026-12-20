"""较小来源、未下降窗口与约瑟夫账本的独立复核。"""
import unittest

from scripts import winner_windows as windows


# 逆推按目标分组，复核从来源正向枚举。
class AncestorTests(unittest.TestCase):
    def test_ledger_resolution(self):
        from bisect import bisect_right
        # 全部输入逐轮正走，不从旋转间隙或同余类推算碰撞。
        for k, m, total, distinct in ((12, 8, 305, 233), (16, 14, 2937, 2936),
                                      (16, 15, 2591, 2591)):
            limit = 1 << k
            ds = windows.thresholds(limit << m)
            fibers: dict[tuple[int, ...], list[int]] = {}
            for x in range(1, limit+1):
                y = x
                indices = [bisect_right(ds, 2*y)]
                for _ in range(m):
                    odd = y % 2
                    y = (3*y+1)//2 if odd else y//2
                    if y < x:
                        break
                    indices.append(bisect_right(ds, 2*y))
                    self.assertIn(indices[-1]-indices[-2], (1,) if odd else (-2, -1))
                else:
                    fibers.setdefault(tuple(indices), []).append(x)
            self.assertEqual((sum(map(len, fibers.values())), len(fibers)), (total, distinct))
            for starts in fibers.values():
                self.assertEqual(starts, list(range(starts[0], starts[-1]+1, 1 << m)))
            if (k, m) == (16, 14):
                self.assertEqual(fibers[tuple(range(28, 43))], [49151, 65535])

    def test_surviving_arrivals(self):
        def step(x: int) -> int:
            return (3*x+1)//2 if x % 2 else x//2

        k = 14
        limit = 1 << k
        first: dict[int, tuple[int, int]] = {}
        survival = [0]*(limit+1)
        for s in range(1, limit+1):
            v = s
            for n in range(1, 81):
                v = step(v)
                if s < v <= limit:
                    first[v] = min(first.get(v, (81, 0)), (n, s))
                if v >= s and survival[s] == n-1:
                    survival[s] = n
        self.assertEqual((first[2449], first[1837]), ((28, 1695), (30, 1695)))
        self.assertEqual(survival[2449], 1)
        totals = []
        for m in range(k+1):
            groups: dict[int, list[tuple[int, int]]] = {}
            for x in range(1, limit+1):
                if survival[x] < m:
                    continue
                if x > 1 << m:
                    self.assertGreaterEqual(survival[x-(1 << m)], m)
                if x in first:
                    n, s = first[x]
                    if n > k-m:
                        self.assertGreaterEqual(survival[s], k)
                        groups.setdefault(s, []).append((n, x))
            early = late = 0
            for s, entries in groups.items():
                entries.sort()
                end, w = entries[-1]
                for (a, u), (b, v) in zip(entries, entries[1:]):
                    self.assertGreater(u, v)
                    self.assertGreater(b-a, m)
                for n, x in entries:
                    if n > end-(k-m):
                        late += 1
                        continue
                    early += 1
                    self.assertGreater(w, s)
                    self.assertGreaterEqual(2*s, x)
                    for _ in range(k):
                        x = step(x)
                        self.assertGreaterEqual(x, w)
            totals.append((len(groups), early, late))
        self.assertEqual(totals[1], (33, 0, 34))
        self.assertEqual(totals[k], (344, 345, 0))

    def test_forward_residues(self):
        from scripts.ancestor_density import sieve
        for n in range(1, 14):
            hit, front = sieve(n)
            expected = bytearray(len(hit))
            pending = []
            # 正向扫描每个长度的完整奇偶词块，再倒读实际奇偶位。
            for length in range(1, n+1):
                for start in range(1, (1 << length)+1):
                    y = start
                    bits = []
                    for _ in range(length):
                        bits.append(y % 2)
                        y = (3*y+1)//2 if y % 2 else y//2
                    d = 1
                    for j, odd in enumerate(reversed(bits), 1):
                        if odd:
                            d *= 3
                        if d > 1 << j:
                            if j == length:
                                self.assertLess(start, y)
                                for v in range(y % d, len(hit), d):
                                    expected[v] = 1
                            break
                    else:
                        if length == n:
                            pending.append((sum(bits), y, d))
            self.assertEqual(hit, expected)
            counts = [0]*len(front)
            for r, y, d in pending:
                if 0 in expected[y % d::d]:
                    counts[r] += 1
            self.assertEqual(front, counts)

    def test_density_certificate(self):
        from scripts.ancestor_density import bounds, sieve
        lo, hi = bounds()
        self.assertEqual(lo*3**14, 2233499)
        self.assertLess(lo, hi)
        self.assertLess(hi*10**9, 469454720)
        for n in (0, 23):
            with self.assertRaises(ValueError):
                sieve(n)
        with self.assertRaises(ValueError):
            bounds(5, 4)
