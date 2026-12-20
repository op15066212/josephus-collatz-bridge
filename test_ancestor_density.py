"""较小来源、未下降窗口与约瑟夫账本的独立复核。"""
import unittest

from scripts import winner_windows as windows


# 逆推按目标分组，复核从来源正向枚举。
class AncestorTests(unittest.TestCase):
    def test_ledger_resolution(self):
        from bisect import bisect_right
        # 全部输入逐轮正走，不从旋转间隙或同余类推算碰撞。
        for k, m, expected, forced in (
            (12, 8, (305, 72, 15, 5), 22),
            (16, 14, (2937, 1, 0, 0), 1),
            (16, 15, (2591, 0, 0, 0), 0),
            (18, 12, (14465, 8029, 4759, 2678), 2641),
            (19, 13, (23489, 12974, 7808, 4655), 4329),
            (20, 16, (33825, 2750, 60, 16), 920),
        ):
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
            ledgers = {x: h for h, group in fibers.items() for x in group}
            pairs = tuple(sum(ledgers.get(x + (r << m)) == h
                              for x, h in ledgers.items()) for r in range(4))
            self.assertEqual(pairs, expected)
            p0, p1, p2, p3 = pairs
            self.assertEqual(len(fibers), p0 - p1)
            self.assertEqual(sum(len(g) == 1 for g in fibers.values()), p0 - 2*p1 + p2)
            self.assertEqual(sum(len(g) == 2 for g in fibers.values()), p1 - 2*p2 + p3)
            conflicts = [(x, y) for group in fibers.values()
                         for x, y in zip(group, group[1:]) if {x % 3, y % 3} == {0, 2}]
            self.assertEqual(len(conflicts), forced)
            self.assertEqual(len({x for pair in conflicts for x in pair}), 2*forced)
            if (k, m) == (12, 8):
                self.assertIn((1307, 1563), conflicts)
                self.assertEqual(ledgers[1307], (19, 20, 21, 19, 20, 21, 22, 23, 24))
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

    def test_periodic_loss(self):
        from scripts.ancestor_density import sieve

        def check(table, step):
            q = len(table)
            v = table[1::3]
            changes = sum(x != v[(i+step) % len(v)] for i, x in enumerate(v))
            totals = [0]*11
            for a in range(q):
                ones = 0
                for n in range(1, len(totals)):
                    ones += table[(a+(n-1)*step) % q]
                    totals[n] += min(ones, n-ones)
            self.assertEqual(totals[2:5], [2*q//3, q, 4*q//3+changes])
            for n in range(2, len(totals)):
                self.assertGreaterEqual(3*totals[n], n*q)
                self.assertLessEqual(totals[n], n*sum(table))
            return changes

        for q in (3, 9, 27):
            for mask in range(1 << (q//3)):
                table = [0, 0, 1]*(q//3)
                for i in range(q//3):
                    table[3*i+1] = (mask >> i) & 1
                for step in range(1, q):
                    if step % 3:
                        check(table, step)
        hit, _ = sieve(12)
        self.assertEqual(len(hit), 6561)
        self.assertEqual([check(hit, step) for step in (1, 16)], [1458, 1452])

    def test_overlap_certificate(self):
        from scripts.ancestor_density import sieve

        # 短周期：直接数余 1 串中标签不同的位置，再按余 1、7 两列核对。
        for depth in (3, 7, 12):
            hit, _ = sieve(depth)
            v, a, b = hit[1::3], hit[1::9], hit[7::9]
            q = len(a)
            for d in range(q):
                shift = (3*d-2) % len(v)
                changes = sum(x != y for x, y in zip(v, v[shift:]+v[:shift]))
                overlap = sum(x*y for x, y in zip(b, a[d:]+a[:d]))
                self.assertEqual(changes, 2*(q-overlap))

        hit, _ = sieve(22)
        a, b = hit[1::9], hit[7::9]
        q = len(a)
        self.assertEqual((q, sum(a), sum(b)), (531441, 101918, 5817))
        self.assertTrue(all(hit[4::9]))
        self.assertTrue(all(a[1::9]))
        forced = sum(b[4::9])
        self.assertEqual(forced, 3953)
        self.assertGreaterEqual(sum(x*y for x, y in zip(b, a[6:]+a[:6])), forced)
        scale = 10**9
        u_num = 9*469454720 - 4*scale
        self.assertGreater(2*sum(a)*scale, q*u_num)
        self.assertGreater(forced*10**6, 7438*q)
        self.assertLess(sum(a)*(q*u_num-sum(a)*scale), 6390*1000*q*q)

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
