"""按路径、区间和有理数三个层次核对同钟来路条件。"""
import unittest
from fractions import Fraction as Q
from math import comb

from scripts.sync_class import TARGETS, certify, interval_caps


def walk(x: int, n: int) -> tuple[int, int]:
    odd = 0
    for _ in range(n):
        if x % 2:
            odd += 1
            x = 3*x + 1
        x //= 2
    return x, odd


class SyncClassTests(unittest.TestCase):
    def test_small_intervals(self):
        # 不用递推求真轨道的无穷性：对同词四个代表和组像的宽度直接复算。
        for k in range(3, 13):
            n = k-2
            for start in (1, 77, 10**18+1):
                groups = [[] for _ in range(n+1)]
                for x in range(start, start+2**k):
                    if x % 3:
                        y, j = walk(x, n)
                        self.assertNotEqual(y % 3, 0)
                        groups[j].append((x, y))
                for j, group in enumerate(groups):
                    self.assertLessEqual(len(group), 3*comb(n, j))
                    self.assertLessEqual(sum(x % 2 for x, _ in group),
                                         3*comb(n-1, j-1) if j else 0)
                    ys = [y for _, y in group]
                    self.assertLess(max(ys)-min(ys), 4*3**j+3**j//2**j)

    def test_certificate(self):
        # 不复用像区间缓存；逐行从高位剥掉最大二进块，二项数由 Pascal 行生成。
        all_caps, odds = [1, 2, 4], [1, 1, 2]
        prev = [1]
        for k in range(3, 510):
            row = [1]+[a+b for a, b in zip(prev, prev[1:])]+[1]
            total = odd = 0
            for j, ways in enumerate(row):
                width = 4*3**j+3**j//2**j
                bound = 0
                if width >= 2**k:
                    bound = width
                else:
                    while width:
                        r = width.bit_length()-1
                        bound += all_caps[r]
                        width -= 1 << r
                total += min(3*ways, bound)
                if j:
                    odd += min(3*prev[j-1], bound)
            prev = row
            all_caps.append(min(total, all_caps[-1]*2))
            odds.append(min(odd, odds[-1]*2, all_caps[-1]))
        self.assertEqual((all_caps, odds), interval_caps(509))
        self.assertGreater(978**100, 3**61 * 500**100)
        self.assertGreater(978**100 * 3**61, 1250**100 * 2**61)
        bounds = certify()
        for s, budget, ratio in TARGETS:
            numerator = sum(odds[k] << (509-k) for k in range(s-3, 510))
            exact = (sum(Q(1, i) for i in range(8, 16))*Q(numerator, 2**509)
                     + Q(2000*489**510, 11*500**510) + Q(1, 2**(s-1)))
            self.assertEqual(bounds[s], exact)
            self.assertLess(exact, budget)
            # 另以指数级数和几何余项核对，不调用对数。
            term = acc = Q(1)
            for i in range(1, 19):
                term *= budget/(3*i)
                acc += term
            self.assertLess(acc + term * budget/(57-budget), ratio)
        with self.assertRaises(ValueError):
            interval_caps(1)

    def test_cycle_margins(self):
        def lower(q):
            return 2*sum(Q(1, (2*i+1)*q**(2*i+1)) for i in range(12))

        self.assertLess(Q(2826, 3000), Q(858, 1000)*lower(2))
        self.assertLess(Q(3097, 3000), lower(2))
        self.assertLess(Q(642, 3000), Q(528, 1000)*lower(5))
        # 重复四圈的 1→2→1 是反例：不能把一圈取整式当成倍数恒等式。
        self.assertEqual(walk(1, 8), (1, 4))
        self.assertLess(3**5, 2**8)

    def test_lift_and_padding(self):
        witness = False
        for x in range(1, 57):
            old, last = {x}, 0
            for n in range(1, 12):
                y, j = walk(x, n)
                paths = {y: 0}
                for _ in range(n):
                    paths = {z: r for v, h in paths.items() for z, r in
                             [(2*v, h)] + ([((2*v-1)//3, h+1)] if v % 3 == 2 else [])}
                now = {z for z, r in paths.items() if r == j}
                self.assertLessEqual(old, now)
                old = now
                w = max(paths, key=lambda z: paths[z])
                d = paths[w]-j
                self.assertGreaterEqual(d, last)
                last = d
                witness |= d > 0
                length = next(i for i in range(n+1) if walk(w, i)[1] == d)
                z = walk(w, length)[0] << length
                self.assertIn(z, now)
                self.assertGreaterEqual(z, 2**d)
                self.assertTrue(all(walk(v, n) == (y, h) for v, h in paths.items()))
        self.assertTrue(witness)
        self.assertEqual(walk(27, 70), (1, 41))
        self.assertEqual(walk(27 << 12, 82), walk(1, 82))
