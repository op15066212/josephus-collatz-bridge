"""独立用标准步、整列仿射式和实际报三游戏核对首降图册。"""
from math import comb
import unittest

from scripts import local_global_bridge as atlas


def drop(x, limit):
    y = x
    for step in range(1, limit + 1):
        y = 3*y + 1 if y % 2 else y//2
        if y < x:
            return step
    return None


def winner(n):
    """零基报三幸存者。每圈去掉 floor(n/3) 人，逆向还原旧下标。"""
    rounds = []
    while n >= 3:
        rounds.append(n)
        n -= n//3
    w = n - 1
    for size in reversed(rounds):
        w -= size % 3
        w = w + size if w < 0 else w + w//2
    return w


def play(n):
    seats = list(range(n))
    pos = 0
    while len(seats) > 1:
        pos = (pos + 2) % len(seats)
        seats.pop(pos)
    return seats[0]


class AtlasTests(unittest.TestCase):
    def test_cover(self):
        domain = {1, 5, 9}
        a, b = {1: False, 5: True}, {5: True, 9: False}
        self.assertEqual(atlas.glue(16, domain, [b, a]), a | b)
        self.assertEqual(atlas.glue(16, domain, [a, b]), a | b)
        for bad in ([a], [a, {5: False, 9: False}], [a, b, {13: True}]):
            with self.assertRaises(ValueError):
                atlas.glue(16, domain, bad)
        with self.assertRaises(ValueError):
            atlas.target(0)
        with self.assertRaises(ValueError):
            atlas.resets(10, {16}, 16)

    def test_all_representatives(self):
        # 直接枚举全周期，不预设 q 是奇数或 q ≡ 1 (mod 4)。
        for n, (time, period, count) in enumerate([
                (13, 16, 1), (16, 64, 1), (19, 256, 2), (21, 512, 5),
                (24, 2048, 9), (26, 4096, 23), (29, 16384, 43), (32, 65536, 113)], 1):
            actual = {q % period for q in range(1, period + 1)
                      if drop(24*q-1, 8) == 8 and drop(16*q-1, time) == time}
            self.assertEqual(atlas.residues(n), actual)
            self.assertEqual(atlas.count_classes(n), len(actual))
            self.assertEqual(len(actual), count)
        self.assertEqual(atlas.residues(3), {29, 77})
        self.assertTrue({27117, 18413, 1005, 31725, 27629, 141, 42333} <= actual)

    def test_overlapping_charts(self):
        # 另取模 65536 的正代表，按标准步验证完整的等差列，而非再走一遍树。
        hits = atlas.residues(8)
        domain = set(range(1, 65536, 4))
        patches = []
        for low, high in [(1, 40000), (30001, 65536)]:
            patch = {}
            for q in range(low, high, 4):
                a, b = 16*65536, 16*q-1
                slope, base = a, b
                patch[q] = False
                for step in range(1, 33):
                    self.assertEqual(slope % 2, 0)
                    if base % 2:
                        slope, base = 3*slope, 3*base+1
                    else:
                        slope, base = slope//2, base//2
                    if slope < a:
                        self.assertLess(base, b)
                        patch[q] = step == 32
                        break
                    self.assertGreaterEqual(base, b)
            patches.append(patch)
        self.assertEqual(atlas.glue(65536, domain, patches), {q: q in hits for q in domain})

    def test_first_crossing_subtraction(self):
        # 只从总词数减去各个首次出界前缀及其任意后缀。
        counts = [1]
        lengths = [0]
        power = 81
        for n in range(1, 101):
            power *= 3
            length = lengths[-1]
            while 2**(length+7) <= power:
                length += 1
            bad = sum(c * comb(length-lengths[k]-1, n-k)
                      for k, c in enumerate(counts))
            counts.append(comb(length, n) - bad)
            lengths.append(length)
            self.assertEqual(counts[n], atlas.count_classes(n))

    def test_large_counts_and_small_exceptions(self):
        self.assertEqual(atlas.check_terras(1004), (330587, 164))
        self.assertEqual(atlas.count_classes(20), 8499580)
        self.assertEqual(atlas.correction_bound(1000), 20661)
        self.assertEqual(atlas.terras_bound(0), 0)
        for n in [1, 2, 3, 8, 20, 100, 1000]:
            _, h, _ = atlas.target(n)
            self.assertGreaterEqual((h-7)*atlas.count_classes(n), comb(h-7, n))
        # 反例：任意时刻倍率 < 1 不是实际下降的充分条件。
        x = 7
        odds = 0
        for _ in range(8):
            odds += x % 2
            x = (3*x+1)//2 if x % 2 else x//2
        self.assertLess(3**odds, 2**8)
        self.assertEqual(x, 8)
        self.assertEqual(drop(7, 13), 11)

    def test_reverse_obstruction(self):
        # 每一类内部都能排除固定比例；不是从某一类抽一个样本。
        classes = atlas.residues(8)
        for depth in range(1, 5):
            for r in classes:
                possible = sum(atlas.has_history(16*(r + 65536*t)-1, depth)
                               for t in range(3**depth))
                self.assertEqual(possible, 2**depth)
        self.assertIn(1133, classes)
        self.assertFalse(atlas.has_history(16*1133-1, 1))
        self.assertNotEqual(winner(8*1133-1), 8*1133-2)
        self.assertEqual(drop(16*1133-1, 32), 32)

    def test_josephus(self):
        last = set()
        for n in range(1, 513):
            w = play(n)
            self.assertEqual(winner(n), w)
            if w == n-1:
                last.add(2*n+1)
        d = 1
        expected = set()
        while d <= 1025:
            if d > 1 and d % 2:
                expected.add(d)
            d = (3*d+1)//2
        self.assertEqual(last, expected)
        for n, time, index, r in [(2, 16, 49, 61), (8, 32, 4171, 42333)]:
            period = atlas.target(n)[2]
            hits = atlas.resets(index, atlas.residues(n), period)
            self.assertEqual([(i, q % period) for i, q in hits], [(index, r)])
            q = hits[0][1]
            m = 8*q-1
            self.assertEqual(winner(m), m-1)
            self.assertEqual(winner(m+1), 1)
            self.assertEqual(3*(m+1)-winner(m+1), 24*q-1)
            self.assertEqual(drop(16*q-1, time), time)
            self.assertEqual(drop(24*q-1, 8), 8)
