"""不用逆树核对双倍时限筛选。"""
from itertools import product
import unittest

from scripts.gain_ray import first_loss, rival, survivors


def forward(x: int, n: int) -> tuple[int, int]:
    j = 0
    for _ in range(n):
        if x % 2:
            j += 1
            x = 3*x+1
        x //= 2
    return x, j


class GainRayTests(unittest.TestCase):
    def test_all_competitors(self):
        # 倍率严格胜出 ⇒ w < y·2^n/3^j；另由正走倍率下界有 w≤2^m y。
        for y in range(1, 33):
            for n in range(6):
                for j in range(n+1):
                    cap = (y*2**n-1)//3**j
                    for limit in range(7):
                        hit = rival(y, n, j, limit)
                        exists = any(v == y and 3**r * 2**n > 3**j * 2**m
                                     for m in range(limit+1)
                                     for w in range(1, min(cap, y*2**m)+1)
                                     for v, r in [forward(w, m)])
                        self.assertEqual(hit is not None, exists, (y, n, j, limit))
                        if hit:
                            self.assertLessEqual(hit.rival_rounds, limit)
                            self.assertEqual(forward(hit.source, hit.rival_rounds),
                                             (y, hit.rival_odds))
                            self.assertGreater(3**hit.rival_odds * 2**n,
                                               3**j * 2**hit.rival_rounds)

    def test_first_loss(self):
        for x, expected in [(1, 2), (3, 4), (7, 7), (15, 6), (27, None),
                            (31, 3), (111, 11), (159, 9)]:
            hit = first_loss(x, 12)
            self.assertEqual(hit.rounds if hit else None, expected)
            if hit:
                self.assertEqual(forward(x, hit.rounds), (hit.endpoint, hit.odds))
        self.assertEqual(forward(15, 6), (20, 4))
        self.assertEqual(forward(7, 5), (20, 4))
        self.assertGreater(min(forward(15, n)[0] for n in range(1, 7)), 15)
        self.assertEqual(forward(111, 1), (167, 1))
        self.assertEqual(forward(27, 26), (167, 18))
        self.assertIsNone(rival(167, 1, 1, 2))
        a, j = forward(111, 25)
        b, r = forward(27, 50)
        self.assertEqual(a, b)
        self.assertGreater(3**r * 2**25, 3**j * 2**50)
        for x, n in [(0, 1), (1, -1)]:
            with self.assertRaises(ValueError):
                first_loss(x, n)

    def test_batch_and_last_endpoint(self):
        for n in range(1, 13):
            expected = [x for x in range(1, 257) if first_loss(x, n) is None]
            last = [x for x in range(1, 257) for y, j in [forward(x, n)]
                    if rival(y, n, j, 2*n) is None]
            self.assertEqual(last, expected)
            self.assertEqual(survivors(256, n)[1], expected)
        for n, before, after in [(4, 768, 427), (8, 304, 134), (12, 226, 69),
                                 (16, 133, 42), (24, 68, 20), (32, 42, 11),
                                 (40, 24, 6)]:
            count, passed = survivors(4096, n)
            self.assertEqual((count, len(passed)), (before, after))
        self.assertEqual(survivors(4096, 40)[1], [27, 703, 1819, 2151, 2215, 2751])
        self.assertEqual(survivors(1, 2), (0, []))
        with self.assertRaises(ValueError):
            survivors(20, 0)

    def test_protected_rises(self):
        for n in range(1, 13):
            m = 3**(2*n)
            x = m * (-pow(m, -1, 2**n) % 2**n)
            self.assertEqual(forward(x, n)[1], n)
            self.assertIsNone(first_loss(x, n))
            # 穷举短时钟的奇偶词；在原路终点反解起点并正走确认可行性。
            if n > 6:
                continue
            y, _ = forward(x, n)
            for length in range(2*n+1):
                for word in product((0, 1), repeat=length):
                    j, c = 0, 0
                    for i, bit in enumerate(word):
                        j += bit
                        if bit:
                            c = 3*c+2**i
                    z, rem = divmod(2**length*y-c, 3**j)
                    if rem or z < 1 or forward(z, length) != (y, j):
                        continue
                    self.assertLessEqual(3**j * 2**n, 3**n * 2**length)
