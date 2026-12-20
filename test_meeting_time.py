"""独立复算相遇时钟的有限部分。"""
import unittest

from scripts.meeting_cost import roots
from scripts.meeting_time import earliest_source, minimum_ascent, table


class MeetingTimeTests(unittest.TestCase):
    def test_binary_pairs(self):
        # 直接对 x=4q+r 展开两轮，不调用逐轮实现。
        for n, bound in ((172, 11615), (173, 23230), (174, 46461)):
            rows = table(n)
            self.assertEqual([row.seed for row in rows], list(range(1, bound+1, 2)))
            self.assertLess(bound*3**100, 1 << n)
            self.assertGreater((bound+1)*3**100, 1 << n)
            for seed, odd, end in rows:
                v, count = seed, 0
                for _ in range(n//2):
                    q, r = divmod(v, 4)
                    v = (q, 3*q+1, 3*q+2, 9*q+8)[r]
                    count += (0, 1, 1, 2)[r]
                if n % 2:
                    count += v%2
                    v = (3*v+1)//2 if v%2 else v//2
                self.assertEqual((v, count), (end, odd))
            if n == 172:
                self.assertEqual(max(r.odds for r in rows), 100)
            elif n == 173:
                self.assertEqual([r for r in rows if r.odds >= 101],
                                 [(13255, 101, 2), (17647, 102, 8), (17673, 102, 8)])
            else:
                self.assertEqual([r.seed for r in rows if r.odds == 101 and r.end == 1], [13255])

    def test_bounds(self):
        self.assertEqual([sorted(roots(j)) for j in range(1, 5)], [[1], [5], [6, 19], [21, 65]])
        for n, b in ((173, 25), (174, 27)):
            self.assertEqual(minimum_ascent(n), b)
            self.assertLess(3**(99+b), 2**(n+b-1))
            self.assertGreater(3**(100+b), 2**(n+b))
        for n in (171, 175):
            with self.assertRaises(ValueError):
                table(n)
        for x in (0, 1, -3**100, 2*3**100):
            with self.assertRaises(ValueError):
                earliest_source(x)

    def test_both_clocks(self):
        modulus = 3**27
        base = (-13256*pow(2, -174, modulus)) % modulus
        self.assertEqual(base, 2525060843767)
        for m in (1, 2, 10, 100, 202, 400):
            period = 1 << m
            u = base + modulus*((-pow(3**100, -1, period)-base)*pow(modulus, -1, period) % period)
            for v in (u, u+modulus*period):
                x = 3**100*v
                self.assertIsNone(earliest_source(x+period*3**100))
                s = earliest_source(x)
                if s is None:
                    self.fail('漏掉取等起点')
                self.assertTrue(0 < s < x)
                targets = {(x+1)*3**j//2**j-1 for j in range(m+1)}
                middle = {2*y for y in targets if y != x}
                z, rounds = s, 0
                for clock in range(330):
                    self.assertNotIn(z, targets)
                    if clock < 329:
                        self.assertNotIn(z, middle)
                    else:
                        self.assertEqual(z, 3*x+1)
                    if z % 2:
                        z = 3*z+1
                    else:
                        z //= 2
                        rounds += 1
                self.assertEqual((z, rounds), ((3*x+1)//2, 202))
