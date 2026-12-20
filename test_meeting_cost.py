"""以正向词和真实竞争来路核对辅助根。"""
import unittest
from collections import Counter
from fractions import Fraction

from scripts.meeting_cost import Certificate, certify, roots


def step(x):
    return (3*x+1)//2 if x%2 else x//2


class MeetingCostTests(unittest.TestCase):
    def test_forward_words(self):
        for j in range(1, 13):
            forward = Counter()
            # 正向末位必须为偶轮，否则已经先碰到前一个上升点。
            for word in range(1 << (j-1)):
                slope, offset = 1, 0
                for i in range(j):
                    if word >> i & 1:
                        slope *= 3
                        offset = 3*offset+(1 << i)
                a, rem = divmod(3**j-(1 << j)-offset, slope)
                if not rem:
                    forward[a] += 1
            self.assertEqual(Counter(roots(j)), forward)

    def test_competing_paths(self):
        cases = (
            (111, 1, 103, 12, [445, 593]),
            (333, 1, 327, 20, [1333, 1777, 2369]),
            (9585, 1, 9455, 20, [38341, 51121, 272645, 181763]),
            (30663, 2, 22687, 19, [735925, 981233, 654155, 436103]),
        )
        for x, j, s, t, expected in cases:
            e = 0
            while x % 3**(e+1) == 0:
                e += 1
            self.assertLess(s, x)
            self.assertEqual((x+1) % (1 << j), 0)
            targets = [x]
            for _ in range(j):
                targets.append(step(targets[-1]))
            path = [s]
            for _ in range(t):
                path.append(step(path[-1]))
            self.assertEqual(path[-1], targets[-1])
            self.assertTrue(set(path[:-1]).isdisjoint(targets))
            r = sum(v%2 for v in path[-j-1:-1])
            d = Fraction(3**(j-r))
            a = path[-j-1]-d*x
            self.assertIn(a, set(roots(j)))
            self.assertNotEqual(a % 3, 0)
            odd = []
            for w in path[-j-2::-1]:
                if w%2:
                    odd.append(w)
                    a, d = (2*a-1)/3, 2*d/3
                else:
                    a, d = 2*a, 2*d
                self.assertEqual(a.denominator, 1)
                self.assertTrue(1 <= a < d)
                self.assertEqual(w, a+d*x)
                if len(odd) == e+j-r:
                    break
            self.assertEqual(odd, expected)
            self.assertEqual(len(set(odd)), e+j-r)

    def test_low_visits(self):
        from scripts.meeting_cost import low_visits

        for bound, maximum, longest in ((80, 12, 73), (1000, 44, 113),
                                        (10000, 68, 165), (50000, 87, 204)):
            self.assertEqual(low_visits(bound), (maximum, longest))
        with self.assertRaises(ArithmeticError):
            low_visits(80, 72)
        with self.assertRaises(ValueError):
            low_visits(1)

        # 独立按正向轨道建表，再从根 1 逆走，用有理数逐轮恢复尺度。
        for bound in (2, 4, 5, 12, 30, 80, 160, 400):
            upper = 0
            for v in range(1, bound, 2):
                path = [v]
                while path[-1] != 1:
                    path.append(step(path[-1]))
                low = len({x for x in path if x % 2 and x < bound})
                scale = Fraction(3)
                for x in reversed(path[:-1]):
                    scale *= Fraction(2, 3) if x % 2 else 2
                while scale*Fraction(4, 3) < bound:
                    low += 1
                    scale *= Fraction(4, 3)
                upper = max(upper, low)
            self.assertEqual(low_visits(bound).upper, upper)

    def test_lap_budget(self):
        # 反复绕 1、2，直接枚举 d<2K 的访问，与整数界对照。
        for k in (1, 2, 5, 40, 1000):
            d = Fraction(3)
            visits = 0
            while d < 2*k:
                visits += 1
                d *= Fraction(4, 3)
            self.assertLessEqual(4**max(0, visits-1), 2*k*3**max(0, visits-1))
        self.assertLessEqual(4**15, 80*3**15)
        self.assertGreater(4**16, 80*3**16)

    def test_certificate(self):
        self.assertEqual(certify(), Certificate(230875, 153928, 593, 8881463614042248197408))
        with self.assertRaises(ArithmeticError):
            certify(2, 3)  # 根 5 恰需 4 轮
        for j in (0, 41):
            with self.assertRaises(ValueError):
                list(roots(j))
