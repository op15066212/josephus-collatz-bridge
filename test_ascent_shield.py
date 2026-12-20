"""主题 #45：不限时追赶密度的有限证书与反例。"""
from fractions import Fraction
from itertools import product
import unittest

from scripts.meeting_time import table


def blocks(value, steps):
    """连续奇轮用平移公式跳过，连续折半按末位零数跳过。"""
    odd = 0
    while steps:
        shifted = value + (value & 1)
        count = min(steps, (shifted & -shifted).bit_length() - 1)
        if value & 1:
            value = (shifted >> count) * 3**count - 1
            odd += count
        else:
            value >>= count
        steps -= count
    return value, odd


class AscentShieldTests(unittest.TestCase):
    def test_matching_cut(self):
        self.assertEqual(max(row.odds for row in table(172)), 100)
        options = [(row.odds-100, row.end) for row in table(173) if row.odds > 100]
        self.assertEqual(options, [(1, 2), (2, 8), (2, 8)])
        self.assertTrue(all(a - 3**d == -1 for d, a in options))
        z = Fraction(3**100, 2**174)
        self.assertLess(z + 2*z*z/3, Fraction(21524, 10**9))
        self.assertLess(3**126, 2**200)
        self.assertGreater(3**127, 2**201)

    def test_lag_and_weak_arrival(self):
        self.assertEqual(blocks(108, 28), (167, 18))
        self.assertLess(3**18 * 2, 3 * 2**28)
        self.assertEqual(blocks(111, 1), (167, 1))
        for m in (1, 2, 200, 201, 255):
            r = 2525060843767
            u = r + 3**27 * ((-1-3**100*r) * pow(3**127, -1, 2**m) % 2**m)
            x = u * 3**100
            w = 13256 + (u << 174)
            self.assertEqual(w % 3**27, 0)
            s = (w // 3**27 << 27) - 1
            self.assertTrue(0 < s < x)
            y, odds = blocks(x, m)
            self.assertEqual(odds, m)
            self.assertEqual(blocks(s, m+201), (y, m+127))
            self.assertEqual(m+201 <= 2*m, m >= 201)

    def test_stopping_words(self):
        # 从满树的所有叶读出首次越界前缀，独立核对停止词的权重和。
        for height in (Fraction(5, 4), Fraction(2), Fraction(11, 3)):
            stopped = set()
            mass = Fraction()
            for leaf in product((0, 1), repeat=9):
                for b in range(1, 10):
                    if 3**sum(leaf[:b]) > height * 2**b:
                        stopped.add(leaf[:b])
                        mass += Fraction(3**sum(leaf), 4**9)
                        break
            self.assertTrue(stopped)
            self.assertEqual(mass, sum(Fraction(3**sum(w), 4**len(w)) for w in stopped))
            self.assertLessEqual(mass, 1)
            self.assertLess(sum(Fraction(1, 3**sum(w)) for w in stopped), 1/height**2)
            for word in stopped:
                if len(word) > 6:
                    continue
                valid = []
                for u in range(1, 3**sum(word)+1):
                    y = 2**7 * u + 3
                    for bit in word:
                        if bit and y % 3 != 2:
                            break
                        y = (2*y-1)//3 if bit else 2*y
                    else:
                        valid.append(u)
                        self.assertEqual(blocks(y, len(word)), (2**7*u+3, sum(word)))
                self.assertEqual(len(valid), 1)
