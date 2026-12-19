"""反查有限窗的极值、精确余数与近似平方的首次整化时间。"""
from math import ceil
from fractions import Fraction
import unittest

from scripts import finite_windows as windows


def parity(seed, length):
    bits = []
    for _ in range(length):
        bits.append(str(seed % 2))
        seed = (3*seed+1)//2
    return ''.join(bits)


class WindowTests(unittest.TestCase):
    def test_extremal_counts(self):
        # 正向跟踪可选初值区间 [lo,hi)，不同于库中的倒序加权和。
        stack = [('', 0, 1, 1)]
        for n in range(25):
            best = max(w.count('1') for w, *_ in stack)
            winners = [w for w, *_ in stack if w.count('1') == best]
            self.assertEqual((best, len(winners)), windows.extremal(n))
            if n and n % 3 == 0:
                self.assertEqual(winners, ['100'*(n//3-1)+'101'])
            after = []
            for word, lo, hi, den in stack:
                for bit in (0, 1):
                    left = max(0, 3*lo-2*den*bit)
                    right = min(2*den, 3*hi-2*den*bit)
                    if left < right:
                        after.append((word+str(bit), left, right, 2*den))
            stack = after

    def test_residue_and_boundary(self):
        self.assertFalse(windows.feasible('11'))
        self.assertFalse(windows.feasible('10100000101'))
        self.assertTrue(windows.feasible('10100000100100101'))
        with self.assertRaises(ValueError):
            windows.feasible('x11')
        for m in range(1, 51):
            x = windows.extreme_seed(m)
            target = '100'*(m-1)+'101'
            self.assertTrue(windows.feasible(target))
            for seed in (x, x+8**m):
                self.assertEqual(parity(seed, 3*m), target)
            self.assertNotEqual(parity(x+8**m//2, 3*m), target)

    def test_direct_squaring(self):
        for d in (2, 3, 4, 5, 6, 7, 11):
            for n in range(d+1, d+61):
                x = Fraction(n, d)
                expected = None
                for k in range(9):
                    if x.denominator == 1:
                        expected = k
                        break
                    x *= ceil(x)
                self.assertEqual(windows.first_integer(n, d, 8), expected)
        self.assertEqual(windows.first_integer(6, 3, 0), 0)
        self.assertIsNone(windows.first_integer(5, 3, 5))
        self.assertEqual(windows.first_integer(5, 3, 6), 6)
        with self.assertRaises(ArithmeticError):
            windows.record(3, 5, 5)

    def test_prime_run(self):
        for p in (3, 5, 7, 11):
            for x in range(p+1, 5*p*p):
                b = x % p
                if not b:
                    continue
                z = x-b
                expected = 0
                while z % p == 0:
                    z //= p
                    expected += 1
                y = x
                for _ in range(expected):
                    self.assertEqual(y % p, b)
                    y *= (y+p-1)//p
                self.assertNotEqual(y % p, b)
        # 合数反例：分子 10 模 4 余 2，经一步为 30，仍然余 2，尽管 16 不整除 8。
        self.assertEqual((10*ceil(10/4)) % 4, 2)

    def test_finite_records(self):
        for d, pair in [(3, (30, 7148)), (5, (69, 82014)), (7, (66, 6473)), (11, (152, 82473))]:
            self.assertEqual(windows.record(d, 100000, 192), pair)
