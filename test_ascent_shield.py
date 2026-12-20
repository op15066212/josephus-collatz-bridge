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

    def test_cross_exponent_budget(self):
        # 从 −1 逆走与正走回程对照，独立覆盖 d≤7 的全部可能回程。
        from scripts.meeting_minima import return_time
        roots = {}
        layer = [(-2, 1)]
        for j in range(1, 33):
            following = []
            for z, d in layer:
                a = 3**d + z
                self.assertTrue(3**d-2**d <= a <= 3**d-2)
                self.assertNotIn(a, roots)
                roots[a] = (d, j)
                if d < 7:
                    following.append((2*z, d+1))
                if (2*z-1) % 3 == 0:
                    following.append(((2*z-1)//3, d))
            layer = following
        self.assertFalse(layer)
        for d in range(1, 8):
            for a in range(1, 3**d):
                j = return_time(a, d, 32)
                if j is not None:
                    self.assertEqual(roots[a], (d, j))
                elif a in roots:
                    self.assertNotEqual(roots[a][0], d)
        self.assertNotIn(22, roots)  # 22−27=−5，不是 −1 的前驱
        self.assertEqual(blocks(1, 100), (1, 50))
        self.assertEqual(Fraction(2**100, 3**49), 3*Fraction(4, 3)**50)

        # 对同一 v 跨指数收费；逐个位置直接累计 Z 的倒数平方。
        qualified = set()
        for v in range(1, 130, 2):
            total = {r: Fraction() for r in (1, 3, 9, 27, 81)}
            prev = Fraction(v)
            for n in range(150):
                a, r = blocks(v, n)
                z = Fraction(a << n, 3**r)
                self.assertGreaterEqual(z, prev)
                prev = z
                for limit in total:
                    if a <= limit:
                        total[limit] += 1/z**2
                if a not in roots:
                    continue
                d, j = roots[a]
                e = r-d
                if e <= 0:
                    continue
                h = Fraction(2**n, 3**e)
                self.assertTrue(v <= z < h <= 3*z)
                k = (h.numerator // h.denominator).bit_length()-1
                self.assertNotIn((v,e,k), qualified)
                qualified.add((v,e,k))
            for limit, weight in total.items():
                self.assertLessEqual(weight*v*v, 3*limit*limit.bit_length())
        self.assertGreater(len(qualified), 100)

    def test_density_lower_cylinders(self):
        # 不调用最短路算法。直接拼同余类，并正走两侧，不假设首次相遇。
        from scripts.meeting_minima import return_time
        cases = set()
        for v in range(1, 90, 2):
            for n in range(1, 55):
                a, count = blocks(v, n)
                for d in range(1, min(count, 7)):
                    j = return_time(a, d, 20)
                    if j is None:
                        continue
                    e = count-d
                    b = 0
                    while 3**(e+b) <= 2**(n+b):
                        b += 1
                    m = j+3
                    residue = (-(v+1)*pow(2, -n, 3**b)) % 3**b
                    step = 2**m * 3**b
                    u = residue + 3**b * ((-1-3**e*residue)*pow(3**(e+b), -1, 2**m) % 2**m)
                    u += step*((v+1)*2**b + 1)
                    x = 3**e*u
                    s = (2**b*(v+1+2**n*u))//3**b - 1
                    self.assertTrue(0 < s < x)
                    target, odds = blocks(x, m)
                    self.assertEqual(odds, m)
                    self.assertEqual(blocks(s, b+n+m), (target, b+e+m))
                    cases.add((v, n, d))
        self.assertGreater(len(cases), 50)

    def test_minimum_lag_two_ways(self):
        from scripts.meeting_minima import return_time
        # 同余类上最早倍率胜出：给 x 代入 3^e*u，从 y_m 反走，
        # 保留可解的 u 同余类。逐步乘 2，不使用负回程分解。
        for e in range(1, 6):
            for m in (1, 2, 4):
                # x=x0+2^m * 3^e * u；反推的每一项都是 z+step*u。
                x0 = 3**e * (-pow(3**e, -1, 2**m) % 2**m)
                layer = [(blocks(x0, m)[0], 3**(e+m), 0)]
                found = None
                for t in range(1, m+32):
                    following = []
                    for z, step, odds in layer:
                        following.append((2*z, 2*step, odds))
                        # 若 3 不整除 step，只有一个 u 的模 3 类合法。
                        if step % 3:
                            u = (2-z)*pow(step,-1,3) % 3
                            following.append(((2*(z+step*u)-1)//3, 2*step, odds+1))
                        elif z % 3 == 2:
                            following.append(((2*z-1)//3, 2*step//3, odds+1))
                    layer = following
                    if any(3**r * 2**m > 3**m * 2**t for _, _, r in layer):
                        found = t-m
                        break
                self.assertIsNotNone(found)
                candidates = []
                for n in range(1, 2*e+3):
                    for v in range(1, ((1 << n)-1)//3**e+1, 2):
                        a, r = blocks(v, n)
                        if return_time(a, r-e, m) is not None:
                            b = next(k for k in range(32) if 3**(e+k)>2**(n+k))
                            candidates.append(n+b)
                self.assertEqual(found, min(candidates))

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
