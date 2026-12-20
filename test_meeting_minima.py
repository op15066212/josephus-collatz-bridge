"""用正目标的逆树复核负整数判据，并核对具体时钟与起点。"""
import unittest

from scripts.meeting_minima import Route, minima, return_time
from scripts.meeting_time import earliest_source


def inverse_routes(e, m, exact):
    # 不走负轨道。把某个原始大起点的上升段末点倒走 j 轮，读出正的辅助根。
    x = 3**e * (-pow(3**e, -1, 1 << m) % (1 << m))
    choices = []
    for j in range(1, m+1):
        target = (x+1)*3**j//2**j-1
        layer = [(2*target, 1)]
        for _ in range(1, j):
            layer = ([(2*y, d+1) for y, d in layer] +
                     [((2*y-1)//3, d) for y, d in layer if y%3 == 2])
        for y, d in layer:
            root = y-3**d*x
            pending = [(root, 0)]
            for n in range(1, 2*e+3):
                following = []
                for a, odds in pending:
                    following.append((2*a, odds))
                    if a%3 != 2:
                        continue
                    v = (2*a-1)//3
                    if odds+1 < e+d:
                        following.append((v, odds+1))
                    else:
                        extra = int(exact and (v+1)%3 == 0)
                        b = next(i for i in range(3*e+10) if 3**(e+i) > 2**(n+extra+i))
                        choices.append(Route(v << extra, n+extra, b, j))
                pending = following
    return tuple({r for r in choices if cost(r) == min(map(cost, choices))}
                 for cost in (lambda r: r.rounds, lambda r: r.steps(e)))


class NegativeReturnTests(unittest.TestCase):
    def test_two_directions(self):
        for e in range(1, 7):
            for m in (1, 2, 5):
                for exact in (True, False):
                    result = minima(e, m, exact=exact)
                    self.assertEqual(tuple(map(set, result)), inverse_routes(e, m, exact))

    def test_table(self):
        for e, broad, strict in ((19, (57, 94), (58, 95)), (20, (57, 94), (59, 97)),
                                 (21, (57, 94), (57, 94)), (53, (115, 188), (115, 188)),
                                 (67, (142, 232), (142, 232)), (70, (147, 241), (147, 241)),
                                 (100, (202, 330), (202, 330))):
            for exact, expected in ((False, broad), (True, strict)):
                r, s = minima(e, exact=exact)
                self.assertEqual((r[0].rounds, s[0].steps(e)), expected)
                if exact:
                    self.assertTrue(all(w.residue%3 for w in r+s))
                if e == 100:
                    self.assertEqual(r, [Route(13255, 174, 27, 1)])
                    self.assertEqual(r, s)
                    x = 3**100*2525060843767
                    self.assertEqual(r[0].source(x, e), earliest_source(x))
                if e == 20 and not exact:
                    self.assertEqual(r, [Route(167, 40, 15, 2)])
        self.assertEqual([minima(70, m)[0][0].rounds for m in (1, 2, 3)], [151, 149, 147])

    def test_forced_half(self):
        # 恰好含 20 个 3 时，增长段后被迫多一次折半；直接走标准步核对。
        x, y = 57480767081846523, 55190857037316095
        self.assertEqual((x % 4, x % 3**20, (x//3**20) % 3), (3, 0, 2))
        routes, standard = minima(20, exact=True)
        self.assertEqual(routes, [Route(334, 41, 16, 2)])
        self.assertEqual(routes, standard)
        self.assertEqual(routes[0].source(x, 20), y)
        targets = {x, (3*x+1)//2, (9*x+5)//4}
        rounds = 0
        for _ in range(97):
            self.assertNotIn(y, targets)
            if y%2:
                y = 3*y+1
            else:
                y //= 2
                rounds += 1
        self.assertEqual((y, rounds), ((9*x+5)//4, 59))

    def test_ties(self):
        a, b = Route(327, 95, 19, 1), Route(703, 94, 18, 3)
        self.assertEqual((a.residue, b.residue), (256002643, 116213032))
        for exact in (False, True):
            r, s = minima(53, 3, exact=exact)
            self.assertCountEqual(r, [a, b])
            self.assertEqual(s, [a])
        for route, steps in ((a, 188), (b, 189)):
            for m in (3, 53, 200):
                mod = 3**route.ascent
                u = route.residue + mod*((-pow(3**53, -1, 1 << m)-route.residue)
                                         * pow(mod, -1, 1 << m) % (1 << m))
                x = 3**53*u
                y = route.source(x, 53)
                if y is None:
                    self.fail('漏掉取等解')
                self.assertTrue(0 < y < x)
                self.assertIsNone(route.source(x+3**53*2**m, 53))
                targets = [(x+1)*3**j//2**j-1 for j in range(m+1)]
                rounds = 0
                for _ in range(steps):
                    self.assertNotIn(y, targets)
                    if y%2:
                        y = 3*y+1
                    else:
                        y //= 2
                        rounds += 1
                self.assertEqual((rounds, y), (115, targets[route.target]))

    def test_rejections(self):
        self.assertIsNone(return_time(2, 1, 5))  # 起点就是 −1
        self.assertIsNone(return_time(4, 2, 5))  # −5 落在另一个循环
        self.assertIsNone(return_time(19, 3, 2))  # 时间不足
        self.assertEqual(return_time(19, 3, 3), 3)
        for e, m in ((0, 3), (3, 0)):
            with self.assertRaises(ValueError):
                minima(e, m)
