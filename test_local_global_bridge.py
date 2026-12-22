"""独立用标准步、整列仿射式和实际报三游戏核对首降图册。"""
from math import comb
import unittest

from scripts import clock_compression as clocks
from scripts import cycle_columns as columns
from scripts import endpoint_scarcity as scarcity
from scripts import first_crossing as crossing
from scripts import local_global_bridge as atlas
from scripts import reset_blocks as blocks
from scripts import survival_profile as profile
from scripts import two_drifts as drifts
from scripts import valley_density as valleys
from scripts import winner_windows as windows


class ValleyTests(unittest.TestCase):
    def test_no_length_cutoff(self):
        # 穷举所有切法，允许块长超过 3；相位按原始分数直接归一。
        from fractions import Fraction as F
        for k in range(1, 9):
            weights = []
            for j in range(k):
                row = []
                for i in range(k):
                    value = F(2)**(i-j)
                    while value > 1:
                        value *= F(2, 3)
                    while value <= F(2, 3):
                        value *= F(3, 2)
                    row.append(value)
                weights.append(row)
            for fee in (F(23, 100), F(1, 2), F(59, 100), F(5, 8)):
                scores = []
                for row in weights:
                    for mask in range(1 << (k-1)):
                        total, size = F(0), 0
                        for i, w in enumerate(row):
                            size += 1
                            if i == k-1 or mask >> i & 1:
                                total += w*sum(F(1, 2**h) for h in range(size))-fee
                                size = 0
                        scores.append(total)
                self.assertEqual(valleys.penalized(k, fee)[0], max(scores))
        with self.assertRaises(ValueError):
            valleys.penalized(4, F(2, 3))

    def test_valley_density(self):
        from fractions import Fraction as F
        for ratio, fee, bound in [(F(3, 2), 59, 432096), (F(7, 4), 50, 613494),
                                  (F(19, 10), 23, 767957), (F(2), 23, 944529)]:
            lo = valleys.lower_ratio(389, F(fee, 100), ratio)
            self.assertLess(F(bound, 10**6), lo)
            self.assertLess(lo, F(bound+1, 10**6))

    def test_valley_records(self):
        from scripts.check_valley_records import certify
        rows = certify()
        self.assertEqual([row[1:] for row in rows],
                         [(9126, 27767, 6509, 11999), (46408, 111457, 28959, 68379),
                          (46408, 111457, 36789, 85595), (46408, 111457, 45044, 105275)])

    def test_cut_inside_even_run(self):
        from fractions import Fraction as F
        # 最后一项不管是不是谷底，都按一段的终点计入。
        price = F(59, 100)
        for k in range(2, 9):
            score = valleys.penalized(k, price)[0]
            for start in range(1, 257):
                y = start
                zs = [y+1]
                cuts = 1
                for _ in range(k-1):
                    cuts += y % 2
                    while y % 2:
                        y = (3*y+1)//2
                    y //= 2
                    zs.append(y+1)
                correction = F(1)
                total = F(0)
                for z in reversed(zs):
                    total += min(zs)/(z*correction)
                    correction *= F(2*z, 2*z-1)
                self.assertLessEqual(total, score+cuts*price)


class CycleColumnTests(unittest.TestCase):
    def test_joint_envelope(self):
        from fractions import Fraction as F
        from scripts import rotation_envelope as env
        for h in range(12):
            for offset in (-1, 0, 1):
                bound = 3**h + F(offset, 2)
                direct = max(min(F(3, 2)**j, bound/2**j) for j in range(16))
                self.assertEqual(env.tail_factor(bound), direct)
        for n in (0, -1):
            with self.assertRaises(ValueError):
                env.envelope(n)
        # 独立按时间差枚举所有切点，不用排序递推。
        def weight(d):
            y = F(2)**d
            while y > 1:
                y *= F(2, 3)
            while y <= F(2, 3):
                y *= F(3, 2)
            return y
        for k in range(1, 18):
            best = max(sum(weight(i-j) for i in range(k)) for j in range(k))
            self.assertEqual(best, k*env.envelope(k))
        lo3, lob = [2*sum(F(1, j*d**j) for j in (1, 3, 5, 7)) for d in (2, 5)]
        self.assertGreater(9*lo3*lob/2, F(2003, 1000))

    def test_joint_bounds_and_exclusions(self):
        cases = [(24, 7, 55, 2, 8, 12), (179, 52, 568, 3, 65, 98),
                 (9126, 2651, 27767, 3, 2184, 3275), (46408, 13481, 111457, 2, 5297, 7945)]
        for u, a, s, t, lower, upper in cases:
            odd = 2*u-a
            for minimum, answer in [(u*s//2, lower), ((3*u*s+3)//4, upper)]:
                self.assertEqual(columns.excluded_by_envelope(u, odd, minimum),
                                 answer == upper and u in (24, 179))
                new = columns.shift_bound(u, odd, t, minimum, joint=True)
                self.assertEqual(new, (answer, (answer+t-1)//t))
                self.assertGreater(new[0], columns.shift_bound(u, odd, t, minimum)[0])

    def test_shift_bound(self):
        from fractions import Fraction
        cases = [(24, 7, 55, 2, 6, 3), (179, 52, 568, 3, 43, 15),
                 (9126, 2651, 27767, 3, 1221, 407), (46408, 13481, 111457, 2, 2994, 1497)]
        for u, a, s, t, expected, count in cases:
            m = (3*u*s+3)//4
            odd = 2*u-a
            self.assertEqual(columns.shift_bound(u, odd, t, m), (expected, count))
            scale = 2**(u+odd)
            ratio = Fraction(3**odd, scale)
            k = next(i for i in range(64) if 2**i >= u)
            q = (2*m+1)*t*2*(1-ratio)/((k+3)*(1+ratio))
            self.assertTrue(expected-1 <= q < expected)
        for args in [(3, 5, 1, 23), (3, 5, 2, 2), (3, 6, 2, 23)]:
            with self.assertRaises(ValueError):
                columns.shift_bound(*args)

    def test_shift_divisibility(self):
        # 非闭路只核对相同奇轮串给出的整除，不能在这里用闭路平均漂移。
        hits = 0
        for x in range(2, 20000):
            z, odd = [x+1], []
            y = x
            for _ in range(15):
                h = 0
                while y % 2:
                    y = (3*y+1)//2
                    h += 1
                y //= 2
                z.append(y+1)
                odd.append(h)
            for u in (2, 3):
                diff = z[u]-z[0]
                if not diff:
                    continue
                for length in range(len(odd)-u+1):
                    if sum(odd[length:length+u]) != 2*u-1:
                        break
                    hits += int(length == 0)
                    h = sum(odd[:length])
                    self.assertEqual(diff % 2**(length+h), 0)
                    self.assertEqual(2**(length+h)*(z[u+length]-z[length]), 3**h*diff)
        self.assertEqual(hits, 4139)
    def test_all_short_rational_slopes(self):
        from collections import Counter
        from itertools import combinations
        from math import gcd
        for u in range(2, 9):
            for a in range(1, u):
                if gcd(a, u) != 1:
                    continue
                for t in range(1, 16//u+1):
                    n = u*t
                    allowed = set()
                    counts = Counter()
                    for ones in combinations(range(n), a*t):
                        w = tuple(int(i in ones) for i in range(n))
                        ring = w+w
                        # 不用前缀极差；直接在所有位置和长度数 1。
                        ok = all(sum(ring[i:i+j]) >= (a*j-1)//u
                                 for i in range(n) for j in range(1, n+1))
                        hits = columns.split_positions(w, u, a)
                        if not ok:
                            self.assertIsNone(hits)
                            continue
                        if hits is None:
                            self.fail(f'未识别允许字 {w}')
                        allowed.add(w)
                        sums = [sum(ring[i:i+u]) for i in range(n)]
                        self.assertEqual(hits, tuple(i for i, s in enumerate(sums) if s > a))
                        self.assertLessEqual(len({i % u for i, s in enumerate(sums) if s != a}), 1)
                        self.assertEqual(sums.count(a-1), sums.count(a+1))
                        counts[len(hits)] += 1
                    actual = list(columns.candidates(u, a, t))
                    self.assertEqual(set(actual), allowed)
                    self.assertEqual(len(actual), len(allowed))
                    self.assertEqual(columns.count_by_excess(u, a, t), counts)

    def test_first_overrun(self):
        for u, a, s in [(2, 1, 3), (3, 1, 10), (10, 3, 17), (17, 5, 24), (24, 7, 55)]:
            f = blocks.floors(s)
            self.assertEqual(f[1:s], [(j*a-1)//u for j in range(1, s)])
            self.assertEqual(f[s]+1, (s*a-1)//u)
            for t in range(1, (s-1)//u+1):
                for w in columns.candidates(u, a, t):
                    ring = w*(2+s//len(w))
                    positions = columns.split_positions(w, u, a)
                    phases, den = columns.model_phases(w, u, a)
                    self.assertTrue(all(0 <= v < den for v in phases))
                    changes = [den*bit + phases[(i+1) % len(w)]-phases[i]
                               for i, bit in enumerate(w)]
                    self.assertLessEqual(max(abs(v - a*(den//u)) for v in changes), 1)
                    self.assertEqual(len(set(changes)) == 1, not positions)
                    first = next(j for j in range(1, s+1)
                                 if any(sum(ring[i:i+j]) >= f[j]+2 for i in range(len(w))))
                    self.assertEqual(first, u if positions else s)
                    self.assertEqual(sum(sum(ring[i:i+first]) == f[first]+2
                                         for i in range(len(w))), len(positions) if positions else t)

    def test_missing_hypotheses(self):
        # 总量对，但 110000 有四个连续 0；101000 合法但不以 3 为周期。
        self.assertIsNone(columns.split_positions((1, 1, 0, 0, 0, 0), 3, 1))
        self.assertEqual(columns.split_positions((1, 0, 1, 0, 0, 0), 3, 1), (0,))
        with self.assertRaises(ValueError):
            columns.count_by_excess(6, 2, 1)
        with self.assertRaises(ValueError):
            columns.split_positions((0, 0, 0), 3, 1)


class ResetBlockTests(unittest.TestCase):
    def test_run_bridge(self):
        # 按人数直接递推报三赢家，正走奇轮，不用 D 指标公式判定赢家。
        limit = 100000
        wins = [0]
        for n in range(1, limit + 1):
            wins.append((wins[-1] + 3) % n)
        ds = set(windows.thresholds(limit))
        fibers = {}
        for n in range(1, limit + 1):
            d = 2*n + 1
            end = d
            while end % 2:
                end = (3*end + 1)//2
            y = end//2
            last = wins[n] == n-1
            self.assertEqual(last, d in ds, n)
            if y <= limit:
                self.assertEqual(last, wins[y] == 0, n)
                if last:
                    fibers.setdefault(y, []).append(n)
            if last:
                x = d if d % 3 else 4*d + 1
                self.assertIn(x % 6, (1, 5))
                for _ in range(1 if d % 3 else 3):
                    x = windows.advance(x)[0]
                self.assertEqual(x, y)
        for y in range(2, limit + 1):
            if wins[y]:
                continue
            # 任何前驱 d≤2y，所以上面的正走范围覆盖每组全部人数。
            t, expected = 2*y + 1, []
            while t % 3 == 0:
                t //= 3
                expected.append((t << len(expected)) - 1)
            self.assertEqual(fibers.get(y, []), sorted(expected), y)
        self.assertEqual(fibers[31], [13, 20])
        self.assertNotIn(6, fibers)
        self.assertNotIn(1, fibers)
        # 旧版只处理紧挨偶数的奇项。多奇轮且须绕开 3 的倍数时：
        self.assertEqual(windows.advance(27), (31, 2))
        self.assertEqual([windows.advance(x)[0] for x in (109, 82, 41)], [82, 41, 31])

    def test_short_tail(self):
        from scripts.winner_windows import thresholds
        from bisect import bisect_right
        for y, s, x, k, pure in ((4, 1, 5, 3, 0), (31, 1, 41, 86, 0),
                                 (70, 3, 373, 1346, 1), (355, 1, 473, 3291, 0),
                                 (799, 3, 4261, 8737, 1), (9103, 1, 12137, 9126, 0)):
            ds = thresholds(y << k)
            i = bisect_right(ds, 2*y)
            self.assertEqual(ds[i-1:i+1], [2*y, 3*y])
            d = ds[i-2]
            self.assertEqual((s, x), (1, d) if d % 3 else (3, 4*d+1))
            self.assertIn(x % 6, (1, 5))
            j, power = 0, 1
            while 3*power < 1 << (k+j+1):
                j, power = j+1, 3*power
            gap = (1 << (k+j)) - power
            self.assertGreater(gap, 0)
            self.assertLess(gap*(3*x+1), power)
            self.assertGreater(ds[i+j-2], x << (k-s+1))
            self.assertEqual(ds[i+j-1] > y << (k+1), bool(pure))
            for v, excess in ((x << (k-s), 1), (y << k, pure)):
                count = 0
                for _ in range(k):
                    while v % 2:
                        v = (3*v+1)//2
                    v //= 2
                    winner = 3*v - ds[bisect_right(ds, 2*v)]
                    count += 3*winner < v
                self.assertEqual((v, count), (y, 2*k-j+excess))

    def test_layer_minimum(self):
        from scripts.reset_blocks import predecessors
        # 直接递推零基获胜位置，不用 D 表、指标恒等式或相位近似。
        reset = bytearray((300 << 12) + 1)
        winner = 0
        for v in range(1, len(reset)):
            winner = (winner + 3) % v
            reset[v] = 3*winner < v

        def trace(x: int, length: int) -> tuple[int, int]:
            count = 0
            for _ in range(length):
                while x % 2:
                    x = (3*x+1)//2
                x //= 2
                count += reset[x]
            return x, count

        paths = strict = 0
        for y in range(1, 301):
            layer = [y]
            for m in range(1, 13):
                layer = [x for t in layer for x in predecessors(t)]
                self.assertEqual(len(layer), len(set(layer)))
                self.assertIn(y << m, layer)
                minimum = trace(y << m, m)[1]
                for x in layer:
                    end, count = trace(x, m)
                    self.assertEqual(end, y)
                    self.assertGreaterEqual(count, minimum)
                    strict += count > minimum
                    paths += 1
        self.assertEqual((paths, strict), (115038, 1893))
        self.assertEqual(trace(20, 4), (2, 2))
        self.assertEqual(trace(32, 4), (2, 1))

    def test_invariant_boundary(self):
        # 截断图只连接两端均在界内的真实 F 边；不推断整条轨道颜色。
        limit = 30000
        parent = list(range(limit+1))

        def root(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for x in range(1, limit+1):
            y = (3*x+1)//2 if x % 2 else x//2
            if y <= limit:
                parent[root(x)] = root(y)
        colors = [root(x) == root(234) for x in range(limit+1)]
        self.assertEqual(colors[702:705], [True, False, True])
        self.assertTrue(all(colors[x] for x in (234, 468, 469)))
        self.assertEqual(colors[702], colors[704])
        self.assertNotEqual(colors[703], colors[234])
        for f in (colors, [root(x) % 2 for x in range(limit+1)]):
            def edge(x):
                return int(f[x] != f[x+1])

            def changes(k):
                return sum(edge(x) for x in range(2**k, 2**(k+1)))

            for k in range(12):  # 8 * 2^k <= limit
                lo, hi = 2**k, 2**(k+1)
                births = sum(f[n] == f[n+1] != f[3*n+2] for n in range(lo, hi))
                self.assertEqual(changes(k+1), changes(k)+2*births)
                mismatch = 0
                for n in range(lo, hi):
                    for r in range(3):
                        err = int(f[3*n+r] != f[n])
                        mismatch += err
                        self.assertLessEqual(err, edge(2*n)+sum(edge(3*n+a) for a in range(r, 2)))
                self.assertLessEqual(mismatch, 3*(2*changes(k+1)+changes(k+2)))
        # 702、703、704 横跨两条异色边，所属层是 [512,1024]。
        self.assertGreaterEqual(sum(colors[x] != colors[x+1] for x in range(512, 1024)), 2)

    def test_triple_horizons(self):
        from scripts.inverse_cover import unresolved_triples

        def walk(x, h):
            yield x
            for _ in range(h):
                if x & 1:
                    x = 3*x+1
                x //= 2
                yield x

        for k in range(9):
            for h in (0, 1, k+1, 2*k+1, 80):
                pending = 0
                for n in range(2**k, 2**(k+1)):
                    left, mid, right = (set(walk(2*n+i, h)) for i in range(3))
                    pending += not (mid & (left | right))
                self.assertEqual(unresolved_triples(k, h), pending)
        for args in ((-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                unresolved_triples(*args)
        # 10、11、12 前六轮末端及后续强制差；不拿小层估计渐近概率。
        for r in range(11):
            u = (-2*pow(9, -1, 2**r)) % 2**r
            for extra in range(1, 9):
                v = u + extra*2**r
                x = 2+9*v
                paths = [list(walk(10+64*v+i, 6+r)) for i in range(3)]
                for i in range(r+1):
                    outer = x // 2**i
                    self.assertEqual([path[6+i] for path in paths],
                                     [outer, 3**(i+1)*outer-1, outer])

    def test_stall_tail(self):
        # 直接比两路奇偶词；不预设等待相互独立。
        for d in range(1, 18):
            v = (3**d-1 & -(3**d-1)).bit_length()-1
            self.assertEqual(v, 1 if d % 2 else 1+(d & -d).bit_length())
            for length in range(1, 9):
                for shift in (0, 1, 8, 24):
                    same = 0
                    for z in range(2**length):
                        x, y = 2+9*z, 2+shift+9*3**d*z
                        for _ in range(length):
                            if (x ^ y) & 1:
                                break
                            x = (3*x+1)//2 if x & 1 else x//2
                            y = (3*y+1)//2 if y & 1 else y//2
                        else:
                            same += 1
                    self.assertIn(same, (0, 2**min(v, length)))
                    if shift == 0:
                        self.assertEqual(same, 2**min(v, length))

    def test_peak_pairs(self):
        from collections import Counter
        from scripts.inverse_cover import peak_pairs

        # 不用并查集。按正向 F 边建图，逐层找分量，记录每对的首通高度。
        first = {}
        marks = {}
        winner = 0
        for n in range(1, 531):
            winner = (winner+3) % n
            if n % 6 == 3:
                marks[n] = 3*winner < n
            adj = [set() for _ in range(n+1)]
            for x in range(1, n+1):
                y = (3*x+1 if x % 2 else x)//2
                if y <= n:
                    adj[x].add(y)
                    adj[y].add(x)
            labels = {}
            for x in range(1, n+1):
                if x in labels:
                    continue
                stack = [x]
                while stack:
                    y = stack.pop()
                    if y not in labels:
                        labels[y] = x
                        stack.extend(adj[y])
            live = Counter()
            for a in marks:
                for b in marks:
                    if marks[a] or not marks[b] or labels[a] != labels[b]:
                        continue
                    height = first.setdefault((a, b), n)
                    self.assertEqual(height % 6, 2)
                    if labels[a] != 1:
                        live[height] += 1
            self.assertEqual(peak_pairs(n), (sum(live.values()), dict(live)))
        with self.assertRaises(ValueError):
            peak_pairs(0)
        from scripts.inverse_cover import peak_profile
        for n, expected in [(4096, (2413, 1782, 337, 10)), (4615, (3748, 2977, 754, 14)),
                            (4616, (10, 8, 4, 1)), (8192, (29, 28, 12, 2)),
                            (65536, (2592, 2229, 567, 12))]:
            self.assertEqual(peak_profile(n), expected)
        self.assertEqual(peak_profile(1), (0, 0, 0, 0))

    def test_minimum_split_certificate(self):
        from fractions import Fraction as Q
        from scripts.inverse_cover import inverse_ceiling

        # 按真实前驱展开，模数在每次反走奇轮时缩小一档。
        def mass(x, length):
            if length == 0:
                return int(x % 3 != 0)
            weight = 5 * mass(2*x, length-1)
            if x % 3 == 2:
                weight += 6 * mass((2*x-1)//3, length-1)
            return weight

        for i in range(7):
            actual = max(mass(x, i) for x in range(1, 3**(i+1)+1))
            self.assertEqual(inverse_ceiling(i, i+1, even=5, odd=6), actual)
            self.assertGreaterEqual(inverse_ceiling(i, 2, even=5, odd=6), actual)
        for even, odd in ((0, 1), (1, -1)):
            with self.assertRaises(ValueError):
                inverse_ceiling(3, 2, even=even, odd=odd)
        bound = inverse_ceiling(300, 8, even=5, odd=6)
        self.assertLess(bound, 2**101 * 5**111 * 6**189)
        self.assertLess(3**63, 2**100)
        self.assertLess(6**6, 3*5**6)
        self.assertLess(3**200, 2**317)
        a, t, s = Q(101, 300), Q(117, 200), Q(1, 6)
        exponent = a*t/(a+t*(1-s))
        self.assertEqual(exponent, Q(11817, 49450))
        self.assertLess(exponent, Q(239, 1000))
        self.assertLess(Q(239, 1000)*Q(12, 5), Q(23, 40))
        self.assertLess(2**23*10000**40, 14903**40)
        self.assertLess(Q(239, 1000)*Q(7, 2), Q(84, 100))
        self.assertEqual(exponent/t, Q(404, 989))
        self.assertLess(Q(239, 1000)*Q(2, 3)+exponent/t, Q(23, 40))
        self.assertLess(Q(239, 1000)*Q(9, 5)+exponent/t, Q(84, 100))

    def test_low_windows(self):
        from scripts.inverse_cover import low_windows

        for z in (1, 2, 3, 7, 19, 82, 719, 3077, 2**100+1):
            for depth in (0, 1, 6, 14, 25):
                windows = {r: low_windows(z, depth, r) for r in (1, 2, 5)}
                for r, values in windows.items():
                    self.assertLessEqual(len(values), 2*depth*r+1 +
                                         sum((i+1)*(1+i*r) for i in range(depth+1)))
                stack = [(z, 0, z)]
                while stack:
                    x, t, low = stack.pop()
                    self.assertIn(low, windows[1])
                    for r, values in windows.items():
                        if x <= r*low:
                            self.assertIn(x, values)
                    if t == depth:
                        continue
                    for y in (2*x, (2*x-1)//3 if x % 3 == 2 else z):
                        if y != z:  # 禁止反向绕回目标，正向必须首次到达
                            stack.append((y, t+1, min(low, y)))
        self.assertEqual(low_windows(1, 0), {1})
        self.assertEqual(low_windows(10, 1), {1, 2, 3, 6, 10, 19, 20})
        for args in ((0, 1, 1), (7, -1, 1), (7, 1, 0)):
            with self.assertRaises(ValueError):
                low_windows(*args)

    def test_minimum_split_windows(self):
        from fractions import Fraction as Q
        from math import comb

        # 先正走，再独立用整数不等式检查两个夹窗；同一条路的所有首次终点都算。
        cuts = {}
        depth = 35
        for start in range(1, 2001):
            x, power, seen = start, 1, set()
            minimum, y, r, numerator = Q(1), start, 0, 1
            for i in range(depth+1):
                if x in seen:
                    break
                seen.add(x)
                if Q(power, 2**i) < minimum:
                    minimum, y, r, numerator = Q(power, 2**i), x, i, power
                scale = power//numerator
                delta = x*2**(i-r)-y*scale
                self.assertTrue(0 <= 2*delta <= (i-r)*scale)
                self.assertTrue(0 <= 2*(x*2**i-start*power)*numerator <= i*power*2**r)
                cuts.setdefault(x, set()).add(y)
                if x % 2:
                    power *= 3
                    x = 3*x+1
                x //= 2
        self.assertGreater(len(cuts[1]), 0)
        self.assertTrue(all(len(group) <= comb(depth+3, 3) for group in cuts.values()))

    def test_exit_census(self):
        from scripts.inverse_cover import exit_census, inverse_ceiling

        # 直接沿每个点回溯前驱，独立核对各出口的成员及距离。
        for n in range(1, 145):
            for depth in (0, 1, n.bit_length(), n):
                def f(x):
                    return (3*x+1 if x % 2 else x)//2

                expected = {}
                for root in range(1, n+1):
                    x = f(root)
                    if x <= n:
                        continue
                    seen = set()
                    while n < x <= 3*n and x not in seen:
                        seen.add(x)
                        x = f(x)
                    if x > n:
                        continue
                    seen.clear()
                    while f(x) <= n and x not in seen:
                        seen.add(x)
                        x = f(x)
                    if x == root:
                        continue
                    if x in seen:
                        cycle = {x}
                        while f(x) not in cycle:
                            x = f(x)
                            cycle.add(x)
                        x = min(cycle)
                    stack = [(root, 0)]
                    pair = [0, 0]
                    while stack:
                        v, k = stack.pop()
                        if v % 2 and v % 3:
                            pair[int(k > depth)] += 1
                        if 2*v <= n:
                            stack.append((2*v, k+1))
                        if v % 3 == 2:
                            stack.append(((2*v-1)//3, k+1))
                    expected[root] = (x, *pair)
                self.assertEqual(exit_census(n, depth), expected)
        with self.assertRaises(ValueError):
            exit_census(1, -1)
        self.assertLess(inverse_ceiling(300, 8)**4, 2**779 * 3**756)
        self.assertLess(2**67 * 10000**120, 14903**120)
        for n, q, expected in ((4096, 12, (861, 237, 1, 16)),
                               (65536, 16, (10758, 480, 34, 26)),
                               (262144, 18, (42616, 1238, 92, 30)),
                               (262144, 54, (42616, 57, 4, 225))):
            values = exit_census(n, q).values()
            self.assertEqual((sum(a+b for _, a, b in values), sum(b for _, _, b in values),
                              sum(b > 0 for _, _, b in values), max(a for _, a, _ in values)),
                             expected)

    def test_survivor_components(self):
        from fractions import Fraction as Q
        from scripts.inverse_cover import component_law, survivor_components
        for n in range(4, 100):
            # Independent forward labels: first outside point or least cycle vertex.
            labels, exits = {}, {}
            for x in range(1, n+1):
                path, y = [], x
                while y <= n and y not in path:
                    path.append(y)
                    y = (3*y+1)//2 if y % 2 else y//2
                exits[x] = len(path) if y > n else n+1
                labels[x] = y if y > n else min(path[path.index(y):])
            for k in (0, n.bit_length()-1, n):
                live = [x for x in labels if exits[x] > k]
                roots = [x for x in live if 4*x > n and x % 6 == 4]
                expected = {}
                for v in set(labels.values()):
                    first = min(x for x in labels if labels[x] == v)
                    a = sum(labels[x] == v for x in live)
                    if a:
                        expected[first] = (a, sum(labels[x] == v for x in roots))
                self.assertEqual(survivor_components(n, k), expected)
                def pairs(xs, ys):
                    return Q(sum(labels[x] == labels[y] for x in xs for y in ys), len(xs)*len(ys))
                if not roots:
                    with self.assertRaises(ValueError):
                        component_law(n, k)
                    continue
                tv, aa, ar, rr = component_law(n, k)
                self.assertEqual((aa, ar, rr), (pairs(live, live), pairs(live, roots), pairs(roots, roots)))
                self.assertEqual(tv, sum(max(Q(0), Q(a, len(live))-Q(b, len(roots)))
                                         for a, b in expected.values()))
                self.assertLessEqual(abs(aa-ar), tv)
                self.assertLessEqual(abs(rr-ar), tv)
        self.assertEqual(component_law(6, 2), (Q(1, 4), Q(5, 8), Q(3, 4), Q(1)))
        self.assertEqual(survivor_components(4096, 12)[27], (1001, 165))
        self.assertLess(component_law(4096, 12)[0], Q(1, 50))
        self.assertLess(component_law(4096, 12)[2], Q(13, 25))
        with self.assertRaises(ValueError):
            component_law(3, 0)

    def test_late_transfer(self):
        from collections import Counter
        from scripts.inverse_cover import (early_interval, late_counts, late_transfer,
                                           transfer_exceptions)
        for n in range(4, 145):
            # Find the basin by adding preimages until stable, without using labels.
            nxt = {x: (3*x+1)//2 if x % 2 else x//2 for x in range(1, n+1)}
            good = {1}
            while True:
                grown = good | {x for x, y in nxt.items() if y in good}
                if grown == good:
                    break
                good = grown
            roots = {x for x in nxt if x % 6 == 4 and 4*x > n}
            alive = set(nxt)
            for k in range(10):
                low, high = early_interval(n, k)
                self.assertTrue(low <= len(alive) <= high)
                late = alive-good
                self.assertEqual(late_counts(n, k), (len(late), len(late & roots)))
                alive = {x for x, y in nxt.items() if y in alive}
        self.assertEqual(late_counts(6, 2), (1, 0))
        self.assertEqual(late_counts(4096, 12), (1017, 168))
        self.assertEqual(late_counts(4616, 12), (29, 5))
        self.assertEqual(early_interval(4096, 12), (2026, 3122))
        for n in (24, 73, 256, 4096, 7200, 65536):
            loads = Counter()
            for y in range(1, n//24+1):
                if y % 3 == 0:
                    continue
                r = late_transfer(y, n)
                loads[r] += 1
                self.assertTrue(n < 4*r <= 4*n and r % 6 == 4)
                x = r
                for _ in range(n.bit_length()+4):
                    if x == y:
                        break
                    x = (3*x+1)//2 if x % 2 else x//2
                    self.assertLessEqual(x, n)
                self.assertEqual(x, y)
            self.assertLessEqual(max(loads.values()), 4)
            if n == 7200:
                self.assertEqual(loads[2368], 4)
            images = list(range(1, n+1))
            for t in range(12):
                exceptions = sum(y % 3 == 0 or 24*y > n for y in images)
                self.assertLessEqual(exceptions, transfer_exceptions(n, t))
                images = [(3*x+1)//2 if x % 2 else x//2 for x in images]
        for y, n in ((0, 24), (1, 23), (3, 72)):
            with self.assertRaises(ValueError):
                late_transfer(y, n)
        for fun in (early_interval, transfer_exceptions, late_counts):
            with self.assertRaises(ValueError):
                fun(24, -1)

    def test_peak_capacity(self):
        from fractions import Fraction as Q
        from itertools import product
        from scripts.inverse_cover import peak_loss, peak_capacity, peak_crossing, band_capacity
        # Independent word enumeration: track both the terminal and the peak
        # of every word, and stop only the crossing charge on a first hit.
        means = [Q(1)]
        losses = [Q(0)]
        for n in range(1, 11):
            hit = weight = mean = loss = Q(0)
            for bits in product((0, 1), repeat=n):
                q = highest = Q(1)
                for b in bits:
                    q *= Q(1+2*b, 2)
                    if highest <= 8 < q:
                        hit += 1
                        weight += 1/q
                    highest = max(highest, q)
                mean += 1/highest
                loss += max(0, 1-1/q)
            means.append(mean/2**n)
            losses.append(loss/2**n)
            self.assertEqual(losses[-1], peak_loss(n))
            self.assertEqual((hit/2**n, weight/2**n), peak_crossing(n))
            self.assertEqual(n*means[n], sum((1-losses[k])*means[n-k] for k in range(1, n+1)))
        self.assertEqual(peak_crossing(6), (Q(1, 64), Q(1, 729)))
        a, b = peak_capacity()
        c, d = band_capacity()
        self.assertTrue(Q(59298260011018, 10**14) < a <= b < Q(59298260011019, 10**14))
        self.assertTrue(Q(738162300747, 10**12) < c <= d < Q(738162300748, 10**12))
        self.assertLess(d, 5*a/4)
        for fun in (peak_capacity, peak_loss, band_capacity):
            with self.assertRaises(ValueError):
                fun(0)

    def test_main_counts(self):
        from scripts.inverse_cover import main_counts
        from scripts.rounding_chains import root_band
        for n in range(1, 171):
            good = set()
            for start in range(1, n+1):
                x, seen = start, set()
                while 1 < x <= n and x not in seen:
                    seen.add(x)
                    x = (3*x+1)//2 if x % 2 else x//2
                if x == 1:
                    good.add(start)
            self.assertEqual(main_counts(n), (len(good), sum(x % 6 in (1, 5) for x in good),
                                               sum(x % 6 == 4 and 4*x > n for x in good)))
        for k in range(1, 10):
            words = set()
            for r in root_band(8 << k):
                x, bits = r//2, 0
                for _ in range(k):
                    bits = 2*bits+x%2
                    x = (3*x+1)//2 if x % 2 else x//2
                words.add(bits)
            self.assertEqual(words, set(range(2**k)))
        self.assertEqual(main_counts(4096), (1600, 349, 245))

    def test_outside_profile(self):
        from scripts.inverse_cover import outside_profile
        # Follow actual arrows until a first exit or a cycle. Distinct final
        # interior sources (not merely their common outside image) stay separate.
        from collections import Counter
        for n in range(1, 241):
            def label(x):
                seen = {}
                while x not in seen:
                    seen[x] = len(seen)
                    if x % 2:
                        y = (3*x+1)//2
                    else:
                        y = x//2
                    if y > n:
                        return ('exit', x)
                    x = y
                return ('cycle', min(list(seen)[seen[x]:]))

            main = label(1)
            outside = {i: label(i) for i in range(1, n+1) if label(i) != main}
            sizes = Counter(v for i, v in outside.items() if i % 6 in (1, 5))
            self.assertEqual(outside_profile(n), (max(sizes.values(), default=0),
                                                 sum(sizes.values()), min(outside, default=0)))
        self.assertEqual(outside_profile(3), (0, 0, 3))
        self.assertEqual(outside_profile(4096), (253, 1016, 27))
        self.assertEqual(outside_profile(4616), (13, 871, 255))
        with self.assertRaises(ValueError):
            outside_profile(0)

    def test_merger_profile(self):
        from scripts.inverse_cover import merger_profile
        self.assertEqual(merger_profile(1), (1, 1, 1, 0))  # 闭圈不合并
        self.assertEqual(merger_profile(21), (5, 2, 3, 0))
        self.assertEqual(merger_profile(109), (20, 4, 16, 2))
        for n, old, new, edges, largest, thick in (
                (1000, 168, 35, 133, 24, 7), (10000, 1668, 330, 1338, 9, 4),
                (100000, 16668, 3276, 13392, 43, 7)):
            self.assertEqual(merger_profile(n), (old, new, edges, largest))
            self.assertEqual(merger_profile(n, 2), (old, new, edges, thick))
        with self.assertRaises(ValueError):
            merger_profile(10, -1)

    def test_return_density(self):
        from fractions import Fraction as Q
        from itertools import product
        from scripts.inverse_cover import return_density

        # 不使用旋转公式。直接枚举从低处出来的奇偶词并求各个线性限制的交。
        mass = Q(0)
        for r in range(1, 11):
            for word in product((1, 3), repeat=r-1):
                lo, hi, slope = Q(2, 3), Q(1), Q(1)
                for bit in (3, *word):
                    slope *= Q(bit, 2)
                    lo, hi = max(lo, 1/slope), min(hi, 3/slope)
                mass += max(Q(0), min(hi, 2/slope)-lo)/2**(r+1)
            self.assertEqual(return_density(r)[0], mass)
        lo, hi = return_density(80)
        self.assertTrue(Q(133914006275324683, 10**18) < lo < hi < Q(133914006275324684, 10**18))
        self.assertLess(3**6309, 2**10000)
        self.assertLess(10000**10000, 2**9500*6309**6309*3691**3691)
        with self.assertRaises(ValueError):
            return_density(-1)

    def test_delayed_root(self):
        from scripts.inverse_cover import delayed_root

        # 不建指数大的全图。先逐轮走完上升段，再直接抽掉两段 2 因子。
        for cut in (2**27000, 3**20000, 2**34986, 2**80000, 2**81000-1):
            x, r, top, steps = delayed_root(cut)
            self.assertTrue(x % 6 == 1 and x <= cut)
            self.assertTrue(3*cut < top < 8*cut)
            for _ in range(r):
                self.assertEqual(x % 2, 1)
                x = (3*x+1)//2
            self.assertEqual(x, top)
            peak = top
            x //= 2
            used = 0
            for _ in range(2):
                self.assertEqual(x % 2, 1)
                value = 3*x+1
                peak = max(peak, value//2)
                exponent = (value & -value).bit_length()-1
                used += exponent
                x = value >> exponent
            self.assertEqual((x, used), (1, steps))
            self.assertLessEqual(peak, 9*cut)
            if cut == 2**34986:
                self.assertEqual(peak, 8*cut)
                self.assertGreater(peak, top)
        for small in (0, 1, 2**1000):
            with self.assertRaises(ValueError):
                delayed_root(small)

    def test_donor_paths(self):
        from scripts.inverse_cover import donor_root
        for run in range(1, 6):
            for seed in (1, 5, 7, 11, 13, 17, 55):
                steps = 2*3**(run+3)+7
                w, x, u = donor_root(seed, steps, run)
                n = 7*u
                for _ in range(run):
                    self.assertTrue(w % 2 and w % 3)
                    w = (3*w+1)//2
                self.assertEqual(w, x)
                self.assertTrue(x % 2 and x % 3 and x <= n)
                self.assertEqual((3*x+1)//2, 8*u)
                self.assertTrue(n < 8*u <= 3*n and 4*u <= n)
                w = u
                for _ in range(steps):
                    w = (3*w+1)//2 if w % 2 else w//2
                    self.assertLessEqual(w, n)
                self.assertEqual(w, seed)
        with self.assertRaises(ValueError):
            donor_root(7, 200, 0)

    def test_high_returns(self):
        from scripts.inverse_cover import high_returns

        def step(x):
            return (3*x+1 if x % 2 else x)//2

        def labels(n, edges):
            graph = [set() for _ in range(n+1)]
            for x, y in edges:
                if y <= n:
                    graph[x].add(y)
                    graph[y].add(x)
            label = [0]*(n+1)
            for root in range(1, n+1):
                todo = [root]
                while todo:
                    x = todo.pop()
                    if not label[x]:
                        label[x] = root
                        todo.extend(graph[x])
            return label

        for cut in range(1, 401):
            full = labels(3*cut, ((x, step(x)) for x in range(1, 3*cut+1)))
            returns = high_returns(cut)
            used = set()
            expected = {}
            for x in range(1, cut+1):
                y = step(x)
                if y <= cut:
                    continue
                while cut < y <= 3*cut:
                    self.assertNotIn(y, used)
                    used.add(y)
                    y = step(y)
                if y <= cut:
                    expected[x] = y
            self.assertEqual(returns, expected)
            self.assertEqual(len(returns), len(set(returns.values())))
            reduced = labels(cut, [(x, step(x)) for x in range(1, cut+1)] + list(returns.items()))
            self.assertEqual(reduced, full[:cut+1])
        first = {}
        for cut in range(1, 110):
            low = labels(cut, ((x, step(x)) for x in range(1, cut+1)))
            sources = {}
            for x, y in high_returns(cut).items():
                if low[x] != low[y]:
                    sources.setdefault(low[y], set()).add(low[x])
            for sink, group in sources.items():
                if len(group) >= 2:
                    first.setdefault(sink == 1, (cut, sink, group))
        self.assertEqual(first, {True: (21, 1, {7, 21}), False: (109, 27, {55, 109})})
        self.assertEqual(high_returns(10), {7: 10, 9: 7})
        self.assertEqual(high_returns(1), {1: 1})
        with self.assertRaises(ValueError):
            high_returns(0)

    def test_component_certificates(self):
        from itertools import product
        from scripts.inverse_cover import band_words, inverse_ceiling

        # 逐词直接比较任意两时刻的倍率，不维护动态极值。
        for length in range(10):
            for width in (1, 3, 5, 24):
                count = 0
                for word in product((1, 3), repeat=length):
                    scale = [1]
                    for factor in word:
                        scale.append(scale[-1]*factor)
                    count += all(a*2**j <= width*b*2**i
                                 for i, a in enumerate(scale) for j, b in enumerate(scale))
                self.assertEqual(band_words(length, width), count)
        self.assertEqual(band_words(48, 5), 43130880)
        self.assertLess(43130880, 2**26)
        self.assertEqual(band_words(120, 24), 1155492804928158183653540765424)
        self.assertEqual(band_words(1200, 6).bit_length(), 637)
        self.assertEqual(band_words(4800, 45).bit_length(), 4030)

        # 直接展开真实前驱：精度超过长度时，末端模 3 仍确定。
        def mass(x, n):
            if n == 0:
                return int(x % 3 != 0)
            result = 2*mass(2*x, n-1)
            if x % 3 == 2:
                result += 3*mass((2*x-1)//3, n-1)
            return result

        for length in range(7):
            actual = max(mass(x, length) for x in range(1, 3**(length+1)+1))
            self.assertEqual(inverse_ceiling(length, length+1), actual)
            self.assertGreaterEqual(inverse_ceiling(length, 2), actual)
        self.assertLess(3**63, 2**100)
        self.assertLess(inverse_ceiling(100, 7), 2**67*3**63)
        for args in ((-1, 1), (10, 0)):
            with self.assertRaises(ValueError):
                band_words(*args)
            with self.assertRaises(ValueError):
                inverse_ceiling(*args)

    def test_peak_delayed_audit(self):
        from scripts.inverse_cover import peak_pairs, peak_profile

        # G(T) 给出全部首通高度。截取其中不超过 N 的项，不能重算成 (T/2,T]。
        for audit in (1, 200, 530, 1024, 4615, 4616, 8192):
            _, all_pairs = peak_pairs(audit)
            for n in {1, (audit+1)//2, audit, max(1, audit-1)}:
                live = {h: q for h, q in all_pairs.items() if h <= n}
                self.assertEqual(peak_pairs(n, audit=audit), (sum(live.values()), live))
                self.assertLessEqual(peak_profile(n, audit=audit)[-1], peak_profile(n)[-1])
        with self.assertRaises(ValueError):
            peak_pairs(20, audit=19)
        for n, t, expected in [(4096, 4616, (5, 5, 4, 2)), (4096, 8192, (1, 1, 0, 0)),
                               (65536, 131072, (481, 412, 113, 5)),
                               (65536, 262144, (321, 271, 77, 5))]:
            self.assertEqual(peak_profile(n, audit=t), expected)

    def test_two_height_lifts(self):
        from scripts.inverse_cover import bridge_odd

        cases = set()
        for y in range(5, 601, 2):
            if not y % 3:
                continue
            for n in (y << 64, 1 << 100, 3**80):
                e = (9*n//(4*y)).bit_length()-1
                t, steps = y, e
                if 7*(y << e) < 9*n:
                    a = next(i for i in range(1, 5) if (y << i) % 9 in (4, 7))
                    t, steps = ((y << a)-1)//3, e+2-a
                cases.add((y % 9, t == y))
                v = bridge_odd(t, steps, 2, 8)
                self.assertTrue(8*v > n >= 4*v)
                self.assertEqual(v % 18, 17)
                x = v
                for _ in range(e+2 if t != y else steps):
                    x = (3*x+1)//2 if x % 2 else x//2
                    self.assertLess(x, 4*v)
                self.assertEqual(x, y)
        self.assertEqual(len(cases), 12)

    def test_odd_unit_charge(self):
        from collections import Counter

        charges = Counter()
        for z in range(3, 300001, 6):
            t = (3*z+1)//2
            if t % 4 == 0:
                u = (t//2-1)//3
                self.assertEqual((3*u+1)//2, t//4)
                self.assertEqual(u % 6, 5)
            else:
                u = t if t % 2 else t//2
                self.assertEqual(u % 9, 5 if t % 2 else 7)
            self.assertIn(u % 6, (1, 5))
            self.assertLessEqual(u, t)
            charges[u] += 1
        self.assertEqual(max(charges.values()), 2)
        self.assertEqual(charges[5], 2)  # z=3、21 都送到 5。

    def test_peak_lifts(self):
        from fractions import Fraction
        from scripts.winner_windows import thresholds

        base = Fraction(3, 2)
        d = 64/base**10
        for gap in (d, base/d**3):
            self.assertTrue(1 < gap < Fraction(9, 8))
        for y in range(1, 400, 2):
            if y % 3 == 0:
                continue
            for bits in (80, 97, 180):
                n = 2**bits
                e = max(i for i in range(1, bits) if (y << i) <= n//2 and (y << i) % 9 == 1)
                marks = set()
                for j in range(4):
                    z = ((y << (e-6*j))-1)//3
                    self.assertEqual(z % 6, 3)
                    self.assertTrue(n <= z*2**27 and 4*z <= n)
                    t = (3*z+1)//2
                    self.assertLessEqual(t, n//4)
                    while t % 2 == 0:
                        t //= 2
                    self.assertEqual(t, y)
                    marks.add(3*(3*z-thresholds(z)[-1]) < z)
                self.assertEqual(marks, {False, True})
        for v in range(17, 2000, 18):
            h = 4*v
            z = (2*h-1)//3
            self.assertEqual((h % 72, z % 6, (3*z+1)//2), (68, 3, h))
            self.assertGreater(2*z, h)

    def test_pooled_triples(self):
        from scripts.inverse_cover import pooled_triples, unresolved_triples

        # 逐点建邻接表，洪泛标号，不用并查集和尾段缓存。
        for k in range(7):
            lo = 2 << k
            for h in (0, 1, k+1, 2*k+1, 19):
                adj = {}
                for x in range(lo, 2*lo+1):
                    adj.setdefault(x, set())
                    for _ in range(h):
                        y = (3*x+1 if x & 1 else x)//2
                        adj[x].add(y)
                        adj.setdefault(y, set()).add(x)
                        x = y
                label = {}
                for x in adj:
                    if x in label:
                        continue
                    todo = [x]
                    while todo:
                        y = todo.pop()
                        if y not in label:
                            label[y] = x
                            todo.extend(adj[y])
                w = sum(label[i] not in (label[i-1], label[i+1])
                        for i in range(lo+1, 2*lo, 2))
                self.assertEqual(pooled_triples(k, h), w)
                self.assertLessEqual(w, unresolved_triples(k, h))
        for k, h, u, w in [(6, 19, 23, 0), (9, 10, 234, 58), (12, 13, 1774, 357),
                           (12, 25, 1568, 138), (12, 37, 1353, 61)]:
            self.assertEqual((unresolved_triples(k, h), pooled_triples(k, h)), (u, w))
        for args in ((-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                pooled_triples(*args)

    def test_inverse_bridge(self):
        from scripts.inverse_cover import bridge_odd, prescribe_prefix
        # 独立正走到下两个奇数；不是把闭式代回闭式。
        for y in (1, 5, 7, 11, 17, 55, 97):
            for digits in range(4):
                period = 2 * 3**(digits+1)
                for steps in (period+1, period+8):
                    used = set()
                    for residue in range(3**digits):
                        z = bridge_odd(y, steps, digits, residue)
                        self.assertTrue(z > 0 and z % 2 == 1)
                        self.assertEqual(z % 3**digits, residue)
                        self.assertNotIn(z, used)
                        used.add(z)
                        u = z
                        for _ in range(2):
                            v = 3*u+1
                            u = v // (v & -v)
                        self.assertEqual(u, y)
                        self.assertEqual(9*z+3+(3*z+1 & -(3*z+1)), y << steps)
        for word in ('', '0', '1', '001', '101', '111', '10110'):
            for residue in range(9):
                z = prescribe_prefix(7, 1600, word, 2, residue)
                self.assertEqual(z % 9, residue)
                for c in word:
                    self.assertEqual(z % 2, int(c))
                    z = (3*z+1 if z % 2 else z)//2
                self.assertEqual(z % 2, 1)
                for _ in range(2):
                    v = 3*z+1
                    z = v // (v & -v)
                self.assertEqual(z, 7)
        for args in [(3, 25, 1, 0), (4, 25, 1, 0), (7, 18, 1, 0)]:
            with self.assertRaises(ValueError):
                bridge_odd(*args)

    def test_convergent_gain_witnesses(self):
        from scripts.inverse_cover import prescribe_prefix
        from scripts.gain_ray import first_loss
        for n in (1, 2, 3):
            steps = 2*3**(3*n+1)+1
            z = prescribe_prefix(1, steps, '1'*n, 2*n, 0)
            self.assertEqual((z+1) % 2**n, 0)
            self.assertEqual(z % 3**(2*n), 0)
            self.assertIsNone(first_loss(z, n))
            for _ in range(n):
                z = (3*z+1)//2
            for _ in range(2):
                v = 3*z+1
                z = v // (v & -v)
            self.assertEqual(z, 1)

    def test_critical_density(self):
        from fractions import Fraction as Q
        from scripts.inverse_cover import critical_density
        self.assertEqual(critical_density(0), [1])
        self.assertEqual(critical_density(1), [0, 2, 1])
        self.assertEqual(critical_density(2)[4], Q(22, 7))
        law = [Q(1)]
        for n in range(1, 6):
            size = 3**n
            half = pow(2, -1, size)
            # Direct Syracuse series: group e>=1 by its period modulo 3^n.
            period = 2*size//3
            expanded = [Q(0)]*size
            for i, v in enumerate(law):
                for j in range(1, period+1):
                    target = (3*i+1)*pow(half, j, size) % size
                    expanded[target] += 3*v*Q(2**(period-j), 2**period-1)
            law = expanded
            if n == 1:
                self.assertEqual(law, [0, 1, 2])  # wrong if used without changing clocks
            values = critical_density(n)
            self.assertEqual(values, [law[2*i % size] for i in range(size)])
            self.assertEqual(sum(values), size)
            self.assertGreaterEqual(values[size//2], Q(3, 2)**n)
            # Independent check in the first clock: apply a odd maps, then halve.
            # Once a>=n all odd images agree, so merge the geometric tail exactly.
            moved = [Q(0)]*size
            for x, mass in enumerate(values):
                y = x
                for j in range(n):
                    moved[y*half % size] += mass/2**(j+1)
                    y = (3*y+1)*half % size
                moved[y*half % size] += mass/2**n
            self.assertEqual(moved, values)
            self.assertEqual([sum(values[i::size//3])/3 for i in range(size//3)],
                             critical_density(n-1))
        with self.assertRaises(ValueError):
            critical_density(-1)

    def test_stopped_mass(self):
        from fractions import Fraction as Q
        from scripts.inverse_cover import stopped_mass
        self.assertEqual(stopped_mass(1, 0), (0, 0, 0, 1, 0))
        self.assertEqual(stopped_mass(1, 1), (Q(1, 16), Q(81, 256), Q(1, 4), Q(111, 256), 1))
        for k in (1, 2, 8, 32, 128):
            p, high, low, live, time = stopped_mass(k, 32)
            self.assertEqual(high+low+live, 1)
            self.assertTrue(4*k*p <= high < 6*k*p)
            self.assertLessEqual(low, Q(1, 2))
            self.assertTrue(high > Q(1, 2) and time < 5)
        # Independent recursion: branch probability and product-weighted
        # probability use different geometric laws. No aggregation by level.
        def cross(x, n, ratio):
            if n == 0:
                return Q(0)
            y, tail, total = x/2, Q(1), Q(0)
            while y < 4:
                if y > Q(1, 2):
                    total += (1-ratio)*tail*cross(y, n-1, ratio)
                y *= Q(3, 2)
                tail *= ratio
            return total+tail
        self.assertEqual(stopped_mass(2, 5)[:2],
                         (cross(Q(1), 5, Q(1, 2)), cross(Q(1), 5, Q(3, 4))))
        for args in [(0, 1), (2, -1), (1.5, 3)]:
            with self.assertRaises(ValueError):
                stopped_mass(*args)

    def test_height_weights(self):
        from scripts import inverse_cover as inv
        from fractions import Fraction as Q
        self.assertGreater(10007**1000, 2*10000**1000)
        self.assertEqual(Q(1, 6)+Q(1999, 2000)*Q(2503, 3000)-1, Q(3497, 6000000))
        w = inv.height_weights()
        self.assertEqual(inv.check_height_weights(w), (87752142, 10000000000, 1988262110))
        # Independent last step: enumerate all higher digits for each branch;
        # no grouping by smaller moduli and no use of transfer in this oracle.
        size = 177147
        self.assertEqual(len(w), size)
        self.assertEqual(sum(w), 98023560898913)
        self.assertEqual(len(inv.HEIGHT_FACTORS), 11)
        total = 0
        minimum = None
        for y in range(size):
            if not y % 3:
                self.assertEqual(w[y], 0)
                continue
            value = 0
            for a, coeff in enumerate(inv.HEIGHT_FACTORS):
                power = 3**a
                if (2*y+1) % power:
                    break
                child = min(w[((2*(y+j*size)+1)//power * 2**a-1) % size]
                            for j in range(power))
                value += coeff*child
            total += value
            diff = value-1000700*w[y]
            minimum = diff if minimum is None else min(minimum, diff)
        self.assertEqual(total, 98095354145014905101)
        self.assertEqual(minimum, 1988262110)
        with self.assertRaises(ArithmeticError):
            inv.check_height_weights(inv.units(11))
        bad = w.copy()
        bad[3] = 1
        with self.assertRaises(ValueError):
            inv.check_height_weights(bad)
        for factors in [(1, 1), (-1,)]:
            with self.assertRaises(ValueError):
                inv.transfer([0, 1, 1], factors=factors)

    def test_first_crossing_roots(self):
        from scripts.reset_blocks import predecessors
        from scripts.rounding_chains import root_band
        # In the S clock, 1 is periodic. The naive inverse tree repeats it.
        self.assertIn(1, list(predecessors(1)))
        for t in range(2, 42):
            if not t % 3:
                continue
            bound = 128*t
            # Independently read actual root paths, with no inverse formulas.
            reached = set()
            for root in root_band(bound):
                x, seen = root, set()
                while 2 < x <= bound and x not in seen:
                    seen.add(x)
                    if x == 2*t:
                        reached.add(root)
                        break
                    x //= 2
                    while x % 2:
                        x = (3*x+1)//2
            self.assertTrue(reached)
            # Every first crossing of a smaller box yields a distinct odd
            # part: two such points with the same odd part would be >2 apart
            # in ratio or exactly a factor 2, impossible in (Y,2Y].
            threshold = bound//8
            frontier, seen, stack = set(), set(), [t]
            while stack:
                y = stack.pop()
                if y in seen:
                    self.fail('unexpected repeated inverse node')
                seen.add(y)
                if y > threshold:
                    frontier.add(y)
                else:
                    stack.extend(x for x in predecessors(y) if x % 3)
            self.assertTrue(all(threshold < y <= 2*threshold for y in frontier))
            self.assertEqual(len(frontier), len({y//(y & -y) for y in frontier}))
            self.assertTrue({r//(r & -r) for r in reached} >= {y//(y & -y) for y in frontier})

    def test_inverse_transfer(self):
        from scripts import inverse_cover as inv
        # 不用压缩递推：逐支扫描全部可能的高位，按逆像定义求最小权。
        for b in range(1, 6):
            modulus = 3**b
            v = [(i*41+7) % 31 for i in range(modulus)]
            for odd_only in (False, True):
                expected = []
                for y in range(modulus):
                    total = 0
                    for h in range(int(odd_only), b):
                        d = 3**h
                        if (2*y+1) % d == 0:
                            total += min(v[(((2*(y+j*modulus)+1)//d << h)-1) % modulus]
                                         for j in range(d))
                    expected.append(total)
                self.assertEqual(inv.transfer(v, odd_only=odd_only), expected)
        for invalid in ([], [1], [1]*6, [-1, 0, 1]):
            with self.assertRaises(ValueError):
                inv.transfer(invalid)
        # 每个 3^4 单位类都有一条长九的奇前驱路径。直接正向枚举，未用前驱公式。
        targets = {y for y in range(1, 82) if y % 3}
        reached = set()
        for start in range(1, 82*2**9, 2):
            if start % 3:
                y = start
                for _ in range(9):
                    y = self.step(y)
                reached.add(y)
        self.assertTrue(targets <= reached)

    def test_inverse_growth(self):
        from scripts import inverse_cover as inv
        self.assertEqual(inv.certify(), (38822732212, 392191998174, 22373226970))
        with self.assertRaises(ValueError):
            inv.suffix_gap(6, 2)
        with self.assertRaises(ArithmeticError):
            inv.suffix_gap(7, 1)
        for root, size, odds, least in [(7, 14, 3, 4), (55, 28, 10, 3)]:
            lo, hi = inv.suffix_gap(root, 2)
            self.assertLessEqual(lo, hi)
            self.assertEqual(lo*10**6//1, 38840 if root == 7 else 13801)
            counts = []
            for start in range(1, (root << 8)+1):
                if start % 3 == 0:
                    continue
                y = start
                for _ in range(8):
                    y = self.step(y)
                if y == root:
                    states = windows.sample(start, 11)
                    counts.append((start, sum(3*winner(v) < v for v in states[1:])))
            self.assertEqual((len(counts), sum(z % 2 for z, _ in counts)), (size, odds))
            self.assertEqual(min(c for _, c in counts), least)
        # 55 的后缀缺口不足以覆盖长度 24，且整字确实仍是旋转字。
        states = windows.sample(20521, 25)
        self.assertEqual(states[22], 55)
        bits = [int(3*winner(y) < y) for y in states[1:]]
        self.assertEqual(sum(bits), 7)
        self.assertEqual(blocks.block_counts(bits, 24)[-1], 0)

    def test_truncated_swaps(self):
        from bisect import bisect_right
        from fractions import Fraction as Q
        b = Q(3, 2)
        ds = windows.thresholds(10**30)
        lo, hi = ds[100]/b**100, (ds[100]+1)/b**100
        xs = [27]
        for _ in range(23):
            xs.append(self.step(xs[-1]))
        self.assertEqual(xs[-1], 40)
        actual = [int(3*winner(v) < v) for v in xs[1:]]
        product, marks = Q(1), []
        for i in reversed(range(len(xs))):
            v = xs[i]
            if i < len(actual):
                product *= Q(2*v+2, 2*v+1)
            phase = product*(2*v+1)/b**bisect_right(ds, 2*v)
            self.assertFalse(lo < phase < hi)
            if phase >= hi:
                marks.append(i)
        self.assertLess(product, b**2/2)
        self.assertEqual(marks, [21, 14, 4])
        # 直接取 ceil(H₀+iρ)，不用重置次数或各点标记还原旋转字。
        ceilings = []
        for i in range(len(xs)):
            z = product*(2*xs[0]+1)/b**bisect_right(ds, 2*xs[0]) * (b**2/2)**i
            j = 0
            while z > hi*b**j:
                j += 1
            self.assertTrue(hi*b**(j-1) < z <= lo*b**j)
            ceilings.append(j)
        predicted = [q-p for p, q in zip(ceilings, ceilings[1:])]
        for i in marks:
            self.assertEqual(predicted[i-1:i+1], [1, 0])
            predicted[i-1:i+1] = [0, 1]
        self.assertEqual(predicted, actual)

    def test_split_profile(self):
        from scripts.reset_cover import split_profile
        # 直接按圈淘汰，逐个起点走完 m 步；不用 D、奇轮累计数或对数。
        for m in range(1, 16):
            j = 0
            while 3**(j+1) < 2**(m+j+1):
                j += 1
            for x in range(1, 81):
                expected = []
                for r in reversed(range(m)):
                    y, count = x << r, 0
                    for _ in range(m):
                        y = self.step(y)
                        count += 3*winner(y) < y
                    expected.append(count - (2*m-j))
                self.assertEqual(split_profile(x, m), expected, (x, m))
        self.assertEqual(split_profile(3, 3), [1, 0, 1])
        self.assertEqual(split_profile(15, 6), [0, -1, 0, 0, 1, 0])
        p = split_profile(27, 24)
        self.assertEqual([i for i, e in enumerate(p, 1) if e > 0], [1, 8, 11, 18])
        for args in [(0, 2), (1, 0), (-2, 3)]:
            with self.assertRaises(ValueError):
                split_profile(*args)

    def test_reset_cover(self):
        from scripts.reset_cover import grid, prefix
        # 反向淘汰计算获胜位，逐次走真实轨道，不用相位误差下界作判据。
        for m, expected in [(3, 1), (17, 4), (24, 8), (55, 12), (117, 23), (179, 77)]:
            a, _, cap = grid(m)
            self.assertEqual(cap, expected)
            self.assertEqual(a, blocks.floors(m)[-1]+1)
            for x in range(1, cap+1, 2):
                r = prefix(x, m)
                self.assertTrue(0 <= r < m)
                y = x << r
                count = 0
                for i in range(m):
                    if i == r:
                        self.assertEqual(y, x)
                    y = self.step(y)
                    count += 3*winner(y) < y
                self.assertGreater(count, a)
        self.assertEqual(prefix(7, 24), 22)
        self.assertEqual(windows.sample(7 << 22, 25)[-1], 10)
        self.assertEqual(grid(3853041921)[2], 2656492978)
        self.assertEqual(prefix(2656492977, 3853041921), 1259525297)
        for x, m in [(0, 24), (2, 24), (9, 24), (1, 1), (1, 4)]:
            with self.assertRaises(ValueError):
                prefix(x, m)

    def test_odd_phase_credit(self):
        ds = windows.thresholds(10**12)
        for x in range(1, 100000, 2):
            _, top, bottom = windows.certificate(x, ds)
            self.assertGreaterEqual(3*x*(top-bottom), bottom)
        _, top, bottom = windows.certificate(5, ds)
        self.assertEqual(15*(top-bottom), bottom)
        _, top, bottom = windows.certificate(6, ds)
        self.assertEqual(top, bottom)

    def test_pure_excess(self):
        from scripts.pure_prefix import first_excess, pure_excess
        f = blocks.floors(160)
        for y in range(1, 49):
            count, first = 0, None
            for k in range(1, 161):
                v = y << (k-1)
                count += int(3*winner(v) < v)
                actual = count > f[k]+1
                self.assertEqual(pure_excess(y, k), actual)
                if actual and first is None:
                    first = k
                    self.assertEqual(winner(y), 0)
            self.assertEqual(first_excess(y, 160), first)
        self.assertIsNone(first_excess(2, 10**20))
        self.assertFalse(pure_excess(1, 2))
        self.assertTrue(pure_excess(1, 3))
        self.assertFalse(pure_excess(1, 4))
        for y, k, delay in [(9103, 27767, 52), (69127, 111457, 66),
                            (20180232, 100571885, 90), (13059835455001, 6769021501865, 100),
                            (753095921662471, 3364081086781987, 124),
                            (5718822155124390, 58068749831437402, 125)]:
            self.assertEqual(winner(y), 0)
            self.assertIsNone(first_excess(y, k-1))
            self.assertEqual(first_excess(y, k), k)
            for _ in range(delay):
                self.assertGreater(y, 1)
                y = self.step(y)
            self.assertEqual(y, 1)

    def test_sharp_reset_delay(self):
        from bisect import bisect_right
        from fractions import Fraction as F
        from scripts.reset_horizon import tail_certificate
        k, margin = tail_certificate()
        self.assertEqual(k, 9126)
        self.assertGreater(margin, F(1, 10**7))
        # 不调用禁块生成器：直接核对整个字的和超过所有截距允许值。
        for n, seed, end, extra in [(2, 2, 1, -1), (3, 20, 4, 2), (10, 1792, 10, 4),
                                    (17, 1769472, 31, 28), (7570, 2397 << 7569, 1798, 35),
                                    (8737, 8091 << 8736, 9103, 52)]:
            path = windows.sample(seed, n+1)
            ds = windows.thresholds(max(path))
            count = sum(8*y < 3*ds[bisect_right(ds, 2*y)] for y in path[1:])
            self.assertEqual(count, blocks.floors(n)[-1]+2)
            self.assertEqual(path[-1], end)
            y = seed
            for _ in range(n+extra):
                self.assertGreater(y, 1)
                y = self.step(y)
            self.assertEqual(y, 1)
        for start, length in [(35655, 85), (670617279, 246), (2463, 56), (47190528, 76)]:
            y = start
            for _ in range(length):
                self.assertGreater(y, 1)
                y = self.step(y)
            self.assertEqual(y, 1)
        # 旧扣减不足的两个末点，验证延伸后能通过目标余量。
        for start, end in [(52371456, 6070), (62784504, 13655)]:
            path = windows.sample(start, 250)
            j = path.index(end)
            self.assertGreater(path.index(1)-j, 35)
            cost = sum(F(1, 2*x+1) for x in path[:j])
            d = windows.thresholds(end)[-1]
            self.assertGreater(cost-F(3*end-d, 3*end), F(98, 10**6))
            for _ in range(16):
                d = (3*d+1)//2
            credit = 1-F(d+1, 3*end)*F(2, 3)**16*F(2*end, 2*end+1)
            self.assertLess(cost-credit, F(98, 10**6))

    def test_reset_horizon(self):
        from fractions import Fraction as F
        from scripts import reset_horizon as gate
        self.assertEqual(gate.simple_bound(gate.LENGTH), (141264087, 8737))
        self.assertEqual(gate.simple_bound(gate.LENGTH+1), (501577711, 9126))
        bound, k = gate.simple_bound(gate.EXTERNAL_STOP)
        self.assertEqual((bound, k), (2197258626354835554, 232565518))
        self.assertLess(bound, gate.EXTERNAL)
        self.assertGreater(gate.simple_bound(gate.EXTERNAL_STOP+1)[0], gate.EXTERNAL)
        hi, lo = gate.certify()
        self.assertLess(hi, F(779, 1000))
        self.assertGreater(lo, F(781, 1000))
        # 直接从实际折半次数复算扫描程序的极值见证。
        x = 169941673
        for _ in range(237):
            self.assertGreater(x, 1)
            x = self.step(x)
        self.assertEqual(x, 1)

    def test_endpoint_cancellation(self):
        from bisect import bisect_right
        from fractions import Fraction as F
        for start in [1, 2, 6, 27, 795, 3935232, 2**111-1, 2**127]:
            states = windows.sample(start, 56)
            ds = windows.thresholds(max(states))
            i = bisect_right(ds, 2*start)
            product = interior = F(1)
            for x, y in zip(states, states[1:]):
                _, top, bottom = windows.certificate(x, ds)
                product *= F(top, bottom)
                j = bisect_right(ds, 2*y)
                endpoint = F(3, 2)**(j-i)*ds[i]/ds[j]
                self.assertEqual(product, F(start+1, start)*interior*F(2*y, 2*y+1)*endpoint)
                self.assertLessEqual(product, F(start+1, start)*interior)
                interior *= F(2*y+2, 2*y+1)

    @staticmethod
    def step(x):
        while x % 2:
            x = (3*x+1)//2
        return x//2

    def test_fixed_endpoint_collision(self):
        from math import gcd
        from collections import Counter
        starts = []
        descents = Counter()
        for x in range(207701, 211358):
            if gcd(x, 6) != 1:
                continue
            y, word, odd = x, 0, 0
            first = 0
            for step in range(1, 19):
                while y % 2:
                    y = (3*y+1)//2
                    odd += 1
                y //= 2
                if y < x and not first:
                    first = step
                word = 2*word + (3*winner(y) < y)
            if (y, word, odd) == (31, 0b100010010001001001, 9):
                starts.append(x)
                descents[first] += 1
        self.assertEqual((len(starts), min(starts), max(starts)), (66, 207701, 211357))
        self.assertEqual(descents, {1: 47, 2: 16, 3: 3})
        w = max(starts)
        self.assertGreaterEqual(w*(3*min(starts))**9, min(starts)*(3*min(starts)+1)**9)

    def test_descent_by_larger_source(self):
        groups = {}
        for x in (*range(1, 2049), 311291, 311295):
            y, odd, low = x, 0, x
            odd_inputs = set()
            for k in range(1, 22):
                while y % 2:
                    odd_inputs.add(y)
                    y = (3*y+1)//2
                    odd += 1
                y //= 2
                low = min(low, y)
                groups.setdefault((k, odd, y), []).append((x, low, len(odd_inputs) == odd))
        self.assertIn((1, 1, False), groups[20, 20, 1])
        self.assertIn(159, [z for z, _, _ in groups[20, 20, 1]])
        self.assertEqual(groups[21, 37, 486319],
                         [(311291, 311291, True), (311295, 311295, True)])
        eliminated = 0
        for (_, o, _), group in groups.items():
            w = group[-1][0]
            count = sum(low == z for z, low, _ in group)
            self.assertLessEqual(count, o-1+(2*o+4)//5 if o else 1)
            for z, low, distinct in group[:-1]:
                if distinct and low == z:
                    self.assertLess(3*(w-z), o)
                if w*(3*z)**o >= z*(3*z+1)**o:
                    self.assertLess(low, z)
                    eliminated += 1
        self.assertGreater(eliminated, 0)

    def test_cut_through_odd_runs(self):
        from bisect import bisect_right
        ds = windows.thresholds(1 << 52)
        def index(x):
            self.assertLess(2*x, ds[-1])
            return bisect_right(ds, 2*x)
        # 不以固定样本数为边界。先收集完整的各组，再按加速轮数横切。
        cases = set()
        for start in (1, 5, 7, 27, 97, 703, 6171, 837799, 2**32-1):
            x, visited, groups = start, set(), []
            while x not in visited:
                visited.add(x)
                y, a = windows.advance(x)
                groups.append((x, y, a))
                x = y
            rounds = []
            for i, (v, _, a) in enumerate(groups[:-1]):
                for j in range(a+1):
                    rounds.append((i, j, v))
                    v = (3*v+1)//2 if v % 2 else v//2
            self.assertEqual(len(rounds), len({v for _, _, v in rounds}))
            width = (max(visited)-1).bit_length()+1
            seen = set()
            for offset in range(0, len(rounds)-width+1, width):
                block = rounds[offset:offset+width]
                code, word = [], []
                for i in dict.fromkeys(i for i, _, _ in block):
                    old, end, a = groups[i]
                    js = [j for p, j, _ in block if p == i]
                    if len(js) == a+1:
                        r = int(3*winner(end) < end)
                        delta = index(end)-index(old)
                        code.append(('full', r, delta))
                        word.extend([1]*(2-r+delta)+[0])
                    elif js[-1] == a:
                        code.append(('left', len(js)))
                        word.extend([1]*(len(js)-1)+[0])
                        cases.add('left')
                    else:
                        code.append(('right', len(js)))
                        word.extend([1]*len(js))
                        cases.add('right')
                self.assertEqual(word, [v % 2 for _, _, v in block])
                self.assertNotIn(tuple(code), seen)
                seen.add(tuple(code))
        self.assertEqual(cases, {'left', 'right'})
        for d in range(1, 4097):
            self.assertEqual(((3*d+1)//2+1)//2-(d+1)//2, d//4+int(d % 4 >= 2))

    def test_survivor_readings(self):
        from itertools import product

        def read_seats(seats, size):
            # True means kept. Build the two rank lists from physical seats.
            kept = [i for i, keep in enumerate(seats, 1) if keep]
            out = {i: j for j, i in enumerate(
                (i for i, keep in enumerate(seats, 1) if not keep), 1)}
            self.assertGreater(len(kept), size)
            right = [0] + [i+1 for i in kept[:size]]
            return right, [out.get(i, i) for i in right]

        def marked(bits):
            seats = []
            for bit in bits:
                seats.append(True)
                if bit:
                    seats.append(False)
            return read_seats(seats + [True], len(bits))

        def route(step, x, count):
            path = [x]
            for _ in range(count):
                path.append(step[path[-1]])
            return path

        for q in range(3, 10):
            d = q-1
            right, step = read_seats([i % q != 0 for i in range(1, 1300)], 800)
            for n in range(1, 801):
                self.assertEqual(right[n], (q*n+d-1)//d)
                self.assertEqual(step[n], right[n] if n % d else n//d)
                if q == 3:
                    self.assertEqual(step[n], (3*n+1)//2 if n % 2 else n//2)
            for n in range(1, 81):
                ring = list(range(n))
                pos = 0
                while len(ring) > 1:
                    pos = (pos+q-1) % len(ring)
                    ring.pop(pos)
                z = 1
                while z <= d*n:
                    z = right[z]
                self.assertEqual(q*n-z, ring[0])
            if q == 4:
                self.assertEqual(route(step, 7, 9), [7, 10, 14, 19, 26, 35, 47, 63, 21, 7])

        cuts = [1, 2, 3, 5, 8, 12]
        for bits in product((0, 1), repeat=11):
            right, step = marked(bits+(0,))
            self.assertEqual([int(step[n] <= n) for n in range(1, 12)], list(bits))
            self.assertEqual([right[n+1]-right[n]-1 for n in range(1, 12)], list(bits))
            same = all(sum(bits[a-1:b-1]) == (b-1)//2-(a-1)//2
                       for a, b in zip(cuts, cuts[1:]))
            # G(12) is determined by the eleven preceding marks.
            self.assertEqual(all(right[a] == b for a, b in zip(cuts, cuts[1:]))
                             and right[12] == 18, same)

        # Prescribe all 256 tables independently at eight consecutive thresholds.
        points = [3, 5, 8, 12, 18, 27, 41, 62, 93]
        for marks in product((0, 1), repeat=8):
            bits = [0, 1]*48
            for n, flag in zip(points, marks):
                bits[n-1:n+1] = [flag, 1-flag]
            right, step = marked(bits)
            self.assertEqual(route(right, 1, 10), [1, 2]+points)
            for n, nxt, flag in zip(points, points[1:], marks):
                self.assertEqual(step[n], (n+1)//2 if flag else nxt)

        bits = [0, 1]*4096
        original, before = marked(bits)
        bits[7:9] = [0, 1]
        right, step = marked(bits)
        self.assertEqual([n for n in range(len(step)) if step[n] != before[n]], [8, 9])
        self.assertEqual(route(step, 8, 5), [8, 12, 6, 3, 5, 8])
        self.assertEqual(route(before, 8, 3), [8, 4, 2, 1])
        bits[7:9] = [1, 0]
        cuts = route(original, 1, 21)
        for n in cuts[8:]:
            if n % 2 == 0:
                bits[n-1:n+1] = [0, 1]
        right, step = marked(bits)
        self.assertEqual(route(right, 1, 21), cuts)
        self.assertEqual(step[:cuts[8]], before[:cuts[8]])
        self.assertEqual(route(step, cuts[8], 13), cuts[8:])

    def test_cut_alphabet(self):
        from fractions import Fraction as Q
        from itertools import combinations, product
        from scripts.rounding_chains import cut_label, minimum_colors
        # Build chains forwards, including composite q. Do not call chain_root.
        for q in range(3, 13):
            d, limit = q-1, 2400
            labels = {}
            for root in range(1, limit+1, q):
                x, cuts = root, 0
                while x <= limit:
                    self.assertNotIn(x, labels)
                    labels[x] = (root, cuts)
                    cuts += int(x % d == 0)
                    x = x + (x+d-1)//d
            self.assertEqual(len(labels), limit)
            for x in range(1, limit+1):
                self.assertEqual(cut_label(x, q), labels[x])
            for m in range(1, 5):
                bound = Q(q, d)**m
                for strict in (False, True):
                    colors = minimum_colors(bound, q, strict=strict)
                    self.assertEqual(colors, m+int(not strict))
                    clique = [q**j*d**(m+1-j) for j in range(colors)]
                    self.assertEqual(len({cut_label(a, q)[0] for a in clique}), 1)
                    self.assertEqual(len({cut_label(a, q)[1] for a in clique}), colors)
                    for a, b in combinations(clique, 2):
                        self.assertTrue(b < bound*a if strict else b <= bound*a)
                        self.assertEqual((a % d, b % d), (0, 0))
                    if colors > 1:
                        self.assertFalse(any(len(set(c)) == colors for c in
                                             product(range(colors-1), repeat=colors)))
                    for x in range(1, 180):
                        y = x
                        while (y < bound*x if strict else y <= bound*x):
                            if (labels[y][1]-labels[x][1]) % colors == 0:
                                self.assertEqual(labels[x], labels[y])
                            y += (y+d-1)//d
        self.assertEqual(minimum_colors(Q(1)), 1)
        with self.assertRaises(ValueError):
            minimum_colors(Q(1), strict=True)
        with self.assertRaises(ValueError):
            minimum_colors(Q(1), q=2)

    def test_target_swaps(self):
        from itertools import accumulate, islice
        from scripts.rounding_chains import cut_label, escape_swaps
        def walk(start, a, b, steps):
            x, path = start, [start]
            for _ in range(steps):
                x = (3*x+1)//2 if x % 2 else {a:b, b:a}.get(x//2, x//2)
                path.append(x)
            return path
        for a, b, cycle in [(4, 6, [8, 6, 3, 5]),
                            (4, 9, [8, 9, 14, 7, 11, 17, 26, 13, 20, 10, 5]),
                            (22, 50, [44, 50, 25, 38, 19, 29])]:
            self.assertEqual(cut_label(a)[0], cut_label(b)[0])
            self.assertEqual(walk(2*a, a, b, len(cycle)), cycle+[2*a])
        for x in range(1, 513):
            original = walk(x, 1, 1, 80)
            swapped = walk(x, 4, 6, 80)
            self.assertEqual(list(accumulate(original, max)), list(accumulate(swapped, max)))
            y = x
            while y % 2 == 0:
                y //= 2
            self.assertEqual(1 in swapped, x in (1, 2, 4) or (y == 3 and x % 12 == 0))
            self.assertEqual([v for v in original if v > 100],
                             [v for v in walk(x, 22, 50, 80) if v > 100])
        for seed in (8, 64, 256):
            seen = set()
            x = 2*seed
            for t, w in islice(escape_swaps(seed), 64):
                self.assertEqual(x, 2*t)
                self.assertTrue(w > 4*t and w % 2 == 0 and w % 3 != 0)
                self.assertFalse(seen.intersection((t, w)))
                seen.update((t, w))
                self.assertEqual(cut_label(t)[0], cut_label(w)[0])
                x = w
        with self.assertRaises(ValueError):
            next(escape_swaps(3))

    def test_swapped_component_law(self):
        from collections import Counter
        from fractions import Fraction as Q
        from scripts.inverse_cover import component_law
        for n in (16, 32, 256, 4096, 4616, 65536):
            # Track first exit or cycle by memoized forward walks in the edited graph.
            labels, counts, roots = {}, Counter(), Counter()
            for start in range(1, n+1):
                x, path = start, []
                while x <= n and x not in labels and x not in path:
                    path.append(x)
                    x = {8:6, 12:4}.get(x, (3*x+1)//2 if x % 2 else x//2)
                if x > n:
                    key, steps = x, 0
                elif x in labels:
                    key, steps = labels[x]
                else:
                    key, steps = min(path[path.index(x):]), n+1
                for v in reversed(path):
                    steps += 1
                    labels[v] = key, steps
                if steps >= n.bit_length():
                    counts[key] += 1
                    roots[key] += int(start % 6 == 4 and 4*start > n)
            size, band = sum(counts.values()), sum(roots.values())
            s = 3+(n//12).bit_length()
            self.assertEqual((counts[1], roots[1]), (s, 0))
            _, aa, ar, rr = component_law(n, n.bit_length()-1)
            self.assertEqual(aa*size**2-sum(v*v for v in counts.values()), 2*s*counts[3])
            self.assertEqual(ar*size*band-sum(v*roots[i] for i, v in counts.items()), s*roots[3])
            self.assertEqual(rr*band**2, sum(v*v for v in roots.values()))
            if n == 4096:
                self.assertEqual(Q(s*roots[3], size*band), Q(420, 154403))

    def test_rising_threshold(self):
        from fractions import Fraction as Q
        from itertools import islice
        from scripts.rounding_chains import rising_swaps, critical_count, chain_root
        # Check the six gaps using only integer arithmetic.
        self.assertGreater(9**6, 2*8**6)
        for k, h in enumerate((1, 3, 5, 6, 8, 10), 1):
            self.assertGreater(3**(h+1), 2**(h+1+k))
            self.assertLess(3003**h, 2**k*2000**h)
        for seed in (512, 513, 1024, 65536):
            seen, x = set(), 2*seed
            for t, w in islice(rising_swaps(seed), 512):
                self.assertEqual(x, 2*t)
                self.assertFalse(seen.intersection((t, w)))
                seen.update((t, w))
                self.assertEqual(chain_root(t), chain_root(w))
                self.assertTrue(2 < Q(w, t) <= Q(9, 4)+Q(5, 4*seed))
                x = w
                while x % 2:
                    x = (3*x+1)//2
        with self.assertRaises(ValueError):
            next(rising_swaps(8))
        # Real iterations versus bits: at most 3L bits decide L steps.
        def possible(x, steps):
            for _ in range(steps):
                if x % 2:
                    x = (3*x+1)//2
                elif x % 8 == 0:
                    x = 9*x//8
                else:
                    return False
            return True
        for steps in range(6):
            good = [x for x in range(1, 8**steps+1) if possible(x, steps)]
            self.assertEqual(len(good), 5**steps)
            self.assertEqual(len({x % 2**steps for x in good}), critical_count(steps))
        self.assertTrue(possible(2*13984, 9))
        self.assertEqual(critical_count(32), 269542)
        with self.assertRaises(ValueError):
            critical_count(-1)

    def test_critical_windows(self):
        from itertools import product
        from scripts.rounding_chains import (critical_affine, critical_repetitions,
                                             critical_window)

        def forward(x):
            if x % 2:
                return (3*x+1)//2, 'O'
            if x % 8 == 0:
                return 9*x//8, 'E'
            return None

        def backward(y):
            if y % 3 == 2:
                return (2*y-1)//3, 'O'
            if y % 9 == 0:
                return 8*y//9, 'E'
            return None

        def read(x, n, step):
            letters = []
            for _ in range(n):
                out = step(x)
                if out is None:
                    return None
                x, branch = out
                letters.append(branch)
            return x, ''.join(letters)

        words = [[''.join(w) for w in product('OE', repeat=k)] for k in range(7)]
        self.assertEqual(critical_window('EO', 'OE'), (149, 432))
        for p, q in product(range(4), repeat=2):
            table = [(u, v, *critical_window(u, v), critical_affine(u)[1:])
                     for u, v in product(words[p], words[q])]
            for x in range(1, 601):
                before, after = read(x, p, backward), read(x, q, forward)
                expected = {(before[1][::-1], after[1])} if before and after else set()
                actual = {(u, v) for u, v, r, m, (c, d) in table if x % m == r and d*x > c}
                self.assertEqual(expected, actual, (x, p, q))
        for p, q in ((0, 0), (1, 0), (0, 1), (2, 2), (3, 2)):
            period = 9**p*8**q
            total = sum(read(x, p, backward) is not None and read(x, q, forward) is not None
                        for x in range(period+1, 2*period+1))
            self.assertEqual(total, 4**p*5**q)
        for k in range(1, 7):
            for w in words[k]:
                for x in range(1, 512):
                    j, y = 0, x
                    while (out := read(y, k, forward)) and out[1] == w:
                        j, y = j+1, out[0]
                    self.assertEqual(critical_repetitions(x, w), j, (x, w))
        self.assertEqual(critical_window('', ''), (0, 1))
        for x, w in ((0, 'O'), (1, ''), (1, 'X')):
            with self.assertRaises(ValueError):
                critical_repetitions(x, w)

    def test_chain_edges(self):
        from scripts.rounding_chains import chain_root, division_edge, edge_inputs

        # Build chains forward from the actual retained seats, with no inverse formula.
        for q in range(3, 51):
            d = q-1
            limit = max(256, d*d)
            root = list(range(limit+1))
            rank = 0
            for seat in range(1, limit):
                if seat % q:
                    rank += 1
                    root[seat+1] = root[rank]
            self.assertEqual(root[1:], [chain_root(n, q) for n in range(1, limit+1)])
            pairs = [(root[d*i], root[i]) for i in range(1, d)]
            self.assertEqual(len(set(pairs)) == len(pairs), q == 3)
            self.assertEqual(pairs, [division_edge(d*i, q) for i in range(1, d)])

        self.assertEqual(edge_inputs(10, 40), (80, 120, 180, 270))
        self.assertEqual(edge_inputs(1, 1), (2,))
        self.assertEqual(edge_inputs(4, 4), ())
        self.assertEqual(edge_inputs(0, 1), ())
        with self.assertRaises(ValueError):
            division_edge(5)
        with self.assertRaises(ValueError):
            chain_root(1, 2)
        groups = {}
        for x in range(2, 8193, 2):
            groups.setdefault(division_edge(x), []).append(x)
        for pair, expected in groups.items():
            self.assertEqual([x for x in edge_inputs(*pair) if x <= 8192], expected)

        # Check each distinct prefix, including the transition out of multiples of 3.
        for start in range(2, 1025, 2):
            roots, seen = set(), set()
            x = start
            for _ in range(100):
                if x in seen:
                    break
                seen.add(x)
                r, s = division_edge(x)
                roots.add(r)
                if x % 3:
                    self.assertEqual(x, max(r, 2*s))
                self.assertLessEqual(len(seen), (2 if start % 3 else 4)*len(roots)+1)
                x //= 2
                while x % 2:
                    x = (3*x+1)//2
                self.assertEqual(chain_root(x), s)
            if start == 12:
                self.assertEqual((seen, roots), ({12, 6, 8, 4, 2}, {1, 4}))

    def test_small_root_cycles(self):
        # Enumerate actual retained seats, not the inverse root formula.
        # If both roots are <= 512, recovery bounds the edge input by 1024.
        bound = 512
        roots = list(range(2 * bound + 1))
        rank = 0
        for seat in range(1, 2 * bound):
            if seat % 3:
                rank += 1
                roots[seat + 1] = roots[rank]
        edges = {}
        for x in range(2, 2 * bound + 1, 2):
            if x % 3:
                r, s = roots[x], roots[x // 2]
                if max(r, s) <= bound:
                    self.assertNotIn((r, s), edges)
                    edges[r, s] = x
        self.assertEqual({r: x for (r, s), x in edges.items() if r == s}, {1: 2})
        self.assertEqual({(r, s) for r, s in edges if r < s and (s, r) in edges}, {(1, 4)})
        self.assertEqual((edges[1, 4], edges[4, 1]), (8, 4))
        # Expand each odd accelerated round into two standard Collatz steps.
        def standard(n):
            return 3 * n + 1 if n % 2 else n // 2

        for start, expected in ((8, 4), (4, 2), (2, 2), (14, 26)):
            y = standard(start)
            while y % 2:
                y = standard(standard(y))
            self.assertEqual(y, expected)

    def test_root_splice(self):
        from scripts.rounding_chains import division_edge

        def affine(x, y):
            # Remove all powers of two from x/2+1; y+1 is odd.
            source, power = x // 2 + 1, 1
            while source % 2 == 0:
                source //= 2
                power *= 3
            return y + 1 == source * power

        def standard(n):
            return 3 * n + 1 if n % 2 else n // 2

        def next_even(x):
            y = standard(x)
            while y % 2:
                y = standard(standard(y))
            return y

        outgoing = {}
        for x in range(2, 4097, 2):
            if x % 3:
                r, s = division_edge(x)
                self.assertEqual(x, max(r, 2 * s))
                outgoing.setdefault(r, {})[s] = x
        self.assertTrue(affine(8, 4))
        self.assertFalse(affine(4, 8))
        self.assertTrue(affine(14, 26))
        for r, ends in outgoing.items():
            for s, x in ends.items():
                expected = next_even(x)
                for t, y in outgoing.get(s, {}).items():
                    self.assertEqual(y, max(s, 2 * t))
                    self.assertEqual(affine(x, y), expected == y)

    def test_folded_predecessors(self):
        from collections import defaultdict

        limit = 20_000
        actual = defaultdict(set)
        # Every predecessor of y is at most 2*y: after the first halving,
        # the remaining accelerated odd steps strictly increase the value.
        for x in range(2, 2 * limit + 1, 2):
            y = x // 2
            while y % 2:
                y = (3 * y + 1) // 2
            if y <= limit:
                actual[y].add(x)

        self.assertEqual(actual[8], {6, 10, 16})
        self.assertEqual(actual[26], {14, 22, 34, 52})
        for x, y in ((24, 12), (12, 6), (6, 8)):
            self.assertIn(x, actual[y])
        for y in range(2, limit + 1, 2):
            q, scale, expected = y + 1, 1, []
            while True:
                expected.append(2 * (scale * q - 1))
                if q % 3:
                    break
                q //= 3
                scale *= 2
            self.assertEqual(actual[y], set(expected), y)
            self.assertEqual(len(actual[y]), len(expected), y)
            self.assertEqual(any(x < y and x % 3 != 0 for x in actual[y]),
                             y % 27 in (17, 26), y)
            self.assertIn(2 * y, actual[y])
            # The loop ended at the maximal power of 3 dividing y + 1.
            a = scale * q
            outside = {x for x in actual[y] if x % 3 == 0}
            self.assertEqual(outside, {2 * (a - 1)} if a % 3 == 1 else set(), y)
            if y % 3 != 0:
                k = scale.bit_length() - 1
                self.assertEqual(len(actual[y] - outside), k + (a % 3 != 1), y)
            if y % 3 == 0:
                self.assertEqual(actual[y], {2 * y}, y)
            for x in actual[y]:
                if x % 3 == 0:
                    self.assertEqual(y % 3 != 0, x % 4 == 2, (x, y))
            self.assertEqual(any(x != 2 * y and x % 3 != 0 for x in actual[y]),
                             y % 9 in (2, 8), y)
            if y % 3 and 8 * y <= limit:
                self.assertTrue(any(
                    any(x != 2 * z and x % 3 != 0 for x in actual[z])
                    for z in (y, 2 * y, 4 * y, 8 * y)
                ), y)
        self.assertEqual([sorted(x for x in actual[z] if x % 3)
                          for z in (16, 32, 64)], [[32], [64], [128]])
        self.assertEqual(sorted(x for x in actual[128] if x % 3), [170, 256])

    def test_first_unit_record_depth(self):
        for start in range(6, 12_001, 6):
            value = start
            depth = 0
            # Bound the independent simulation: the tested inputs are below 2**14.
            while value % 3 == 0 and depth < 14:
                value //= 2
                while value % 2:
                    value = (3 * value + 1) // 2
                depth += 1
            self.assertNotEqual(value % 3, 0, start)
            self.assertEqual(depth, (start & -start).bit_length() - 1, start)

    def test_exit_routing(self):
        from collections import defaultdict
        from scripts.rounding_chains import exit_inputs, exit_balance

        # Read the first even site by walking along the actual chain.
        incoming = defaultdict(list)
        for x in range(2, 4001, 2):
            if x % 3:
                y = x//2
                while y % 2:
                    y += (y+1)//2
                incoming[y].append(x)
        for y in range(2, 2001, 2):  # x <= 2*y, so no missing inputs
            if y % 3:
                self.assertEqual(exit_inputs(y), tuple(reversed(incoming[y])))
        self.assertEqual(exit_inputs(26), (52, 34, 22, 14))
        self.assertEqual(exit_balance({8: 1, 4: 1}), {8: -1, 2: 1})
        self.assertEqual(exit_balance({14: 2, 22: 1, 26: 3}), {14: -2, 22: -1, 20: 3})
        for bad in ({2: 1}, {6: 1}, {5: 1}, {8: -1}):
            with self.assertRaises(ValueError):
                exit_balance(bad)

    def test_escape_spectrum(self):
        from fractions import Fraction as Q
        from graphlib import CycleError
        from unittest.mock import patch
        from scripts.rounding_chains import exit_prices, escape_spectrum

        # Independent oracle: start everywhere, follow individual standard steps,
        # no topological ordering, no compressed accelerator, no inverse formula.
        for bound in [*range(65), 256, 4096, 4616]:
            best = {}
            paths = {}
            for x in range(4, bound+1, 2):
                if not x % 3:
                    continue
                y, total, seen = x, Q(), set()
                while 2 < y <= bound:
                    self.assertNotIn(y, seen)
                    seen.add(y)
                    best.setdefault(y, Q())
                    total += Q(1, y)
                    y //= 2
                    while y % 2:
                        y = (3*y+1)//2
                    if total > best.get(y, 0):
                        best[y] = total
                        paths[y] = seen.copy()
            self.assertEqual(exit_prices(bound), best)
            exits = sorted(((v, y) for y, v in best.items() if y > bound), reverse=True)
            self.assertEqual(escape_spectrum(bound), exits)
            used = set()
            for _, y in exits:
                self.assertTrue(used.isdisjoint(paths[y]))
                used.update(paths[y])
            for x in range(6, bound+1, 16):
                if x % 3 and 9*x > 8*bound:
                    y = 18*(x//16)+8
                    self.assertGreater(y, bound)
                    self.assertGreaterEqual(best[y], Q(1, x))
        self.assertEqual(escape_spectrum(14), [(Q(1, 14), 26)])
        self.assertGreater(escape_spectrum(4096)[0][0], escape_spectrum(256)[0][0])
        self.assertLess(escape_spectrum(4616)[0][0], escape_spectrum(4096)[0][0])
        with patch('scripts.winner_windows.advance', return_value=(2, 0)):
            with self.assertRaises(CycleError):  # artificial self-loop at 4
                escape_spectrum(4)

    def test_escape_root_frame(self):
        from fractions import Fraction as Q
        from scripts.rounding_chains import escape_spectrum

        # Grow whole chains from their roots instead of decoding a pair.
        for bound in [1, 4, 7, 10, 16, 31, 100, 512, 2048]:
            seats = set()
            for r in range(1, bound+1, 3):
                while r <= 4*bound:
                    seats.add(r)
                    r += (r+1)//2
            inside = {x for x in seats if x > 2 and x % 3 and not x % 2 and x//2 in seats}
            self.assertTrue(all(x <= 2*bound for x in inside))
            best = {}
            for x in inside:
                y, cost, seen = x, Q(), set()
                while y in inside:
                    self.assertNotIn(y, seen)
                    seen.add(y)
                    cost += Q(1, y)
                    y //= 2
                    while y % 2:
                        y = (3*y+1)//2
                if y != 2:
                    best[y] = max(best.get(y, 0), cost)
            self.assertEqual(escape_spectrum(bound, root_frame=True),
                             sorted(((v, y) for y, v in best.items()), reverse=True))

    def test_root_band_lifting(self):
        from scripts.rounding_chains import root_band, lift_root

        for b in range(1, 513):
            expected = {}
            for r in range(4, b+1, 6):
                z = r
                while not z % 2:
                    z //= 2
                expected[z] = r
            self.assertEqual(sorted(expected.values()), list(root_band(b)))
            for z, r in expected.items():
                self.assertEqual(lift_root(z, b), r)
            for x in range(4, b//4+1, 2):
                if x % 3:
                    z = x//(x & -x)
                    self.assertEqual(lift_root(z, b) % x, 0)
        for z, b in [(2, 100), (3, 100), (5, 9), (0, 10), (1, 3)]:
            with self.assertRaises(ValueError):
                lift_root(z, b)

    def test_persistent_roots(self):
        from scripts.rounding_chains import (birth_count, carry_roots, root_band,
                                             root_history, sample_routes)

        # Check every pair of small bounds by repeated multiplication instead
        # of extracting an odd part or computing the next exponent.
        for b in range(4, 129):
            old = list(root_band(b))
            for h in (b, b+1, 2*b, 4*b-1, 4*b, 16*b+3):
                expected = set()
                for r in old:
                    while 4*r <= h:
                        r *= 4
                    expected.add(r)
                self.assertEqual(carry_roots(h, old), expected)
                self.assertEqual(carry_roots(h, carry_roots(b, old)), expected)
                self.assertEqual(len(expected), len(old))
        self.assertEqual(carry_roots(64, [4, 16, 64]), {64})
        for r in [0, 2, 5, 6, 70]:
            with self.assertRaises(ValueError):
                carry_roots(64, [r])
        # Retained reachability, not retained first-exit status.
        for h, exit_point in [(256, 350), (1024, 3644), (4096, 4616), (16384, None)]:
            scores, cycles = sample_routes(h, carry_roots(h, [124]))
            self.assertEqual(set(scores), set() if exit_point is None else {exit_point})
            self.assertFalse(cycles)
        old = set()
        for b, roots in root_history(range(2, 18), seed=25):
            carried = carry_roots(b, old)
            self.assertTrue(carried <= roots)
            self.assertTrue(all(r in root_band(b) for r in roots))
            self.assertLessEqual(len(roots-carried), birth_count(b.bit_length()-1))
            old = roots.copy()
            roots.clear()  # snapshots must not mutate the generator
        self.assertEqual(birth_count(64), 17)
        for levels in [[1], [5, 5], [6, 4]]:
            with self.assertRaises(ValueError):
                list(root_history(levels, seed=1))

    def test_sample_routes(self):
        from fractions import Fraction as Q
        from unittest.mock import patch
        from scripts.rounding_chains import root_band, sample_routes, escape_spectrum

        self.assertEqual(sample_routes(70, [70, 46, 46, 62, 4]),
                         ({80: Q(1, 46), 242: Q(1, 62)}, set()))
        for b in [4, 8, 14, 31, 70, 256, 4096]:
            for frame in (False, True):
                h = 2*b if frame else b
                reference = {}
                for start in root_band(b):
                    y, cost = start, Q()
                    while 2 < y <= h:
                        cost += Q(1, y)
                        y //= 2
                        while y % 2:
                            y = (3*y+1)//2
                    if y > h:
                        reference[y] = max(reference.get(y, 0), cost)
                self.assertEqual(sample_routes(b, root_band(b), root_frame=frame),
                                 (reference, set()))
            starts = (x for x in range(4, b+1, 2) if x % 3)
            best, cycles = sample_routes(b, starts)
            self.assertFalse(cycles)
            self.assertEqual(sorted(((v, y) for y, v in best.items()), reverse=True),
                             escape_spectrum(b))
        # Artificial 4 -> 8 -> 4, with a tail entering at 8; 14 exits to 26.
        def fake(x):
            return {2: (4, 0), 4: (2, 0), 8: (4, 0), 7: (13, 3)}[x]
        with patch('scripts.winner_windows.advance', side_effect=fake):
            self.assertEqual(sample_routes(16, [16, 8, 4, 14]),
                             ({26: Q(1, 14)}, {(4, 8)}))
            self.assertEqual(sample_routes(16, [8]), ({}, {(4, 8)}))
        for x in (0, 2, 5, 6, 18, 22):
            with self.assertRaises(ValueError):
                sample_routes(16, [x])
        with self.assertRaises(ValueError):
            sample_routes(8, [10], root_frame=True)

    def test_exit_counts(self):
        from fractions import Fraction as Q
        from scripts.rounding_chains import exit_counts, escape_spectrum

        # Forward oracle for ALL cutoffs in a full period. Grow seats by G;
        # an observed external target contributes on one interval of B's.
        end = 2*7776+12
        root = {}
        for r in range(1, 2*end+1, 3):
            x = r
            while x <= 2*end:
                root[x] = r
                x += (x+1)//2
        first = [{}, {}]
        for x in range(4, 2*end+1, 2):
            if not x % 3:
                continue
            y = x//2
            while y % 2:
                y = (3*y+1)//2
            for box, start in zip(first, (x//2, max(root[x], root[x//2]))):
                box[y] = min(box.get(y, end+1), start)
        columns = []
        for box in first:
            changes = [0]*(end+2)
            for y, start in box.items():
                stop = min(y//2, end+1)
                if start < stop:
                    changes[start] += 1
                    changes[stop] -= 1
            from itertools import accumulate
            columns.append(list(accumulate(changes)))
        for b in range(end+1):
            self.assertEqual(exit_counts(b), tuple(col[b] for col in columns))
        for column, step, gain in zip(columns, (108, 7776), (4, 188)):
            self.assertTrue(all(column[i+step]-column[i] == gain for i in range(end-step+1)))
        self.assertEqual(exit_counts(10**12), (37037037037, 24176954732))
        for b in [*range(1, 80), 256, 4096]:
            a = {y: v for v, y in escape_spectrum(2*b)}
            r = {y: v for v, y in escape_spectrum(b, root_frame=True)}
            self.assertTrue(r.keys() <= a.keys())
            self.assertTrue(all(0 <= v-r.get(y, 0) < Q(1, b) for y, v in a.items()))
            self.assertEqual(exit_counts(b), (len(a), len(r)))
        with self.assertRaises(ValueError):
            exit_counts(-1)

    def test_short_exit_background(self):
        from fractions import Fraction as Q
        from math import fsum, log
        from scripts.rounding_chains import background_terms, escape_spectrum, short_exits

        # Forward parity cylinders, independent of inverse residues. Use one
        # complete period at the INPUT for all words of length <= k, then
        # count distinct pairs (target residue, word) with the largest offer.
        def oracle(k, roots=False):
            mod = 2*3**(k+int(roots))
            offers = {}
            for x in range(2, mod*2**k+1, 2):
                if not x % 3:
                    continue
                y, slope, mass, largest = x, Q(1), Q(), Q(1)
                for _ in range(k):
                    if y % 2:
                        slope *= Q(3, 2)
                        y = (3*y+1)//2
                    else:
                        factor = 1
                        if roots:
                            # First root if y=1 mod 3, otherwise pull back
                            # one seat; a second pullback is already < y/2.
                            factor = 2 if y % 3 == 1 else (Q(4, 3) if (2*y//3) % 3 == 1 else 1)
                        largest = max(largest, factor*slope)
                        mass += 1/slope
                        slope /= 2
                        y //= 2
                    if y % 2 == 0 and slope > largest:
                        offers.setdefault(y % mod, set()).add((slope/largest, mass*slope))
            answer = {}
            for options in offers.values():
                for cap in {c for c, _ in options}:
                    at = max(v for c, v in options if c >= cap)
                    after = max((v for c, v in options if c > cap), default=0)
                    if at > after:
                        answer[cap] = answer.get(cap, 0)+(at-after)/mod
            return answer

        for k in range(6):
            self.assertEqual(background_terms(k), oracle(k))
            self.assertEqual(background_terms(k, root_frame=True), oracle(k, True))
        self.assertEqual(background_terms(3, root_frame=True), {Q(9, 8): Q(1, 72)})
        for b in [16, 31, 100, 256]:
            best = {y: v for v, y in escape_spectrum(b, root_frame=True)}
            self.assertEqual(short_exits(b, 256, root_frame=True), best)
        self.assertEqual(background_terms(3), {Q(9, 8): Q(1, 24)})
        self.assertEqual(short_exits(14, 3), {})
        self.assertEqual(short_exits(14, 4), {26: Q(1, 14)})
        for k in [3, 6, 9]:
            predicted = fsum(v*log(r) for r, v in background_terms(k).items())
            self.assertAlmostEqual(fsum(short_exits(16384, k).values()), predicted, delta=0.0003)
        for call in [lambda: background_terms(-1), lambda: short_exits(1, -1)]:
            with self.assertRaises(ValueError):
                call()

    def test_rounding_chains(self):
        from scripts.rounding_chains import scan, start_cap

        # Invert the two residues instead of testing membership by forward search.
        def root(u):
            while u % 3 != 1:
                u = 2*u//3
            return u

        for u in range(1, 10001):
            self.assertEqual(root(u), root((3*u+1)//2))
        for q in range(1, 21):
            cap = start_cap(q)
            self.assertLess(cap, 2**(4*q+1))
            rises = 0
            first = (0, 0)
            for x in range(2, min(cap, 4096)+1, 2):
                y = x
                for _ in range(q):
                    y = 2*windows.advance(y//2)[0]
                if y > x:
                    rises += 1
                    if root(y) == root(x):
                        first = (x, y)
                        break
            self.assertEqual(scan(q, limit=4096), (*first, rises))
            self.assertEqual(first, (54, 122) if q == 20 else (0, 0))
        self.assertEqual(root(54), 16)
        self.assertEqual(root(122), 16)
        self.assertEqual(scan(20, limit=53), (0, 0, 0))
        with self.assertRaises(ValueError):
            scan(0)
        with self.assertRaises(ValueError):
            scan(1, limit=-1)

        # Leave every point of the 1, 4, 7, 10 chains untouched, not just their roots.
        seeds = {1, 4, 7, 10}
        size = 12000
        bits = [0, 1]*(size//2)
        z = 100
        while z < size:
            if z % 2 == 0:
                bits[z-1:z+1] = [0, 1]
            z = (3*z+1)//2
        route = {}
        count = 0
        for n, mark in enumerate(bits, 1):
            seat = n+1+count
            count += mark
            route[n] = count if mark else seat
            if root(n) in seeds or n < 100:
                self.assertEqual(seat, (3*n+1)//2)
                self.assertEqual(route[n], seat if n % 2 else n//2)
        z = 100
        while z < size:
            self.assertEqual(route[z], (3*z+1)//2)
            z = route[z]

    def test_phase_witness(self):
        from fractions import Fraction as F
        from math import gcd
        from scripts.reset_language import phase_witness

        self.assertEqual(phase_witness(6, 18), (113, 389, 23))
        self.assertEqual(phase_witness(11, 27), (32377, 111457, 56))
        for args in ((-1, 10), (525, 1), (6, 1)):
            with self.assertRaises(ValueError):
                phase_witness(*args)
        p, q, score = phase_witness()
        self.assertEqual((q.bit_length(), gcd(p, q), score), (904, 1, 3309))
        # Independent series: ln x = sum (1-1/x)^i/i. Bound the omitted
        # terms by a geometric tail with a common denominator n+1.
        def check_log(t, n):
            lo = sum(F(1, i*t**i) for i in range(1, n+1))
            return lo, lo+F(1, (n+1)*(t-1)*t**n)

        a, b = check_log(2, 1850)
        c, d = check_log(3, 1200)
        self.assertLess(F(1, 3310), q*(p-q*(2-a/d)))
        self.assertLess(q*(p-q*(2-b/c)), F(1, 3309))
        self.assertLess(3*3310, 10000)
        self.assertLess((3**8+256)**4, 2**51)
        self.assertLess(15+2*q.bit_length(), q)
        for start, length in ((0, 530), (531, 2560)):
            self.assertGreater(length-110, 1+F(15, 4)*(start+110))
        self.assertLess(531+2560, 3309)

    def test_clipped_word_capacity(self):
        from functools import lru_cache
        from itertools import product
        from scripts.reset_language import visit_loads, word_capacity

        @lru_cache(None)
        def optimum(m, e):
            if e < 0:
                return 0
            if m == 0:
                return 1
            # Try every first guess, allowing a new strategy on each branch.
            return max(int(g == m or e > 0) + sum(
                optimum(m-j-1, e-int(g != j)) for j in range(m)) for g in range(m+1))

        for m in range(13):
            histogram = [0]*(m+1)
            for bits in product((0, 1), repeat=m):
                runs = sum(bit and (i == 0 or not bits[i-1]) for i, bit in enumerate(bits))
                histogram[runs] += 1
            for e in range(m+1):
                self.assertEqual(word_capacity(m, e), optimum(m, e))
                self.assertEqual(word_capacity(m, e), sum(histogram[:e+1]))
        for args in ((-1, 0), (1, -1)):
            with self.assertRaises(ValueError):
                word_capacity(*args)
        for args in ((0, 2, 4), (2, 0, 2), (2, 4, 0), (1, 3, 5)):
            with self.assertRaises(ValueError):
                visit_loads(*args)
        self.assertEqual(visit_loads(27, 1, 27), {})
        rows = visit_loads(6171, 69, 69**2)
        self.assertEqual((len(rows), sum(rows.values()), max(rows.values())), (17, 34, 4))
        self.assertEqual(rows[tuple(map(int, '0010010001001'))], 4)
        # Use the literal game rather than the threshold formula on short examples.
        for seed in (7, 27):
            samples, resets, x = [], [], seed
            while x != 1:
                samples.append(x)
                while x % 2:
                    x = (3*x+1)//2
                x //= 2
                resets.append(int(3*play(x) < x))
            for bound in (1, 7, 32, 841):
                width = bound.bit_length()
                keys = [tuple(resets[i:i+width]) for i, v in enumerate(samples)
                        if v <= bound and i+width <= len(samples)]
                self.assertEqual(visit_loads(seed, len(samples), bound),
                                 {w: keys.count(w) for w in set(keys)})

    def test_low_visit_blocks(self):
        from scripts.reset_language import low_visit_blocks
        # Expand one real round at a time. All cut points are literal positions,
        # independent of the implementation's grouped binary search.
        def direct(start, length, ceiling):
            path, samples = [], [start]
            x = start
            for _ in range(length-1):
                while x % 2:
                    path.append(x)
                    x = (3*x+1)//2
                path.append(x)
                x //= 2
                samples.append(x)
            width = (2*ceiling).bit_length()
            begins, words = [], set()
            i = 0
            while i+width <= len(path):
                if path[i] > 2*ceiling:
                    i += 1
                    continue
                begins.append(i)
                words.add(tuple(v % 2 for v in path[i:i+width]))
                i += width
            if len(set(samples)) == length:
                self.assertEqual(len(words), len(begins))
            visits = sum(v <= 2*ceiling for v in path)
            self.assertLessEqual(visits, width*len(begins)+width-1)
            return sum(v <= ceiling for v in samples), visits, width, len(begins)

        for x in range(1, 101):
            for n in (1, 2, 6, 17):
                for h in (1, 2, 3, 4, 7, 8, 20, 43, 200):
                    self.assertEqual(low_visit_blocks(x, n, h), direct(x, n, h))
        for x, n, expected in ((27, 29, (25, 62, 11, 6)), (703, 46, (18, 38, 13, 4)),
                               (6171, 69, (46, 109, 14, 8)), (837799, 134, (43, 95, 16, 6)),
                               (670617279, 246, (45, 104, 17, 7))):
            self.assertEqual(low_visit_blocks(x, n, n*n), expected)
            self.assertEqual(direct(x, n, n*n), expected)
        self.assertEqual(low_visit_blocks(2**50000-1, 2, 2**50000), (1, 2, 50002, 0))
        for args in ((0, 2, 1), (1, 0, 1), (1, 3, 0)):
            with self.assertRaises(ValueError):
                low_visit_blocks(*args)
        # log2(9/8)<0.170, so the uniform-weight bound exceeds 7.4% at p=1/2.
        self.assertLess(9**1000, 2**3170)
        self.assertGreater(2709*330, 2*6*74000)

    def test_feedback_errors(self):
        from scripts.reset_language import feedback_errors
        from fractions import Fraction as Q
        # Replay the original elimination game, then optimize by sorting groups
        # of full reset strings and splitting recursively on the actual count.
        def direct(x, n, width):
            records = []
            for _ in range(n // width):
                bits, counts = [], []
                for _ in range(width):
                    a = 0
                    while x % 2:
                        x = (3*x+1)//2
                        a += 1
                    x //= 2
                    bits.append(3*play(x) < x)
                    counts.append(a)
                records.append((bits, counts))

            def cost(words):
                if not words[0]:
                    return 0
                groups = [[w[1:] for w in words if w[0] == a]
                          for a in {w[0] for w in words}]
                best = min(sum(len(g) for g in groups if g is not chosen)
                           for chosen in groups)
                return best + sum(cost(g) for g in groups)

            return sum(cost([w for b, w in records if tuple(b) == key])
                       for key in {tuple(b) for b, _ in records})

        for x in (1, 2, 7, 11, 19, 27):
            for width in (1, 2, 3, 4, 6, 8):
                self.assertEqual(feedback_errors(x, 24, width), direct(x, 24, width))
        for x, n, expected in ((27, 24, [16, 8, 2, 0]), (6171, 64, [41, 34, 12, 2]),
                               (837799, 128, [80, 65, 31, 10]),
                               (670617279, 240, [154, 137, 73, 23])):
            self.assertEqual([feedback_errors(x, n, k) for k in (1, 2, 4, 8)], expected)
        for args in ((0, 2, 1), (1, 0, 1), (1, 3, 0), (1, 3, 2)):
            with self.assertRaises(ValueError):
                feedback_errors(*args)

        self.assertLess(3**1709, 2**2709)
        self.assertGreater(3**1710, 2**2710)
        for A, pct, e, z, t in (
            (2, 0, 150, Q(91, 100), Q(17, 1000)),
            (2, 25, 90, Q(19, 20), Q(11, 2000)),
            (2, 50, 55, Q(97, 100), Q(1, 500)),
            (3, 0, 84, Q(19, 20), Q(47, 10000)),
            (5, 0, 42, Q(977, 1000), Q(11, 10000)),
            (10, 0, 17, Q(99, 100), Q(17, 100000)),
        ):
            v = 1+t*z/(1-z)
            self.assertLess((v**1000 / z**1710 / t**e)**A, 2**(2709*(100-pct)//100))

    def test_prefix_compatibility_gap(self):
        from scripts.reset_language import double_cover_prefix, double_cover_start

        records = [double_cover_prefix(n) for n in range(1, 65)]
        self.assertTrue(all(records[i][0] == records[i+1][0][:i+1] and
                            records[i][1] == records[i+1][1][:i+1]
                            for i in range(63)))
        starts = [double_cover_start(n) for n in range(1, 33)]
        totals = [n+sum(a) for n, (_, a) in enumerate(records[:32], 1)]
        self.assertTrue(all(x > 0 for x in starts))
        self.assertTrue(all(totals[i] > totals[i-1] for i in range(1, len(totals))))
        # Each finite record is realized independently; do not infer a common seed.
        self.assertNotEqual(starts[0], starts[-1])
        self.assertGreater(starts[-1].bit_length(), totals[-1]//2)
        for n in (1, 4, 8, 16, 32):
            self.assertEqual(double_cover_start(n), starts[n-1])

    def test_double_cover(self):
        from scripts.reset_language import double_cover_prefix, double_cover_start

        # Independent target from direct comparisons of integer powers. Verify
        # the actual path by single rounds and bulk elimination, not thresholds.
        def read(x, n):
            resets, counts = [], []
            for _ in range(n):
                c = 0
                while x % 2:
                    x = (3*x+1)//2
                    c += 1
                x //= 2
                counts.append(c)
                resets.append(int(3*winner(x) < x))
            return tuple(resets), tuple(counts)

        self.assertEqual(double_cover_prefix(0), ((), ()))
        for n in (-1, 0):
            with self.assertRaises(ValueError):
                double_cover_start(n)
        for n in (1, 2, 3, 4, 5, 6, 7, 8, 16, 23, 32, 64):
            target = double_cover_prefix(n)
            seed = double_cover_start(n)
            self.assertEqual(read(seed, n), target)
            total = 0
            for j, (r, a) in enumerate(zip(*target), 1):
                self.assertEqual(a, 2+(total % 2)*r)
                total += r
                self.assertLess(2**(3*j-total), 3**(2*j-total))
                self.assertGreater(2**(3*j-total-1), 3**(2*j-total-1))
        # Search all starting values in small cases, without using the residue.
        for n, minimum in enumerate((11, 123, 4091, 4091), 1):
            target = double_cover_prefix(n)
            self.assertEqual(next(x for x in range(1, minimum+1) if read(x, n) == target), minimum)
        self.assertEqual(read(3, 1), ((1,), (2,)))

    def test_centre_labels(self):
        from itertools import combinations, product
        from scripts.reset_language import _sample_bits, centre_labels
        from scripts.winner_windows import advance

        # Brute-force all possible groups, minimizing the last read position.
        def direct(bits, answers):
            out, end, bound = [], -1, -1
            while True:
                d = len(out)
                candidates = []
                for group in combinations(range(end+1+d, len(bits)-d), d+2):
                    values = {answers[j] for j in group}
                    if min(values) <= bound or len(values) < d+2:
                        continue
                    if len({bits[j-d:j+d+1] for j in group}) == 1:
                        candidates.append((max(group), group))
                if not candidates:
                    return out
                last, group = min(candidates)
                out.append(tuple(sorted(group, key=lambda j: answers[j])))
                bound = max(answers[j] for j in group)
                end = last+d

        for bits in product((0, 1), repeat=8):
            for answers in (tuple(range(8)), (2, 0, 9, 3, 3, 11, 5, 8), (1,)*8):
                self.assertEqual(centre_labels(bits, answers), direct(bits, answers))
        self.assertEqual(centre_labels((), ()), [])
        for args in (((1,), ()), ((0,), (-1,)), ((3,), (1,))):
            with self.assertRaises(ValueError):
                centre_labels(*args)
        for bits, answers in [((0,)*80, tuple(range(80))), ((1,)*80, tuple(range(80)))]:
            rows = centre_labels(bits, answers)
            self.assertEqual(len(rows), 7)
            for k in range(81):
                prefix = centre_labels(bits[:k], answers[:k])
                self.assertEqual(prefix, rows[:len(prefix)])
        xs, bits = _sample_bits(837799, 33)
        answers = tuple(advance(x)[1] for x in xs)
        rows = centre_labels(bits, answers)
        self.assertEqual(rows, [(1, 0), (31, 24, 3)])
        self.assertEqual([answers[i] for i in rows[1]], [4, 5, 7])
        self.assertTrue(all(bits[i-1:i+2] == (1, 0, 0) for i in rows[1]))
        self.assertEqual(centre_labels(bits[:-1], answers[:-1]), rows[:1])

    def test_first_return_conflicts(self):
        from collections import Counter
        from itertools import product
        from scripts.reset_language import entry_cap, first_returns, return_conflicts, rotation_words

        # All binary strings up to length 8, not just admissible rotations.
        for n in range(9):
            for bits in product((0, 1), repeat=n):
                s = ''.join(map(str, bits))
                for width in range(1, n+2):
                    pairs = [(i, s.find(s[i:i+width], i+1)) for i in range(n-width+1)]
                    self.assertEqual(sorted(first_returns(bits, width)),
                                     [(i, j) for i, j in pairs if j >= 0])
        for r, q in ((1, 3), (3, 7), (7, 24), (24, 31), (31, 179)):
            size = 2*q+r-1
            counts = Counter()
            for v in rotation_words(size):
                bits = tuple(map(int, format(v, f'0{size}b')))
                starts = [j for i, j in first_returns(bits, q-1) if i == 0]
                self.assertEqual(len(starts), 1)
                counts[starts[0]] += 1
            self.assertEqual(counts, {r: r, q: q+r, q+r: q-r})
        self.assertEqual(entry_cap(54), 4737)
        for args in (((1, 2), 1), ((0,), 0)):
            with self.assertRaises(ValueError):
                first_returns(*args)
        for args in ((1, 0, 1, 0), (1, 2, 2, 2), (0, 2, 1, 0), (1, 2, 2, -1)):
            with self.assertRaises(ValueError):
                return_conflicts(*args)
        self.assertEqual(return_conflicts(1, 10, 2, 0), [])

        # Independent grouped trajectory: single rounds and bulk Josephus deletion.

        for n in range(1, 100):
            self.assertEqual(winner(n), play(n))
        for x, length, rows in [(670617279, 94, [(40, 47, 1, 3), (13, 37, 0, 4), (23, 54, 0, 1)]),
                                (6171, 55, [(1, 18, 0, 3)])]:
            inputs, odds, record = [], [], ''
            for _ in range(length):
                inputs.append(x)
                a = 0
                while x % 2:
                    x = (3*x+1)//2
                    a += 1
                x //= 2
                odds.append(a)
                record += str(int(3*winner(x) < x))
            actual = return_conflicts(inputs[0], length, 23, 11)
            for i, j, left, right in rows:
                self.assertIn((i, j, left, right), actual)
                self.assertEqual(record.find(record[i:i+23], i+1), j)
                self.assertEqual((odds[i+11], odds[j+11]), (left, right))
                self.assertEqual(min(inputs[i:i+54]) >= 4737, length == 94)
                for d in range(12):
                    self.assertEqual(record[i+11-d:i+23-d], record[j+11-d:j+23-d])
            i = rows[-1][0]
            self.assertEqual(record[i:i+23], '00100100010010001001001')

    def test_fixed_window_obstruction(self):
        # From the game and the ordinary odd/even rules, without logarithms.
        x = 27
        values, odds, bits = [], [], []
        while x != 1 and len(values) < 30:
            values.append(x)
            count = 0
            while x % 2:
                x = (3*x + 1)//2
                count += 1
            x //= 2
            odds.append(count)
            bits.append(int(3*play(x) < x))
        self.assertEqual((x, len(values), len(set(values))), (1, 29, 29))
        for j, value, count in [(8, 167, 3), (15, 577, 1)]:
            self.assertEqual((values[j], odds[j]), (value, count))
            self.assertEqual(''.join(map(str, bits[j:j+11])), '00100010010')

        # 16 starts, at most 15 names. Every collision forces a shorter conflict.
        h, k, m = 7, 8, 14
        words = [bits[j:j+m] for j in range(m+2)]
        self.assertEqual(len(set(map(tuple, words))), 15)
        for d in range(h):
            starts = range(d, d+m+2)
            height = max(values[j] for j in starts)
            least = min(sum(odds[j:j+k]) for j in starts)
            self.assertLessEqual(height, 2**(k+least))
            for u, left in enumerate(words):
                for v in range(u+1, len(words)):
                    if left != words[v]:
                        continue
                    self.assertTrue(any(
                        bits[u+j:u+j+h] == bits[v+j:v+j+h]
                        and odds[u+j+d] != odds[v+j+d] for j in range(k)))

        # Dropping the height condition: a repeat need not force a conflict.
        # Three pure halvings give the same odd count, regardless of the bit.
        self.assertEqual(values[23:26], [40, 20, 10])
        self.assertEqual(odds[23:26], [0, 0, 0])
        self.assertGreater(max(values[23:26]), 2)

    def test_layer_drop_code(self):
        from fractions import Fraction as Q
        from itertools import product
        from math import prod
        # α>1.709, ρ>0.29；用整数幂复算门槛，避免对数取整。
        self.assertLess(3**1709, 2**2709)
        self.assertLess(2**271, 3**171)
        for power, t, s, rate in [(2, 5, 7, 1200), (3, 10, 10, 650),
                                  (5, 18, 13, 320), (10, 36, 16, 130), (15, 72, 19, 78)]:
            u = Q(t, t-1) + Q(t, 2**s)
            v = u + Q(t*t, 2**s)
            pressure = u**29 * v**71
            self.assertLess(pressure**(100*power), 2**(27090-power*s*rate))

        # 枚举截断增量，从几何尾恢复无穷乘积。重置位 1 时不得降两层。
        for bits in product((0, 1), repeat=4):
            t, z = 3, Q(1, 32)
            mass = sum(Q(1, t)**sum(ds)*z**sum(d < 0 for d in ds)
                       for ds in product(*(range(r-2, 4) for r in bits)))
            self.assertEqual(mass, prod(Q(t, t-1)*(1-Q(1, t**4)) + t*z +
                                        (1-r)*t*t*z for r in bits))

        # 实际轨道：逐奇轮走，按报三赢家重建层差，检查同码两端的整除性。
        from bisect import bisect_right
        ds = windows.thresholds(10**12)
        seen, signs = {}, set()
        for start in range(1, 4097):
            x, code, odd = start, [], 0
            for _ in range(3):
                old = x
                count = 0
                while x % 2:
                    x = (3*x+1)//2
                    count += 1
                x //= 2
                self.assertLess(2*max(old, x), ds[-1])
                delta = bisect_right(ds, 2*x)-bisect_right(ds, 2*old)
                reset = int(3*winner(x) < x)
                self.assertEqual(count, 2+delta-reset)
                if delta < 0:
                    self.assertLess(x, old)
                signs.add((delta < 0, x < old))
                odd += count
                code.append((reset, delta))
            v, y = seen.setdefault(tuple(code), (start, x))
            self.assertEqual((x-y)*2**(3+odd), (start-v)*3**odd)
            self.assertEqual((start-v) % 2**(3+odd), 0)
        self.assertEqual(signs, {(True, True), (False, True), (False, False)})

    def test_all_reset_words(self):
        from functools import lru_cache
        from itertools import accumulate, product
        from scripts.reset_language import all_words, entry_cap, rotation_words

        @lru_cache(None)
        def direct(v):
            y = self.step(v)
            return y, int(3*winner(y) < y)

        def trace(v, k):
            word = 0
            for _ in range(k):
                v, bit = direct(v)
                word = 2*word+bit
            return v, word

        sizes = [2, 4, 7, 10, 13, 17, 21, 25, 30, 36, 42, 48, 55, 62]
        for k, size in enumerate(sizes, 1):
            actual = all_words(k)
            self.assertEqual(len(actual), size)
            if k > 10:
                continue
            # 按区间和独立判定旋转字；用幂比较逐个试整数，不沿用切点排序。
            f = [sum(3**(2*j-i) > 2**(3*j-i) for i in range(1, j+1))
                 for j in range(k+1)]
            rotation = set()
            for w in product((0, 1), repeat=k):
                p = list(accumulate(w, initial=0))
                if all(p[j]-p[i]-f[j-i] in (0, 1)
                       for i in range(k) for j in range(i+1, k+1)):
                    rotation.add(sum(v << i for i, v in enumerate(reversed(w))))
            self.assertEqual(rotation_words(k), rotation)
            self.assertEqual(len(rotation), k+1)
            cap = [3, 12, 59, 78, 98, 118, 137, 157, 177, 264][k-1]
            self.assertEqual(entry_cap(k), cap)
            direct_set = {trace(v, k)[1] for v in range(1, (cap << (k-1))+1)}
            self.assertEqual(actual, direct_set | rotation)
        self.assertEqual(set(range(8))-all_words(3), {0b110})
        self.assertEqual(trace(354, 4), (50, 0b1001))
        self.assertEqual(trace(355, 4), (50, 0b0001))
        for fn in (all_words, entry_cap, rotation_words):
            with self.assertRaises(ValueError):
                fn(0)

    def test_overlap_budget(self):
        from itertools import product
        from itertools import accumulate
        # 用有理斜率 9/31：先验证长度 ≤12 的所有下取整与真实斜率相同。
        n = 12
        self.assertEqual(blocks.floors(n), [9*i//31 for i in range(n+1)])
        feasible = overlapping = 0
        for word in product((0, 1), repeat=n):
            p = list(accumulate((31*b-9 for b in word), initial=0))
            intervals = [(i, j) for i in range(n) for j in range(i+1, n+1)]
            if any(p[j]-p[i] <= -31 for i, j in intervals):
                continue  # 不满足单向误差必要条件
            feasible += 1
            bad = [(i, j) for i, j in intervals if p[j]-p[i] > 31]
            minimal = [(i, j) for i, j in bad if not any(
                i <= u and v <= j and (i, j) != (u, v) for u, v in bad)]
            overlapping += any(i < u < j for i, j in minimal for u, _ in minimal)
            cost = sum(p[j]-p[i]-31 for i, j in minimal)
            # 任意不相交区间的正超额和均受总误差控制；枚举末段做最优分割。
            best = [0]
            for j in range(1, n+1):
                best.append(max(best[i]+max(0, p[j]-p[i]-31) for i in range(j)))
            self.assertLessEqual(cost, best[-1], word)
        self.assertEqual(feasible, 2812)
        self.assertGreater(overlapping, 0)

    def test_overlap_constants(self):
        from scripts.record_pressure import LOG2, LOGB, record_ranges
        for k, arg, new, old in [(10, 3, 62, 105), (24, 3, 171, 848),
                                 (179, 24, 5518, 70999), (9126, 179, 3549171, 203372261),
                                 (27767, 9126, 415435644, 1030091997)]:
            bounds = {}
            for j, a, _ in record_ranges(k+1):
                if j == 1:
                    continue
                gap_lo = j*LOG2[0]-(2*j-a)*LOGB[1]
                gap_hi = j*LOG2[1]-(2*j-a)*LOGB[0]
                self.assertGreater(gap_lo, 0)
                lo, hi = LOGB[0]/gap_hi, LOGB[1]/gap_lo
                bounds[j] = ((k-j+1)*lo, (k-j+1)*hi)
            last = max(bounds)
            previous = tuple(int(k*v/(k-last+1)) for v in bounds[last])
            self.assertEqual(previous, (old, old))
            lower, upper = bounds[arg]
            self.assertEqual((int(lower), int(upper)), (new, new))
            self.assertTrue(all(hi < lower for j, (_, hi) in bounds.items() if j != arg))

    def test_block_counts(self):
        from itertools import product
        from math import log
        rho = 2-log(2)/log(1.5)
        for k in range(1, 8):
            cuts = sorted(range(k+1), key=lambda j: (-j*rho) % 1)
            points = [(-j*rho) % 1 for j in cuts]+[1]
            words = []
            for a, b in zip(points, points[1:]):
                heights = [int((a+b)/2+j*rho) for j in range(k+1)]
                words.append(tuple(y-x for x, y in zip(heights, heights[1:])))
            for bits in product((0, 1), repeat=8):
                order, actual, signed, bad = blocks.block_counts(list(bits), k)
                windows_k = [bits[i:i+k] for i in range(9-k)]
                self.assertEqual(order, cuts)
                self.assertEqual(actual, [windows_k.count(w) for w in words])
                self.assertEqual(bad, len(windows_k)-sum(actual))
                self.assertEqual(sum(signed), len(windows_k))
                if not bad:
                    self.assertEqual(signed, actual)
        self.assertEqual(blocks.block_counts([1, 0, 1], 3),
                         ([0, 3, 2, 1], [0]*4, [-1, 1, 0, 1], 1))
        with self.assertRaises(ValueError):
            blocks.block_counts([1, 2], 2)

    def test_orbit_frequencies(self):
        from math import log
        rho = 2-log(2)/log(1.5)
        for start, k, n, bad_count in [(27, 3, 27, 2), (27, 10, 20, 3), (837799, 10, 125, 3),
                                       (3935232, 24, 29, 12), (1, 3, 40, 40)]:
            samples = windows.sample(start, n+k)
            bits = [int(3*winner(y) < y) for y in samples[1:]]
            order, actual, signed, bad = blocks.block_counts(bits, k)
            self.assertEqual(bad, bad_count)
            if start == 27 and k == 3:
                self.assertEqual(actual, [3, 7, 8, 7])
                self.assertEqual(signed, [1, 9, 8, 9])
            ds = windows.thresholds(max(samples))
            mass = sum(log(a/b)/log(1.5) for _, a, b in
                       (windows.certificate(x, ds) for x in samples[:-1]))
            delta = min(1-(j*rho) % 1 for j in range(1, k+1))
            self.assertLessEqual(bad, k*mass/delta+1e-9)
            for i, a in enumerate(order):
                b = order[(i+1) % len(order)]
                width = ((a-b)*rho) % 1
                self.assertLessEqual(abs(signed[i]-n*width), abs(a-b)*(1+mass)+1e-9)
                self.assertLessEqual(abs(actual[i]-signed[i]), 2*bad+abs(a-b)*mass+1e-9)

    def test_predecessors(self):
        for y in range(1, 257):
            self.assertEqual(list(blocks.predecessors(y)),
                             [x for x in range(2*y, 0, -1) if self.step(x) == y])
        with self.assertRaises(ValueError):
            list(blocks.predecessors(0))

    def test_minimal_words(self):
        # 独立枚举二进制字，不预设上纪录判据。检查所有真子段。
        from itertools import product
        f = blocks.floors(12)
        for k in range(1, 13):
            words = [w for w in product((0, 1), repeat=k) if sum(w) > f[k]+1 and
                     all(f[j] <= sum(w[i:i+j]) <= f[j]+1
                         for j in range(1, k) for i in range(k-j+1))]
            case = blocks.obstruction(k)
            self.assertEqual(words, [case[0]] if case else [])
        self.assertEqual([j for j in range(25) if blocks.obstruction(j)], [2, 3, 10, 17, 24])

    def test_complete_starts(self):
        from collections import Counter
        from functools import lru_cache
        flag = lru_cache(maxsize=100000)(lambda y: int(3*winner(y) < y))
        expected = {2: (2, 12, {1: 2}), 3: (20, 59, {1: 3, 4: 3}),
                    10: (2688, 264, {4: 1, 10: 29}),
                    17: (1769472, 688, {4: 401, 6: 1, 9: 1, 10: 217, 14: 12, 31: 1, 1822: 81}),
                    24: (343932928, 2105, {10: 2550, 14: 8261, 31: 16875, 47: 8098, 1822: 1589})}
        for k, (largest, bound, ends) in expected.items():
            obstruction = blocks.obstruction(k)
            if obstruction is None:
                self.fail(f'长度 {k} 未找到禁块')
            word, cap = obstruction
            self.assertEqual(cap, bound)
            pairs = list(blocks.witnesses(k))
            self.assertEqual(Counter(y for _, y in pairs), ends)
            self.assertEqual(len({x for x, _ in pairs}), len(pairs))
            self.assertEqual(max(x for x, _ in pairs), largest)
            # 全部回放，获胜者按圈淘汰计算，不读 D 序列。
            times = []
            for x, _ in pairs:
                if x > 1:
                    t = drop(x, 44)
                    if t is None:
                        self.fail(f'{x} 未在 44 次取样内首降')
                    times.append(t)
            self.assertEqual(max(times), {2: 1, 3: 6, 10: 3, 17: 26, 24: 44}[k])
            if k == 24:
                self.assertIn((45927, 47), pairs)
                self.assertEqual(drop(45927, 44), 44)
                self.assertEqual({x for x, end in pairs if end >= x}, {1185, 1778, 1779})
            for x, end in pairs:
                for bit in word:
                    x = self.step(x)
                    self.assertEqual(flag(x), bit)
                self.assertEqual(x, end)
            for y in ends:
                for _ in range(52-k):
                    y = self.step(y)
                self.assertEqual(y, 1)
            if k <= 10:
                # x_i ≥ x_0/2^i 给出与反查无关的完整正向范围。
                direct = set()
                for start in range(1, cap*2**(k-1)+1):
                    x = start
                    for bit in word:
                        x = self.step(x)
                        if flag(x) != bit:
                            break
                    else:
                        direct.add((start, x))
                self.assertEqual(direct, set(pairs))
        x = 3935232
        for _ in range(51):
            x = self.step(x)
            self.assertNotEqual(x, 1)
        self.assertEqual(self.step(x), 1)


class WinnerTests(unittest.TestCase):
    def test_integer_error(self):
        ds = windows.thresholds(10**9)
        zeros = 0
        for x in range(1, 200001):
            bit, num, den = windows.certificate(x, ds)
            zeros += num == den
            if x <= 512:
                y, a = x, 0
                while y % 2:
                    y = (3*y+1)//2
                    a += 1
                y //= 2
                self.assertEqual((y, a), windows.advance(x))
                self.assertEqual(bit, int(3*winner(y) < y))
                self.assertEqual(num, 2*y*(3*x-winner(x))*2**(2-bit))
                self.assertEqual(den, x*(3*y-winner(y))*3**(2-bit))
        self.assertEqual(zeros, 16868)
        self.assertEqual(windows.certificate(6, ds), (0, 432, 432))
        with self.assertRaises(ValueError):
            windows.certificate(31, [1, 2])

    def test_half_window(self):
        from fractions import Fraction as Q
        with self.assertRaises(ValueError):
            windows.half_window(0)
        for n, lo, hi, m in [(1, 0, 1, 1), (7, 2, 4, 151), (10, 4, 5, 227),
                              (16, 6, 8, 574), (24, 10, 11, 1827),
                              (32, 13, 16, 3000), (64, 27, 30, 7640)]:
            self.assertEqual(windows.half_window(n), (lo, hi, m))
            # 不扫事件增量；逐个切点直接读整字，再逐对核对追赶距离。
            b = Q(3, 2)
            def wrap(t):
                while t < 1:
                    t *= b
                while t >= b:
                    t /= b
                return t
            steps = [wrap(Q(9, 8)**i) for i in range(n)]
            cuts = [(i, wrap(c/u)) for i, u in enumerate(steps) for c in (1, Q(6, 5))]
            words = {tuple(wrap(t*u) < Q(6, 5) for u in steps) for _, t in cuts}
            if n == 64:
                self.check_half_graph(words)
            self.assertEqual((min(map(sum, words)), max(map(sum, words))), (lo, hi))
            if n > 1:
                gap = min(wrap(t/s) for i, s in cuts for j, t in cuts if i < j)
                self.assertLess(Q(m+1, m)**(n-1), gap)
                self.assertGreaterEqual(Q(m, m-1)**(n-1), gap)
            for start in (m << (n-1), (m+1) << (n-1), 3*2**(3*n)-1):
                self.assertGreaterEqual(min(windows.sample(start, n)), m)
                self.assertIn(tuple(2*winner(x) < x for x in windows.sample(start, n)), words)

        worst = (0, 0)
        for start in range(1, 7640):
            v = start
            t = 0
            while t < 261 and v != 1:
                t += 1
                v = 3*v+1 if v % 2 else v//2
            self.assertEqual(v, 1)
            worst = max(worst, (t, start))
        self.assertEqual(worst, (261, 6171))
        bad = []
        for start in range(1, 50):
            xs = windows.sample(start, 7)
            if len(set(xs)) == 7 and not 2 <= sum(2*winner(x) < x for x in xs) <= 4:
                bad.append(start)
        self.assertEqual(bad, [24, 48, 49])

    def check_half_graph(self, words):
        from collections import defaultdict
        graph = defaultdict(list)
        for word in words:
            graph[word[:-1]].append(word[1:])
        self.assertEqual((len(words), len(graph)), (128, 126))
        branch = {v for v in graph if len(graph[v]) == 2}
        self.assertEqual(len(branch), 2)
        seen, rows = set(), set()
        for start in branch:
            for nxt in graph[start]:
                edge = nxt[-1]
                path = [start]
                while nxt not in branch:
                    self.assertNotIn(nxt, path)
                    path.append(nxt)
                    nxt, = graph[nxt]
                seen.update(path)
                excess = [sum(not v[j] and v[j+1] for j in range(5))-1-int(v[5])
                          for v in path]
                self.assertTrue(set(excess) <= {0, 1})
                rows.add((int(start[0]), int(edge), int(nxt[0]), len(path),
                          sum(v[0] for v in path), sum(not v[0] and v[1] for v in path),
                          tuple(i for i, e in enumerate(excess) if e)))
        self.assertEqual(seen, set(graph))
        self.assertEqual(rows, {(0, 0, 1, 5, 1, 2, ()), (0, 1, 0, 55, 25, 16, ()),
                                (1, 0, 0, 81, 37, 23, (58,)), (1, 1, 0, 26, 13, 7, ())})

    def test_small_floor_descent(self):
        # 只检奇数，偶数一步下降。每个起点独立走标准步，超限即失败。
        worst = (0, 0)
        for start in range(3, 1 << 23, 2):
            x, t = start, 0
            while x >= start and t < 402:
                x = 3*x+1 if x % 2 else x//2
                t += 1
            if x >= start:
                self.fail(f'首降超限：{start}')
            if t > worst[0]:
                worst = (t, start)
        self.assertEqual(worst, (401, 8088063))

    def test_defect_clock(self):
        from fractions import Fraction as Q
        b, s, d = Q(3, 2), Q(9, 8), Q(6, 5)
        c = 1+Q(1, 2**23)
        g = s**5/b/d
        self.assertEqual(g, Q(32805, 32768))
        self.assertLess(s*c, d)
        self.assertLess(d*s*c, b)
        u, turns = [Q(1)], [0]
        for j in range(1, 390):
            x = u[-1]*s
            turns.append(turns[-1]+int(x >= b))
            u.append(x/b if x >= b else x)
        pts = sorted(u[:-1]) + [b]
        self.assertLess(max(y/x for x, y in zip(pts, pts[1:]))*c**388, g)
        self.assertEqual([j for j in range(1, 390)
                          if u[j] < g*c**5 or u[j]*c**(j+5) > b/g], [179, 210, 389])
        self.assertEqual([turns[j] for j in (179, 210, 389)], [51, 61, 113])
        self.assertGreater(u[389]**26, g*c**5)
        self.assertLess(u[389]*g*c**394, b)
        self.assertLess(u[210]*g*c**215, b)
        self.assertGreater(u[179], g*c**5)
        self.assertLess(u[179]*g*c**184, b**2)

    def test_cut_bound(self):
        from fractions import Fraction as Q
        grids = [(2, 7), (7, 24), (9, 31), (52, 179)]
        for states, floor, pairs in [([], 1, grids), ([1], 0, grids), ([2], 2, []),
                                     ([2, 2], 1, grids), ([1], 2, [(3, 7)])]:
            with self.assertRaises(ValueError):
                windows.cut_bound(states, floor, pairs)
        self.assertEqual(windows.cut_bound([1]*31, 2, grids), 1)
        states = windows.sample(27, 30)
        self.assertEqual([i for i, x in enumerate(states) if x < 32],
                         [0, 1, 22, 24, 25, 26, 27, 28, 29])
        # 两个完整七点组，另外十六点单列；第 8、15 号样本的出边都不收费。
        mass = sum((Q(1, states[i]) for i in [*range(2, 8), *range(9, 15)]), Q())
        cap = windows.cut_bound(states, 32, grids)
        self.assertEqual(cap, (20 + Q(35, 2)*mass)/30)
        self.assertLess(cap, Q(696, 1000))
        self.assertEqual(min(windows.grid_bound(states, a, q) for a, q in grids), 1)
        # 独立从游戏递推出 W；在全部跳点的两侧用整数幂比较误差，不取浮点对数。
        coords = sorted(Q(3*x, 3*x-winner(x)) for x in states)
        for i, ratio in enumerate(coords):
            # |i/30-log_B(ratio)| 与 |(i+1)/30-log_B(ratio)| 均小于 1/6。
            self.assertLess(Q(3, 2)**(i+1-5), ratio**30)
            self.assertLess(ratio**30, Q(3, 2)**(i+5))
        self.assertGreater(cap, Q(1, 6))
        states = windows.sample(837799, 130)
        self.assertLess(windows.cut_bound(states, 32, grids), Q(223, 1000))
        self.assertGreater(min(windows.grid_bound(states, a, q) for a, q in grids), Q(307, 1000))

    def test_grid(self):
        for a, q in [(2, 7), (7, 24), (9, 31), (52, 179), (113, 389)]:
            self.assertTrue(windows.grid_ok(a, q))
            for length in (q, 2*q+1):
                states = windows.sample(2**(length+22), length)
                cap = windows.grid_bound(states, a, q)
                self.assertLess(windows.measured(states), float(cap))
        self.assertFalse(windows.grid_ok(3, 7))
        self.assertFalse(windows.grid_ok(2, 6))
        with self.assertRaises(ValueError):
            windows.grid_bound([7, 11], 2, 7)
        self.assertEqual(windows.measured(windows.sample(1, 9)), 1)
        self.assertEqual(windows.grid_bound([1]*9, 2, 7), 1)


class ClockTests(unittest.TestCase):
    def test_survivor_merge(self):
        # 用标准步推进；奇数乘三加一和紧跟的折半分别计时。
        def walk(x, n):
            y, odds, steps, mask = x, 0, 0, 0
            for j in range(n):
                if y % 2:
                    mask |= 1 << j
                    odds += 1
                    y = 3*y+1
                    steps += 1
                y //= 2
                steps += 1
                self.assertGreater(y, x)
                self.assertGreater(3**odds, 1 << (j+1))
            return y, odds, steps, mask

        for x, bits in ((311291, 0x3c7dcb69f576db), (311295, 0xa07e4bc67cbfff)):
            self.assertEqual(walk(x, 56), (648425, 36, 92, bits))
        self.assertGreater(3**38, 2**60)
        stride = 3 << 56
        for k, expected in ((60, 1), (61, 1), (64, 3), (68, 19), (72, 226)):
            for start in (1, 311292, 2**180+37):
                t0 = (start-311291+stride-1)//stride
                tails = set()
                for t in range(t0, t0+(1 << (k-58))):
                    x = 311291+stride*t
                    self.assertLessEqual(start, x)
                    self.assertLess(x+4, start+(1 << k))
                    self.assertEqual((x+4) % 3, 0)
                    z = 648425+3**37*t
                    if z % 4 != 3:  # 汇合后头两轮须均为奇轮
                        continue
                    z = (9*z+5)//4
                    mask = odds = 0
                    for j in range(k-60):
                        mask |= (z % 2) << j
                        odds += z % 2
                        z = (3*z+1)//2 if z % 2 else z//2
                        if 3**odds <= 1 << (j+1):
                            break
                    else:
                        self.assertNotIn(mask, tails)
                        tails.add(mask)
                        self.assertEqual(walk(x, k)[:3], walk(x+4, k)[:3])
                self.assertEqual(len(tails), expected)

    def test_survivor_label_cost(self):
        # 分母取 3^奇轮数，逐个比较标签和回推至起点的加法项。
        cases = [(k, range(start, start+(1 << k)))
                 for k in range(1, 14) for start in (1, 2**90+9)]
        cases.append((56, range(311291, 311296, 4)))
        for k, points in cases:
            groups = {}
            for x in points:
                y, slope, bias = x, 1, 0
                for j in range(k):
                    if y % 2:
                        y = 3*y+1
                        slope *= 3
                        bias = 3*bias+(1 << j)
                    y //= 2
                    if slope <= 1 << (j+1):
                        break
                else:
                    self.assertEqual(y << k, slope*x+bias)
                    groups.setdefault((y, slope), []).append(bias)
            for (_, slope), biases in groups.items():
                n = len(biases)
                self.assertGreaterEqual(2*sum(biases), slope*n*(n-1))
            if k == 56:
                left, right = groups[648425, 3**36]
                self.assertEqual(left-right, 4*3**36)

    def test_long_survivors(self):
        from math import comb

        def minimum_ones(k, r):
            m = 0
            while 3**(36+m) <= 1 << (k+r):
                m += 1
            return m

        def lift(i, j, residue, offset):
            # 参数 t = residue + 2^i u；中段当前值 = offset + 3^(37+j) u。
            if i == n:
                yield residue
                return
            slope = 3**(37+j)
            for bit in (0, 1):
                z = offset+bit*slope
                count = j+z%2
                if count > m or count*n < m*(i+1):
                    continue
                yield from lift(i+1, count, residue+(bit << i),
                                (3*z+1)//2 if z%2 else z//2)

        self.assertEqual(minimum_ones(240, 110), 185)
        self.assertGreater(minimum_ones(240, 110), 240-59)
        for k, r, expected in ((68, 0, 4), (72, 0, 22), (74, 1, 35),
                               (80, 4, 285), (100, 16, 260), (200, 76, 70)):
            n, m = k-59, minimum_ones(k, r)
            self.assertLessEqual(m, n)
            residues = list(lift(0, 0, 0, 648425))
            self.assertEqual(len(residues), expected)
            self.assertEqual(len(set(residues)), expected)
            self.assertGreaterEqual(expected*n, comb(n, m))
            if n <= 15:
                # 逐个 t 正走；不使用提升递推。
                direct = set()
                for t in range(1 << n):
                    z, odds = 648425+3**37*t, 0
                    for i in range(1, n+1):
                        odds += z%2
                        z = (3*z+1)//2 if z%2 else z//2
                        if odds*n < i*m:
                            break
                    else:
                        if odds == m:
                            direct.add(t)
                self.assertEqual(set(residues), direct)
            for start in (1, 2**310+41):
                stride = 3 << 56
                top = start+(1 << (k-1))
                first = (top-311291+stride-1)//stride
                groups = {}
                for residue in residues:
                    t = first+(residue-first) % (1 << n)
                    x = 311291+stride*t
                    self.assertLessEqual(top, x)
                    self.assertLess(x+4, start+(1 << k))
                    self.assertEqual((x+4)%3, 0)
                    a, b, j = x, x+4, 0
                    for i in range(1, k-2):
                        j += b%2
                        a = (3*a+1)//2 if a%2 else a//2
                        b = (3*b+1)//2 if b%2 else b//2
                        self.assertGreater(a, x)
                        self.assertGreater(b, x+4)
                        self.assertGreater(3**j, 1 << i)
                        if i == 56:
                            self.assertEqual(a, b)
                            self.assertEqual(b, 648425+3**37*t)
                    self.assertEqual(j, 36+m)
                    before = b
                    for i in range(k-2, k+r+1):
                        j += b%2
                        b = (3*b+1)//2 if b%2 else b//2
                        self.assertGreater(b, x+4)
                        self.assertGreater(3**j, 1 << i)
                    extra = (b << (k+r)) - (before << (k-3))*3**(j-36-m)
                    self.assertTrue(0 <= extra < 3**j)
                    self.assertEqual(groups.setdefault(b, j), j)

    def test_early_meeting(self):
        def step(x):
            return (3*x+1)//2 if x%2 else x//2

        # 直接在整数状态上穷举逆树，不使用证明中的平移常数项。
        def verify(x, m, slack):
            z = x
            for j in range(m+1):
                nodes = {z}
                for t in range(max(m, j+slack)+1):
                    self.assertGreaterEqual(min(nodes), x)
                    if slack and j < t < j+slack:
                        if not j:
                            self.assertEqual(nodes, {x << t})
                        self.assertGreaterEqual(min(nodes), 2*x)
                    if t == j:
                        self.assertIn(x, nodes)
                    nodes = {2*v for v in nodes} | {(2*v-1)//3 for v in nodes if v%3 == 2}
                z = step(z)

        for m in range(1, 13):
            power = 3
            while power <= 1 << max(0, m-4):
                power *= 3
            period = (1 << m)*power
            x = power*(-pow(power, -1, 1 << m) % (1 << m))
            if m >= 4:
                self.assertLessEqual(16*period, 3*4**m)
            for seed in (x, x+period):
                self.assertEqual(seed % power, 0)
                self.assertEqual((seed+1) % (1 << m), 0)
                verify(seed, m, 2+power.bit_length())
        verify(255, 6, 0)
        self.assertEqual(255 % 9, 3)
        smaller = 736447
        for _ in range(10):
            smaller = step(smaller)
        self.assertEqual(smaller, step((1 << 20)-1))
        self.assertEqual(smaller, 1572863)

    def test_first_passage_by_trajectory(self):
        # 小门槛故意让短窗也触发停止，非大尺度归纳的替代。
        for k in range(2, 13):
            for start in (1, 2**201+1):
                for height in (1, 3):
                    hits = {}
                    for x in range(start, start+2**k):
                        y = x
                        odd = 0
                        for j in range(1, k+1):
                            if y % 2:
                                odd += 1
                                y = 3*y+1
                            y //= 2
                            t = 1 + min(j, k-j)
                            if 2**j >= 2**height * 3**odd * t**2:
                                hits[j, odd] = hits.get((j, odd), 0) + 1
                                diff = (2**j)*y - 3**odd*start
                                self.assertGreaterEqual(diff, 0)
                                self.assertLess(diff, (3**odd)*(2**k)
                                                + (2**(j-odd))*(3**odd-2**odd))
                                break
                    result = clocks.partition(k, height)
                    self.assertEqual(result.hits, hits)
                    self.assertEqual(result.survivors, 2**k-sum(hits.values()))

    def test_clocks_and_scales(self):
        for k, classes in [(128, (64, 71)), (256, (138, 151)), (512, (286, 313))]:
            for level, expected in zip((0, k.bit_length()-1), classes):
                height = clocks.barrier(k, level)
                cut = clocks.partition(k, height)
                self.assertEqual(len(cut.hits), expected)
                for j, odd in cut.hits:
                    ell = clocks.child_scale(k, j, height)
                    self.assertTrue(k <= 2*ell and ell < k)
                    self.assertLessEqual(j+level*ell, (level+1)*k)
                    self.assertLessEqual(3**odd * (2**(k-j)) + (3**odd-1)//(2**odd) + 1,
                                         2**ell)
        for k, expected in [(6, 21), (8, 45), (10, 95), (12, 281)]:
            short = clocks.labels(2**k, 2**k, clocks.clock(k))
            self.assertEqual(len(short), expected)
            self.assertLessEqual(len(clocks.labels(2**k, 2**k, k*k)), len(short))
        with self.assertRaises(ValueError):
            clocks.barrier(2, -1)


class DriftTests(unittest.TestCase):
    def test_direction_and_thresholds(self):
        for a in (3, 5, 7, 9, 11, 15):
            terminal, live = profile.counts(100, a)
            row = [1]
            for i in range(1, 101):
                row = [x+y for x, y in zip([0]+row, row+[0])]
                allowed = [j for j in range(i+1) if (a**j > 2**i) == (a == 3)]
                row = [v if j in allowed else 0 for j, v in enumerate(row)]
                self.assertEqual(live[i], sum(row))
                self.assertEqual(terminal[i], sum(comb(i, j) for j in allowed))
            for step in (1, 3):
                self.assertEqual(drifts.block(12, a, 11, step)[0], live[12])
        for a in (0, 1, 2, 4):
            with self.assertRaises(ValueError):
                profile.counts(2, a)
        with self.assertRaises(ValueError):
            drifts.block(8, 5, stride=2)

    def test_actual_survival(self):
        self.assertEqual(drifts.compare(13, 7, 5), (False, False))
        self.assertEqual(drifts.compare(56, 7, 5), (True, False))
        self.assertEqual(drifts.compare(1, 2, 3), (False, True))
        self.assertEqual(drifts.block(7, 5), (20, [56, 72, 80]))
        self.assertEqual(drifts.block(8, 5), (35, [56]))
        self.assertEqual(drifts.block(10, 5), (112, []))
        self.assertEqual(drifts.block(15, 5), (2605, [448]))
        self.assertEqual(drifts.block(7, 5, 10000), (20, []))
        self.assertEqual(drifts.block(0, 5), (1, []))


class ScarcityTests(unittest.TestCase):
    def test_endpoint_spread(self):
        for n in range(1, 13):
            s, h, _ = atlas.target(n)
            charts = atlas.endpoint_charts(n)
            power, lo, hi = list(atlas.offset_envelopes(s, paired=True))[-1]
            offsets = [(1 << h)*c.base - power*(16*c.residue-1) for c in charts]
            self.assertEqual((min(offsets), max(offsets)), (lo, hi))
            self.assertEqual(lo, 129*3**n-64*2**n)
            self.assertTrue(all(c.base % 3 for c in charts))
            self.assertEqual(len({c.base % power for c in charts}), len(charts))
        self.assertEqual(scarcity.multiplicity(269), 1)
        self.assertEqual(scarcity.multiplicity(270), 2)

    def test_all_depths_and_capacity(self):
        for s in range(1, 9):
            for d in range(1, s+1):
                # 枚举可逆终点，不预设最后一个约瑟夫分支。
                available = sum(1 for z in range(1, 3**s+1)
                                if z % 3 and atlas.has_history(z, d))
                self.assertEqual(available, 2**(d-1)*3**(s-d))
        self.assertEqual(scarcity.capacity(20), 8388632)
        self.assertEqual(atlas.count_classes(20)-scarcity.capacity(20), 110948)
        for s in range(24, 38):
            n = s-4
            self.assertGreater(atlas.count_classes(n), scarcity.capacity(n))
            if s not in (24, 25, 27):
                self.assertGreater(scarcity.rotation_floor(n), scarcity.capacity(n))
        for s in (38, 39):
            n = s-4
            length = 3*n//2
            self.assertGreater(192*comb(length, n), (192+s)*length*(2**(s-1)+s))
        for d in (0, 25):
            with self.assertRaises(ValueError):
                scarcity.capacity(20, d)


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


class ProfileTests(unittest.TestCase):
    def test_two_counts(self):
        terminal, live = profile.counts(512)
        # 逐层切掉所有失败前缀，另按最终斜率直接求二项尾，不依赖生成函数。
        row = [1]
        for n in range(1, 513):
            row = [a+b for a, b in zip([0]+row, row+[0])]
            for even in range(n, -1, -1):
                if 3**(n-even) > 2**n:
                    break
                row[even] = 0
            self.assertEqual(live[n], sum(row))
            if n <= 40 or n in (317, 512):
                self.assertEqual(terminal[n], sum(comb(n, j) for j in range(n+1)
                                                  if 3**j > 2**n))
        with self.assertRaises(ValueError):
            profile.counts(-1)
        with self.assertRaises(ValueError):
            profile.profile(live, 10, 11)
        self.assertAlmostEqual(profile.profile(live, 317, 317)[0], 9.184566, places=5)

    def test_leaf_predictions(self):
        for k in range(21):
            r = crossing.scan(2**k+1, 500)
            self.assertEqual(profile.tree_size(k), (r.grouped_leaves, r.singleton_scans))
        self.assertEqual(profile.tree_size(27), (502524, 1762293))
        self.assertEqual(profile.tree_size(28), (502524, 3524586))
        self.assertEqual(profile.tree_size(29), (1166059, 6385637))


class CrossingTests(unittest.TestCase):
    def test_record_ranges(self):
        from decimal import Decimal, localcontext
        from fractions import Fraction as F
        from scripts import record_pressure as rp
        with localcontext() as ctx:
            ctx.prec = 100
            rho = 2-Decimal(2).ln()/Decimal('1.5').ln()
            left = list(rp.record_ranges(rp.LIMIT))
            self.assertEqual(left[-1][2], rp.LIMIT)
            self.assertEqual([s for _, _, s in left[:-1]], [u for u, _, _ in left[1:]])
            for u, a, s in left:
                c = int(s*rho)+1
                self.assertEqual(a, int(u*rho)+1)
                self.assertEqual(s*a-u*c, 1)
                self.assertLess(c-s*rho, a-u*rho)
            # 由定义逐项扫描首段，不用上下格点转移。
            best, brute = Decimal(0), []
            for i in range(1, 111458):
                r = (i*rho) % 1
                if r > best:
                    best = r
                    brute.append(i)
            self.assertEqual(brute, [u for u, _, _ in left if u <= 111457])
            for q in (F(1, 2), F(1, 9), F(1, 1000000), F(99999, 100000)):
                lo = rp.neg_log_lower(q)
                self.assertLessEqual(Decimal(lo.numerator)/lo.denominator,
                                     (Decimal(q.denominator)/q.numerator).ln())

    def test_record_pressure(self):
        from fractions import Fraction as F
        from scripts import record_pressure as rp
        from scripts.valley_density import lower_ratio
        count, rows = rp.certify()
        self.assertEqual((count, len(rows)), (97, 10))
        self.assertEqual([1+mass//1 for _, _, _, mass, _, _ in rows],
                         [396, 1050, 6823, 12693, 33210, 8392530, 15822532, 30604430, 75276105, 146776920])
        self.assertTrue(all(lo-hi > F(16, 10000) for _, _, _, _, hi, lo in rows))
        for threshold, expected in [(F(19, 10), 3567738744749822615574), (F(2), 4388048772309637163655)]:
            self.assertEqual(1+int(rp.LIMIT*lower_ratio(389, F(23, 100), threshold)), expected)

    def test_pressure_paths(self):
        from fractions import Fraction as F
        from itertools import product
        from math import prod
        from scripts import crossing_pressure as cp
        # 不逐层转移：枚举小窗的全部奇轮数组，倒推各层；直接以原始区间计数。
        for length in (1, 2, 3):
            cells = list(cp.arcs(length))
            self.assertEqual(len(cells), length+1)
            self.assertEqual(sorted(p[0]*u for p, u, _ in cells),
                             sorted(p[0] for p, _, _ in cells)[1:]+[cp.B])
            for p, u, steps in cells:
                for end in (0, 1, 2):
                    total = 0
                    cap = end+sum(steps)
                    for word in product(range(cap+1), repeat=length):
                        if sum(word) > cap:
                            continue
                        levels = [cap-sum(word)]
                        for a, k in zip(word, steps):
                            levels.append(levels[-1]+a-k)
                        if min(levels) < 0:
                            continue
                        start = cp.HEIGHT*p[0]*cp.B**levels[0]
                        copies = 1+(start*u-start/(1+cp.DRIFT))//2**(length+sum(word))
                        total += copies*prod(cp.weight(x*u, h, i == length)
                                             for i, (x, h) in enumerate(zip(p, levels)))
                    self.assertEqual(cp.arc_sum(p, u, steps, end), F(total, cp.SCALE**(length+1)))

    def test_pressure_exclusions(self):
        from fractions import Fraction as F
        from scripts import crossing_pressure as cp
        mass, mean, upper = cp.pressure_certificate()
        self.assertTrue(42714 < mass < 42715)
        self.assertLess(mean, F(18, 10**6))
        self.assertLess(upper, F(742548, 10**6))
        self.assertEqual(cp.excluded(), [(53459580749, 33729240108), (74969440828, 47300450827),
                                         (96479300907, 60871661546), (106919161498, 67458480216)])
        kept = set(cp.candidates())-set(cp.excluded())
        self.assertEqual(len(kept), 26)
        self.assertTrue(all(2*cp.EXTERNAL*cp.gap(p)[1] < upper*(p[0]-p[1]) for p in kept))
        self.assertEqual(int(cp.BOUND*(cp.P[0]-cp.P[1])/(2*cp.gap(cp.P)[0])), 141399521225696199536)

    def test_layer_histogram(self):
        from scripts.crossing_bands import layer_counts
        # 独立核对：固定零点后由三叉树系数公式计算，不做逐层转移。
        for length in range(1, 36):
            expected = [(length+1)*2*(length-h)*comb(2*length+h, h)//(2*length+h)
                        for h in range(length)]
            self.assertEqual(layer_counts(length, length+1), expected+[0])
        self.assertEqual(layer_counts(25, 7),
                         [26, 1248, 30498, 505648, 6395298, 65780208, 572835978])

    def test_band_exclusions(self):
        from fractions import Fraction as F
        from scripts import crossing_bands as bands
        from scripts import crossing_cone as cone
        fraction, upper = bands.band_certificate()
        self.assertEqual(fraction, F(12759881596, 73207796499))
        self.assertLess(upper, F(784, 1000))
        self.assertEqual(bands.excluded(), [(74969440828, 47300450827),
                                            (96479300907, 60871661546)])
        kept = set(cone.candidates())-set(bands.excluded())
        self.assertEqual(len(kept), 28)
        self.assertTrue(all(2*cone.EXTERNAL*cone.gap(p)[1] < upper*(p[0]-p[1]) for p in kept))
        # 下一个逼近点不在严格时限内。
        self.assertEqual(cone.combine(11, -1)[0], 114208327604)

    def test_run_gates(self):
        from decimal import Decimal, localcontext
        from scripts import crossing_cone as cone
        with localcontext() as ctx:
            ctx.prec = 115
            l2, l3 = Decimal(2).ln(), Decimal(3).ln()
            for start, rows in [(cone.LOCAL, cone.LOCAL_ROWS), (cone.EXTERNAL, cone.LONG_ROWS)]:
                for up, low in rows:
                    k, runs = cone.run_gate(up, low, start)
                    self.assertEqual(k, up[0]+low[0]-1)
                    for pair in (up, low):
                        g = pair[0]*l2-pair[1]*l3
                        left, right = cone.gap(pair)
                        self.assertLess(left, g)
                        self.assertLess(g, right)
                    self.assertEqual(runs, int((start+1)*(up[0]*l2-up[1]*l3)))
        with self.assertRaises(ValueError):
            cone.run_gate((8, 5), (6, 4), 50)

    def test_crossing_cone(self):
        from scripts import crossing_cone as cone
        from fractions import Fraction as F
        # 直接在整数坐标盒内逐点查两个必要条件，包含两条边界之外的点。
        allowed = set()
        for a in range(-12, 16):
            for b in range(-20, 21):
                k, j = cone.combine(a, b)
                if not 0 < j < k < 114208327604:
                    continue
                lo, hi = cone.gap((k, j))
                if lo > 0 and 2*cone.EXTERNAL*hi < F(828325, 10**6)*(k-j):
                    allowed.add((k, j))
        pairs = cone.candidates()
        self.assertEqual(len(pairs), 30)
        self.assertEqual(allowed, set(pairs))
        self.assertEqual(min(pairs), (10439860591, 6586818670))
        self.assertEqual(sum(fine > crude for _, crude, fine in map(cone.constraints, pairs)), 12)
        self.assertEqual(cone.constraints((96479300907, 60871661546)),
                         (28664455894400664692, 14405498286, 33388154832))
        with self.assertRaises(ValueError):
            cone.constraints(cone.combine(11, -1))

    def test_open_crossing_weights(self):
        from fractions import Fraction as F
        from scripts.rotation_envelope import envelope
        # 真轨道中的首次下穿通常已下降；前缀包络仍适用于末项之外的所有样本。
        price, length = F(59, 100), 5
        score, _ = valleys.penalized(length, price)
        for start in range(3, 3000, 2):
            x, power, runs, prior = start, 1, 0, False
            samples = []
            for i in range(1, 501):
                odd = x % 2 == 1
                if odd:
                    runs += not prior
                    power *= 3
                    x = 3*x+1
                x //= 2
                prior = odd
                if power < 1 << i:
                    break
                if not odd:
                    samples.append(x)
            else:
                self.fail(start)
            if not samples:
                continue
            self.assertEqual(runs, 1+sum(y % 2 for y in samples))
            q = F(2*start+2, 2*start+1)
            blocks, rem = divmod(len(samples), length)
            mass = sum(F(start+1, y+1) for y in samples)
            self.assertLessEqual(mass, blocks*length*q**(length-1)*envelope(length)+rem)
            self.assertLessEqual(mass, q**(length-1)*(blocks*(score+price)+runs*price)+rem)

    def test_initial_intervals(self):
        for limit in (2, 3, 4, 5, 7, 27, 100, 65537):
            expected = 0
            for x in range(2, limit+1):
                y = x
                for i in range(1, 401):
                    y = (3*y+1)//2 if y % 2 else y//2
                    if y < x:
                        expected = max(expected, i)
                        break
                else:
                    self.fail(f'未决起点 {x}')
            report = crossing.scan(limit, 400)
            self.assertEqual((report.covered, report.longest), (limit-1, expected))
        for limit in (3, 10):
            with self.assertRaises(ArithmeticError):
                crossing.scan(limit, 1)
        with self.assertRaises(ValueError):
            crossing.certify(2)

    def test_horizon(self):
        horizon, cap, report = crossing.certify(47467)
        self.assertEqual((horizon, cap), (75234, 206178386))
        self.assertEqual((report.covered, report.longest), (cap-1, 376))
        self.assertEqual(atlas.sharp_bound(47468), 1044289613)
        x = y = 63728127
        for i in range(1, 377):
            y = (3*y+1)//2 if y % 2 else y//2
            self.assertEqual(y < x, i == 376)
        self.assertEqual(y, 49521089)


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
        self.assertTrue({27117, 18413, 1005, 31725, 27629, 141, 42333} <= set(atlas.residues(8)))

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

    def test_maximum_offset(self):
        # 给每个奇偶词一条真实轨道，从正代表中枚举，不用最晚位置公式。
        maxima = [{}, {}]
        for start in range(1, 2**16 + 1):
            y, power, odds = start, 1, 0
            for i in range(1, 17):
                if y % 2:
                    y = 3*y + 1
                    power *= 3
                    odds += 1
                y //= 2
                if power < 2**i:
                    offset = (2**i)*y - power*start
                    for paired in (False, True):
                        if not paired or start % 64 == 15:
                            m = maxima[paired]
                            m[odds] = max(m.get(odds, 0), offset)
                    break
        for paired in (False, True):
            bound = 0
            for j in range(4 if paired else 1, 11):
                b = maxima[paired][j]
                expected = sum(3**(j-1-k) * (1 << (k if paired and k < 4 else
                               (3**k).bit_length()-1)) for k in range(j))
                self.assertEqual(b, expected)
                bound = max(bound, b // ((1 << (3**j).bit_length()) - 3**j))
                self.assertEqual(atlas.sharp_bound(j, paired=paired), bound)

    def test_endpoint_obstruction(self):
        # 正向构造 d 步取整像，和逐层倒退的判决比较。
        for n, minimum in enumerate([76, 695, 248, 167, 1663, 3187,
                                     3947, 1144, 27406, 17197], 1):
            s, h, period = atlas.target(n)
            charts = atlas.endpoint_charts(n)
            self.assertEqual(len(charts), atlas.count_classes(n))
            self.assertEqual(min(c.base for c in charts), minimum)
            image = list(range(1, 2**s + 1))
            for _ in range(s):
                image = [(3*v+1)//2 for v in image]
            self.assertGreater(minimum, image[0])  # 排除 D_0…D_s
            index = {b % (3**s): j for j, b in enumerate(image, 1)}
            self.assertEqual(len(index), 2**s)
            candidates = []
            for c in charts:
                self.assertEqual((c.slope, c.modulus), (3**s, period))
                x = y = 16*c.residue-1
                self.assertEqual(drop(x, s+h), s+h)
                self.assertEqual(drop(24*c.residue-1, 8), 8)
                for _ in range(s+h):
                    y = 3*y+1 if y % 2 else y//2
                self.assertEqual(y, c.base)
                a = atlas.predecessor(y, s)
                if y % c.slope not in index:
                    self.assertIsNone(a)
                else:
                    u = index[y % c.slope]
                    self.assertEqual(a, u + ((y-image[u-1])//c.slope)*2**s)
                    candidates.append((c.residue, y, a))
            expected = [(123565, 1127258, 3861), (523149, 4772579, 16348)]
            self.assertEqual(sorted(candidates), expected if n == 10 else [])

    def test_endpoint_winners(self):
        self.assertEqual(atlas.endpoint_hits(10, 0), [])
        self.assertEqual(atlas.endpoint_hits(8, 4171), [])
        hits = atlas.endpoint_hits(10, 62653)
        self.assertEqual([(i, q % 524288) for i, q in hits],
                         [(18452, 123565), (62653, 523149)])
        # 独立沿 D 正向走；不从逆向候选出发，偶终点不对应末位获胜。
        bases = {c.base: c.residue for c in atlas.endpoint_charts(10)}
        self.assertTrue(all(0 < b < 3**14 for b in bases))
        direct = []
        d = 1
        for i in range(62654):
            t, b = divmod(d, 3**14)
            if b in bases:
                q = bases[b] + 524288*t
                self.assertEqual(drop(16*q-1, 37), 37)
                self.assertEqual(drop(24*q-1, 8), 8)
                x = 16*q - 1
                for _ in range(37):
                    x = 3*x+1 if x % 2 else x//2
                self.assertEqual(x, d)
                if d % 2:
                    direct.append((i, q))
                    m = (d-1)//2
                    self.assertEqual(winner(m), m-1)
            d = (3*d+1)//2
        self.assertEqual(direct, hits)

    def test_large_counts_and_small_exceptions(self):
        self.assertEqual(atlas.check_terras(1004), (330587, 164))
        self.assertEqual(atlas.count_classes(20), 8499580)
        self.assertEqual(atlas.check_terras(1004, sharp=True), (238670, 135))
        self.assertEqual(atlas.sharp_bound(1635), 238670)
        self.assertEqual(atlas.sharp_bound(1636), 420841)
        self.assertEqual(atlas.check_terras(2000, sharp=True), (420841, 173))
        self.assertEqual(atlas.sharp_bound(1004, paired=True), 238418)
        self.assertEqual((atlas.terras_bound(1004)+1)//16, 20661)
        self.assertEqual(atlas.correction_bound(1000), 14901)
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
