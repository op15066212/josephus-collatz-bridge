"""Finite checks for M04-FOREST, M04-PEAK and M28-JOINT, M39 periodic costs and M49-SEAT-58. Run without -O."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

WEIGHTS = {1: 2304, 2: 3492, 4: 1740, 5: 1516, 7: 1000, 8: 2637}
SCALE = 10**12


def lower(x):
    """Round x^(3/5) down by integer comparison."""
    target = x**3 * SCALE**5
    lo, hi = 0, 1
    while hi**5 <= target:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**5 <= target:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, SCALE)


def edges(v):
    for a in range(1, 17):
        u, rem = divmod((v << a) - 1, 3)
        if not rem and u % 3:
            yield a, u


def odd_step(x):
    y = 3*x + 1
    return y // (y & -y)


def check_root_boundary():
    def classify(route, cap, blocked):
        # Candidate 5 enters 1. A point already on the route is never extra.
        return {r: "cut" if r in blocked else "inside"
                for r in (5,) if r not in route and odd_step(r) in route and r <= cap}

    assert odd_step(5) == odd_step(1) == 1
    assert classify({5, 1}, 5, set()) == {}
    assert classify({1}, 4, set()) == {}
    assert classify({1}, 5, {5}) == {5: "cut"}
    assert classify({1}, 5, set()) == {5: "inside"}


def fork_tree(v, limit=None):
    tree, todo = {}, [v]
    while todo:
        x = todo.pop()
        if x in tree:
            return None
        children = []
        a = 1
        while x << a <= 3*v+1 and (limit is None or a <= limit):
            u, rem = divmod((x << a)-1, 3)
            if not rem:
                assert odd_step(u) == x
                children.append(u)
            a += 1
        tree[x] = children
        todo.extend(children)
    return tree


def check_injection(tree):
    deleted = {x for x in tree if x % 3 == 0}
    assert all(not tree[x] for x in deleted)
    used = set()
    full = pruned = single = 0
    for children in tree.values():
        full += max(len(children)-1, 0)
        single += len(children) == 1 and children[0] in deleted
        keep = [i for i, x in enumerate(children) if x not in deleted]
        pruned += max(len(keep)-1, 0)
        for i, j in zip(keep, keep[1:]):
            if j == i+2:
                leaf = children[i+1]
            else:
                assert j == i+1
                u, w = children[i], children[j]
                assert w == 4*u+1
                z, t = tree[u][0], tree[w][0]
                while z not in deleted and t not in deleted:
                    assert t == 2*z+1 and tree[z][0] < z
                    z, t = tree[z][0], tree[t][0]
                assert t == 2*z+1
                leaf = z if z in deleted else t
            assert leaf in deleted and leaf not in used
            used.add(leaf)
    assert len(used) == pruned <= len(deleted)
    assert full == pruned + len(deleted) - single
    assert full + single <= 2*len(deleted)
    return full, pruned, len(deleted)


def check_short_pairs(tree):
    # Each retained split with exactly two close tips requires an extra deletion.
    profile = {}
    for x in reversed(tree):
        if x % 3 == 0:
            profile[x] = (0, 1, 0, 0, 0)
            continue
        children = [profile[y] for y in tree[x]]
        live = [row for row in children if row[0]]
        tips = sum(row[0] for row in live) or 1
        lost = sum(row[1] for row in children)
        lo = min((row[2]+1 for row in live), default=0)
        hi = max((row[3]+1 for row in live), default=0)
        close = len(live) == 2 and tips == 2 and hi-lo < 2
        extra = sum(row[4] for row in live) + int(close)
        assert lost >= tips-1+extra
        if close:
            first = tree[x][0]
            assert first % 3 != 2 and lost >= 2 + int(first % 3 == 0)
        profile[x] = (tips, lost, lo, hi, extra)
    return profile[next(iter(tree))]


def check_forks():
    assert odd_step(233) == 175
    example = fork_tree(233)
    assert set(example) == first_hit_starts(233, 175)
    assert len(example) == 26 and check_short_pairs(example) == (3, 5, 12, 14, 0)
    depths = {233: 0}
    for x, children in example.items():
        for child in children:
            depths[child] = depths[x] + 1
    assert depths[97] == depths[193] == 14 and depths[221] == 12
    assert 3**12 > 2**19 and 2**71 > 3*2**69
    assert 31*137500000000//12 + 1 == 355208333334
    short_count = 0
    v, r, period = 89849, 67387, 118098
    tree = fork_tree(v)
    assert odd_step(v) == r and check_injection(tree) == (2, 1, 1)
    assert {x for x in tree if x % 3 == 0} == {21033}
    starts = first_hit_starts(v, r)
    assert starts == set(tree) and len(starts) == 13
    check_affine_tree(v, tree, period)
    # Same local shape need not give a peak that reaches a smaller target.
    assert check_injection(fork_tree(4967)) == (2, 1, 1)
    assert odd_step(4967) == 7451
    for cap in (2, 3, 4, 16, None):
        for peak in range(5, 50001, 2):
            if peak % 3 == 0:
                continue
            nodes = fork_tree(peak, cap)
            if nodes is None:
                continue
            pairs, _, _ = check_injection(nodes)
            if cap is None:
                short_count += check_short_pairs(nodes)[4]
            if cap is None or cap >= 4:
                assert sum(x % 3 != 0 and 16*x <= 3*peak+1 for x in nodes) <= pairs
    assert short_count > 0


def check_forest():
    floor = Fraction(31452, 10)
    assert floor < 1152 * lower(Fraction(16, 3))
    exceptional = []
    for v in range(1, 54, 2):
        if not v % 3:
            continue
        weight = WEIGHTS[v % 9]
        slopes = []
        for a, u in edges(v):
            if a >= 2 and sum(slopes) < weight:
                t = lower(Fraction(2**a, 3)) + Fraction(1, SCALE)
                deficit = weight * t - sum(max(floor, s*t) for s in slopes)
                if deficit >= floor:
                    exceptional.append((v % 27, a, len(slopes), weight))
            slopes.append(WEIGHTS[u % 9] * lower(Fraction(3, 2**a)))
        assert sum(slopes) >= weight
    assert exceptional == [(19, 4, 1, 2304)]
    for v in (73, 127, 54000019):
        cap = (16*v - 1)//3 - 1
        [child] = [u for _, u in edges(v) if u <= cap]
        assert child % 9 == 7 and all(u > cap for _, u in edges(child))
    assert 2304 * lower(Fraction(cap, v)) > 2*3145
    for j in range(8):
        for digits in (1, 2, 3):
            todo = [3]
            count = 0
            while todo:
                x = todo.pop()
                if x + 1 <= 4 * 3**j:
                    count += 1
                    todo.extend(3*x + i for i in range(digits))
            assert count == sum(digits**k for k in range(j+1))


def first_hit_starts(v, r):
    starts = set()
    for x in range(1, v+1, 2):
        y, visited = x, set()
        while y != r and y <= v and y not in visited:
            visited.add(y)
            y = odd_step(y)
        if y == r and v in visited:
            starts.add(x)
    return starts


def check_affine_tree(v, tree, period):
    # Check every coefficient of the affine family, not just sample heights.
    assert period == 2*3**10
    todo = [(v, period)]
    while todo:
        x, slope = todo.pop()
        assert slope % 3 == 0
        if not x % 3:
            continue
        a = 1 if x % 3 == 2 else 2
        for child in tree[x]:
            assert (x << a) == 3*child + 1 and slope << a <= 3*period
            todo.append((child, (slope << a)//3))
            a += 2
        assert x << a > 3*v+1 and slope << a > 3*period


def depth_profile(v, cap):
    """Discard a tree as soon as it cannot have 14 retained points at depth <= cap."""
    todo = [(v, 0)]
    kept = lost = depth = 0
    while todo:
        x, i = todo.pop()
        if not x % 3:
            lost += 1
            continue
        kept += 1
        if kept > 14 or i > cap:
            return None
        depth = max(depth, i)
        t = x * (2 if x % 3 == 2 else 4)
        while t <= 3*v + 1:
            todo.append(((t-1)//3, i+1))
            t *= 4
    return (depth, lost) if kept == 14 else None


def check_depth_loss():
    threshold = ((3**9+1)*3**9 + 511)//512
    assert threshold == 756720
    assert (2**21 - 3**13)*threshold > 200*2**21 and 3**13 < 200*2**13
    assert 4*2**20 < 3**14
    q = 3**10
    large = {}
    for c in range(1, q):
        if c % 3:
            v = c + (14 if c % 2 else 15)*q
            assert v >= threshold and v % 2
            pair = depth_profile(v, 8)
            if pair:
                large[c] = pair
    assert large == {26486: (8, 6)}
    small = Counter()
    for v in range(3, threshold, 2):
        if v % 3:
            pair = depth_profile(v, 13)
            if pair:
                small[pair] += 1
    assert sum(small.values()) == 249
    assert all(d >= 8 and loss >= 1 and (d != 8 or loss == 6) for d, loss in small)
    for peak, target, pair in [(78893, 29585, (9, 1)), (203633, 152725, (8, 6))]:
        assert odd_step(peak) == target and depth_profile(peak, 13) == pair
        tree = fork_tree(peak)
        assert len(tree) == 14 + pair[1]
        check_affine_tree(peak, tree, 2*q)
        check_injection(tree)
        assert first_hit_starts(peak, target) == set(tree)


def peak_class(m, end):
    residue, modulus = end, 9
    power = 3**(m-1)
    for _ in range(m-1):
        a = power.bit_length() - (power//3).bit_length()
        assert a in (1, 2)
        modulus *= 3
        residue = (3*residue + 1) * pow(2**a, -1, modulus) % modulus
        power //= 3
    assert residue % 3 and modulus == 3**(m+1)
    return residue, modulus


def tree_counts(v):
    # Enumerate all actual children, without imposing a short-edge cutoff.
    seen, todo = set(), [v]
    while todo:
        x = todo.pop()
        assert x not in seen
        seen.add(x)
        t = 2*x
        while t <= 3*v+1:
            u, rem = divmod(t-1, 3)
            if not rem:
                todo.append(u)
            t *= 2
    return sum(x % 3 != 0 for x in seen), len(seen)


def check_peaks():
    for m in [*range(1, 301), 512, 1000]:
        for end in (5, 7):
            c, q = peak_class(m, end)
            v = c + q * (4*m//q + 1)
            if v % 2 == 0:
                v += q
            units, total = tree_counts(v)
            assert units == m and (end != 5 or total == m+1)
    for r, m in product((1, 5, 7, 13, 17, 53, 85), range(1, 9)):
        c, q = peak_class(m, 5)
        a = 1
        while (r << a) <= 3*max(r, 4*m)+1:
            a += 1
        t = (r << a) % (3*q)
        for j in range(a, a+2*q):
            if t == 3*c+1:
                v = ((r << j)-1)//3
                assert tree_counts(v) == (m, m+1)
                break
            t = (2*t) % (3*q)
        else:
            raise AssertionError((r, m))
    # Independent forward scan to the first hit of 5.
    units = Counter()
    small = set()
    for x in range(1, 100001, 2):
        v, seen = x, set()
        while v != 5 and v <= 100000 and v not in seen:
            seen.add(v)
            v = 3*v+1
            while v % 2 == 0:
                v //= 2
        if v == 5 and seen:
            peak = max(seen)
            if x % 3:
                units[peak] += 1
            if peak == 17:
                small.add(x)
    assert small == {7, 9, 11, 17} and units[83501] == 297


def check_conditional_futures():
    # Count actual continuations and compare with arithmetic classes.
    winners = [0, 0]
    def future(x, length):
        bits = []
        for _ in range(length):
            bits.append(x % 2)
            x = (3*x+1)//2 if x % 2 else x//2
        return tuple(bits)

    for seed in (27, 73, 97, 207, 323, 615, 703, 871):
        x, seen, tape, ends = seed, set(), [], []
        while x not in seen:
            seen.add(x)
            a = 0
            while x % 2:
                a += 1
                x = (3*x+1)//2
            x //= 2
            while len(winners) <= x:
                winners.append((winners[-1]+3) % len(winners))
            tape.append((int(3*winners[x] < x), a))
            ends.append(x)
        for k in range(1, 5):
            groups = defaultdict(list)
            for i in range(k, len(tape)+1):
                groups[tuple(tape[i-k:i])].append(ends[i-1])
            for key, ys in groups.items():
                if len(ys) < 2:
                    continue
                scale = 3**sum(a for _, a in key)
                assert all((y-ys[0]) % scale == 0 for y in ys)
                for h in range(1, 10):
                    expected = len({future(y, h) for y in ys})
                    assert expected == len({((y-ys[0])//scale) % (1 << h) for y in ys})
                    if scale > 1:
                        ranks = [y-y//3 for y in ys]
                        assert all(r+(r-1)//2 == y for r, y in zip(ranks, ys))
                        assert expected == len({((r-ranks[0])//(2*scale//3)) % (1 << h)
                                                for r in ranks})
            if seed == 27 and k == 1:
                ys = groups[((0, 1),)]
                assert ys == [91, 334, 433, 325, 46]
                assert [y & 37 for y in ys] == [1, 4, 33, 5, 36]
                assert 334 % 32 == 46 % 32 and 334 % 64 != 46 % 64
                states = []
                y = ys[0]
                while y not in states:
                    states.append(y)
                    y = (3*y+1)//2 if y % 2 else y//2
                assert set(ys) <= set(states) and len(states) == 60
                assert states[-2:] == [2, 1] and y == 2
                assert states[:3] == [91, 137, 206]
                assert [z & 37 for z in states[:3]] == [1, 1, 4]
                assert len({future(z, 16) for z in states}) == 60
                assert [len({future(y, h) for y in ys}) for h in range(1, 7)] == [2, 3, 4, 4, 4, 5]


def check_periodic_cost():
    """Count distinct start phases and test the last endpoint without padding."""
    def root(word):
        a, c, d = 1, 0, 1
        for bit in word:
            if bit == '1':
                a, c = 3*a, 3*c+d
            d *= 2
        assert a > d
        return Fraction(-c, a-d)

    def depth(x, u):
        v = x*u.denominator-u.numerator
        return (v & -v).bit_length()-1

    def block(s):
        return '0'+'110'*s

    for r in range(1, 6):
        sets = [set(), set(), set()]
        for seq in product((6, 7), repeat=r):
            word = ''.join(map(block, seq))
            for j in range(len(word)):
                u = root(word[j:]+word[:j])
                sets[2].add(u)
                if word[j-1] == '0':
                    sets[1].add(u)
                if j == 0:
                    sets[0].add(u)
        assert list(map(len, sets)) == [2**r, 15*2**(r-1), 41*2**(r-1)]

    words = [block(s) for s in range(6, 13)]
    roots = [root(w) for w in words]
    assert len(set(roots)) == len(words)
    # The endpoint can enter a different block. Test the low-bit label.
    length = 1+max(depth(0, u-v) for i, u in enumerate(roots) for v in roots[:i])
    for w, u in zip(words, roots):
        for n in (1, 2, 5):
            t = n*len(w)
            m = 1 << t
            first = u.numerator*pow(u.denominator, -1, m) % m
            for k in (1, 2, 7):
                x = first+k*m
                y = x
                for bit in w*n:
                    assert y % 2 == int(bit)
                    y = (3*y+1)//2 if y % 2 else y//2
                assert y > x and depth(x, u) == t+depth(y, u)
                if (x-y) % (1 << length) == 0:
                    assert sum(depth(x, v)-depth(y, v) for v in roots) == t

    x = 5182050827905794038
    y = x
    for bit in words[0]:
        assert y % 2 == int(bit)
        y = (3*y+1)//2 if y % 2 else y//2
    assert y == 5252750919405142006
    assert depth(0, roots[0]-roots[1]) == 19
    assert [depth(x, v) for v in roots[:2]] == [38, 19]
    assert [depth(y, v) for v in roots[:2]] == [19, 44]
    assert (x-y) % (1 << 20)

    def replay(x, bits):
        for bit in bits:
            if x % 2 != int(bit):
                return None
            x = (3*x+1)//2 if x % 2 else x//2
        return x

    def outgoing(x, family):
        hits = []
        for unit, bits in family.items():
            end = replay(x, bits)
            if end and end % 2 == 0:
                hits.append((unit, end))
        assert len(hits) <= 1
        return hits[0] if hits else (None, None)

    def predecessor(z, family):
        x = z
        units = []
        for _ in range(len(next(iter(family)))):
            q, s = x+5, 0
            while q % 9 == 0:
                q //= 9
                s += 1
            if q % 3 == 0 or not s:
                return None
            x = 2*(8**s*q-5)
            if x <= 0 or x % 3 != 1:
                return None
            units.append(s)
        unit = tuple(reversed(units))
        if unit in family and replay(x, family[unit]) == z:
            return x
        return None

    def color(x, family):
        if x % 2:
            return 0
        if x % 3 != 1:
            name, end = outgoing(x, family)
            if end is None:
                return 0
            return color(end, family) ^ int(name != outgoing(end, family)[0])
        bit = 0
        while True:
            prev = predecessor(x, family)
            if prev is None:
                return bit
            assert prev < x
            bit ^= int(outgoing(prev, family)[0] != outgoing(x, family)[0])
            x = prev

    families: list[tuple[list[tuple[int, ...]], int]] = [([(s,) for s in range(6, 10)], 26)]
    for r in (1, 2, 3):
        families.append((list(product((6, 7), repeat=r)), 22*r-2))
    for choices, bits_needed in families:
        family = {u: ''.join(block(s) for s in u) for u in choices}
        anchors = [root(w) for w in family.values()]
        assert 1+max(depth(0, u-v) for u in anchors for v in anchors if u != v) == bits_needed
        for u, v in product(choices, repeat=2):
            bits = family[u]*2+family[v]*6
            start = 0
            a = 1
            z = 0
            for i, bit in enumerate(bits):
                if z % 2 != int(bit):
                    start += 1 << i
                    z += a
                if z % 2:
                    a *= 3
                z = (3*z+1)//2 if z % 2 else z//2
            mid = replay(start, family[u])
            end = replay(mid, family[u])
            assert mid and end and predecessor(end, family) == mid
            assert color(start, family) == color(mid, family)
            assert (color(start, family) != color(end, family)) == (u != v)
            delta = sum(depth(start, t)-depth(end, t) for t in anchors)
            if u == v:
                assert delta == 2*len(family[u])
            else:
                assert delta < 0
                assert depth(start, Fraction(end)) == depth(0, root(family[u])-root(family[v]))

    # Read one parity bit at a time. Even k needs one extra state.
    for r in (1, 2, 3, 6, 12):
        for n in range(1, 9):
            k = next(i for i in range(n+1, n*r+2) if i//gcd(i, r) > n)
            size = k if k % 2 else k+1
            for start in range(size):
                for s in (6, 7, 8, 9):
                    state = start
                    for bit in block(s):
                        if bit == '0':
                            state = (state-1) % k
                        else:
                            state = (state+(size+1)//2) % size
                    assert state == (start-1) % k
                assert all((start-j*r) % k != start for j in range(1, n+1))

    # Enumerate every pair of bit transitions, including non-permutations.
    for size in range(1, 4):
        cycles = set()
        maps = list(product(range(size), repeat=size))
        for pair in product(maps, repeat=2):
            for start in range(size):
                state = start
                seen = []
                while state not in seen:
                    seen.append(state)
                    for bit in block(7):
                        state = pair[int(bit)][state]
                cycles.add(len(seen)-seen.index(state))
        assert cycles == set(range(1, size+size % 2))

    # Output colors are distinct from internal states.
    def least_cycle(r, n, colors):
        for d in range(1, (n+1)*r+1):
            g = d//gcd(d, r)
            if g <= colors*(g//(n+1)):
                return d
        return None

    for r in (1, 2, 3, 6, 9, 12, 27):
        for n in range(1, 8):
            assert least_cycle(r, n, n) is None
            for colors in range(n+1, n+5):
                d = least_cycle(r, n, colors)
                assert d is not None
                g = d//gcd(d, r)
                quota = g//(n+1)
                paint = {}
                for start in range(gcd(d, r)):
                    for j in range(g):
                        paint[(start-j*r) % d] = (j*quota % g)//quota
                assert len(paint) == d and max(paint.values()) < colors
                if d % 2 == 0:
                    paint[d] = paint[0]
                assert all(c != paint[(i-j*r) % d] for i, c in paint.items()
                           for j in range(1, n+1))
    for r in (3, 9, 27):
        assert least_cycle(r, 2, 3) == 3*r
        assert least_cycle(r, 2, 4) == 4

    # One integer rules out all initial states of this three-color machine.
    # It uses the five-state bit transitions for k=4, r=3, n=2.
    unit, switch = block(7)*3, block(6)*3
    paint3 = (0, 1, 2, 0, 0)
    def advance(state, bits):
        for bit in bits:
            state = (state-1) % 4 if bit == '0' else (state+3) % 5
        return state

    tape = ''
    conflicts = []
    for first in range(5):
        state = advance(first, tape)
        history = [(len(tape), paint3[state])]
        for _ in range(6):
            tape += unit
            state = advance(state, unit)
            matches = [i for i, c in history[-2:] if c == paint3[state]]
            if matches:
                conflicts.append((first, matches[-1], len(tape)))
                tape += switch*12
                break
            history.append((len(tape), paint3[state]))
    assert len(conflicts) == 5
    anchors = [root(''.join(block(s) for s in seq)) for seq in product((6, 7), repeat=3)]
    u = root(tape)
    modulus = 1 << len(tape)
    seed = modulus + (u.numerator*pow(u.denominator, -1, modulus)) % modulus
    assert replay(seed, tape) is not None
    for first, i, j in conflicts:
        assert tape[i:j] in (unit, unit*2)
        assert paint3[advance(first, tape[:i])] == paint3[advance(first, tape[:j])]
        left, right = replay(seed, tape[:i]), replay(seed, tape[:j])
        assert left and right
        assert sum(depth(left, v)-depth(right, v) for v in anchors) < 0

    # Same past is an acceptance condition, never an input to the updater.
    base = Fraction(3, 2)

    def normalize(z):
        while z < 1:
            z *= base
        while z >= base:
            z /= base
        return z

    cuts = [normalize(Fraction(8, 9)**j) for j in range(38)]
    assert max(37*z/(z-1) for z in cuts[1:]) < 3247
    assert 524279*Fraction(8, 9)**30-1 > 15000
    for period, history, gap in [(8, 2, Fraction(32, 27)), (8, 3, Fraction(9, 8)),
                                 (7, 29, Fraction(2**46, 3**29)),
                                 (7, 30, Fraction(531441, 524288))]:
        endpoints = sorted(cuts[:history+1]+[base])
        assert max(b/a for a, b in zip(endpoints, endpoints[1:])) == gap
        shift = normalize(Fraction(9, 8)**period)
        assert shift**2 < base
        assert (gap > shift) == (history in (2, 29))
        assert (gap == shift) == (history == 30)

    # The acceptance test compares matching histories at arbitrary distances.
    turn = Fraction(9, 8)
    assert base**290 < turn**1000 < base**291
    phases = [Fraction(1)]
    for _ in range(511):
        phases.append(normalize(phases[-1]*turn**2))
    ordered = sorted(phases+[base])
    assert max(v/u for u, v in zip(ordered, ordered[1:]))**256 < base
    assert 3*(8*3+5)*10000 < 2**(19*3-30)
    for history, q, states in [(2, 2, 17), (3, 3, 69), (4, 3, 69), (5, 3, 69)]:
        endpoints = sorted(cuts[:history+1]+[base])
        gap = max(v/u for u, v in zip(endpoints, endpoints[1:]))
        assert gap == (Fraction(32, 27) if q == 2 else turn)
        assert gap**q < base < gap**(q+1)
        for period in (7, 8):
            for multiple in range(1, q):
                shift = normalize(turn**(period*multiple*states))
                assert min(shift, base/shift)**1000 > gap**1000*base

    def reset(y):
        d = 1
        while d <= 2*y:
            d = (3*d+1)//2
        return int(8*y < 3*d)

    pair_roots = [root(block(s)) for s in (6, 7)]
    for s, copies, history, high, expected in [(6, 6, 29, 22, (57, 107)),
                                                (7, 2, 2, 2, (60, 96))]:
        bits = block(s)*copies+block(13-s)*4
        u = root(bits)
        modulus = 1 << len(bits)
        x = high*modulus+(u.numerator*pow(u.denominator, -1, modulus)) % modulus
        records, ends = [], []
        count = 0
        for bit in bits:
            assert x > 1 and x % 2 == int(bit)
            if x % 2:
                x = (3*x+1)//2
                count += 1
            else:
                x //= 2
                records.append((reset(x), count))
                ends.append(x)
                count = 0
        j = copies*(s+1)
        i = j-s-1
        assert records[i-history:i] == records[j-history:j]
        assert records[i-history-1:i] != records[j-history-1:j]
        assert tuple(sum(depth(ends[h-1], v) for v in pair_roots)
                     for h in (i, j)) == expected

    # Two different block cycles share the same counter. No boundary input.
    def check_shared_counter(d6, d7):
        m = max(d6, d7) | 1
        # Counter 0..m-1, A0..A7, C0..C7 in that order.
        zero = [m, *range(m-1), *([0]*6), d6-2, d7-2, 0, *range(m+1, m+8)]
        one = [(i+(m+1)//2) % m for i in range(m)]
        one.extend([*range(m+8, m+16), *range(m+9, m+16), m+8])
        assert len(zero) == len(one) == m+16
        for s, d in ((6, d6), (7, d7)):
            jump = list(range(m+16))
            for bit in block(s):
                update = zero if bit == '0' else one
                jump = [update[i] for i in jump]
            ring = [0, m+s, *range(d-2, 0, -1)]
            assert len(ring) == d
            assert [jump[i] for i in ring] == ring[1:]+ring[:1]
            # C states leave in one block, A states then enter the counter.
            for start in range(m+16):
                i = start
                for _ in range(m+2):
                    i = jump[i]
                assert i in ring
        return m+16

    for d6, d7 in product(range(2, 12), repeat=2):
        check_shared_counter(d6, d7)
    assert check_shared_counter(334, 336) == 353
    lo, hi = Fraction(5415, 18641), Fraction(2651, 9126)
    assert base**lo.numerator < turn**lo.denominator
    assert base**hi.numerator > turn**hi.denominator
    endpoints = sorted(cuts[:7]+[base])
    assert max(v/u for u, v in zip(endpoints, endpoints[1:])) == turn**4/base
    assert Fraction(16, 100) < 4*lo-1 < 4*hi-1 < Fraction(162, 1000)
    for p, d in ((7, 334), (8, 336)):
        for t in range(1, 6):
            a = p*d*t
            floor = a*lo//1
            assert min(a*lo-floor, floor+1-a*hi) > Fraction(1625, 10000)
    for a in (8*334*5, 8*335*2):
        nearest = round(a*lo)
        assert max(abs(a*z-nearest) for z in (lo, hi)) < 4*lo-1

    # All lengths: the forced periodic past makes the entire segment high.
    upper = Fraction(8066, 27767)
    assert base**upper.numerator > turn**upper.denominator
    assert upper.numerator*lo.denominator-lo.numerator*upper.denominator == 1
    assert lo > Fraction(29, 100)
    for s in (6, 7):
        length = 3*s+1
        assert 0 < 9**s-(1 << length) < 1 << 20
        assert (1 << length)*9**s < 1 << 45
        assert length*(38//(s+1)) >= 88
        assert 7*length >= 19*(s+1)
    assert 3*20000*upper.denominator < 1 << 66
    assert 3*20000 > 700*(44+15) and 20000 < 1 << 15

    num, den = lo.numerator+upper.numerator, lo.denominator+upper.denominator
    assert 2*max(9125, 8*2003) < den
    for k, expected_gap in ((9124, 12), (9125, 7)):
        ticks = sorted((-i*num) % den for i in range(k+1))+[den]
        widest = max(y-x for x, y in zip(ticks, ticks[1:]))
        assert widest == expected_gap
        distances = {(p, j): min(p*j*num % den, -p*j*num % den)
                     for p in (7, 8) for j in range(1, 2004)}
        assert min(distances.values()) == 8
        assert {key for key, v in distances.items() if v < widest} == (
            {(8, 1238)} if k == 9124 else set())
    assert 1238 % 2 == 0 and 1238 % 3 != 0

    # Equal history/distance ratios do not imply equal memory costs.
    for n, expected in ((23, {7: [], 8: []}),
                        (849, {7: [389, 748, 778], 8: [389, 460, 778, 849]})):
        assert 16*n < den
        ticks = sorted((-i*num) % den for i in range(4*n+1))+[den]
        widest = max(y-x for x, y in zip(ticks, ticks[1:]))
        for p in (7, 8):
            hit_list = [j for j in range(1, n+1)
                        if min(p*j*num % den, -p*j*num % den) < widest]
            assert hit_list == expected[p]
            assert all(j % 7 for j in hit_list)
        if n == 849:
            assert all(any(j % d == 0 for j in expected[8]) for d in range(1, 6))
            assert all(j % 6 for j in expected[8])

    # First non-decrease for k=9124, n=2003. The mediant orders cuts;
    # use actual rational powers, not the mediant, for the height test.
    history, separation = 9124, 8*1238
    ordered_cuts = sorted(((-i*num) % den, i) for i in range(history+1))
    ordered_cuts.append((den, 0))
    delta = separation*num % den
    assert delta == 8
    assert [(i, j) for (x, i), (y, j) in zip(ordered_cuts, ordered_cuts[1:])
            if y-x > delta] == [(388, 8736)]

    def cut_power(i):
        ceiling = (i*num+den-1)//den
        return base**ceiling / turn**i

    scale = 10**12
    low, high = 1124950890197, 1124991826979
    assert int(scale*cut_power(388)) == low
    assert int(scale*cut_power(8736+separation)) == high
    past = '110'*4+block(7)*1140
    bridge = block(7)*1238
    need = len(bridge)+19
    tape = past+bridge+(block(6)*(1+need//19))[:need]
    assert len(tape) == 79583
    modulus = 1 << len(tape)
    u = root(tape)
    residue = u.numerator*pow(u.denominator, -1, modulus) % modulus
    assert residue.bit_length() == 79582
    stair = 1
    for i in range(6726):
        start = residue+i*modulus
        while stair <= 2*start:
            stair = (3*stair+1)//2
        phase = 3*start*scale//stair
        if i < 6725:
            assert phase < low-2 or phase > high+2
        else:
            assert phase == 1124975382605 and low+2 < phase < high-2

    first = residue+6725*modulus
    assert first.bit_length() == 79596 and first % 1000000007 == 910872943
    assert first % 3 == 2
    assert replay(first, tape) is not None
    after_drop = replay(first, '110'*4+'0')
    assert after_drop and after_drop < first
    left = replay(first, past)
    assert left and left.bit_length() == 79813
    right = replay(left, bridge)
    assert right and right.bit_length() == 80047
    assert sum(depth(left, v) for v in pair_roots) == 27274
    assert sum(depth(right, v) for v in pair_roots) == 27281
    assert (4*right).bit_length() == 80049
    assert turn**7*(15000+5)-5 < 3*15000+1

    # Two occurrences cannot overlap before this many complete groups.
    pattern = [len(run) for run in tape.split('0')[:-1]]
    assert pattern == [2]*4 + ([0]+[2]*7)*2378 + ([0]+[2]*6)*1434 + [0, 2, 2]
    borders = [0]*len(pattern)
    for i in range(1, len(pattern)):
        j = borders[i-1]
        while j and pattern[j] != pattern[i]:
            j = borders[j-1]
        borders[i] = j+int(pattern[j] == pattern[i])
    assert len(pattern) == 29069 and borders[-1] == 7
    assert 4+2378*8+1435*7 == 29073 < 36893
    low_r = Fraction(18896, 65049)
    high_r = Fraction(32377, 111457)
    assert high_r.numerator*low_r.denominator-low_r.numerator*high_r.denominator == 1
    near = Fraction(18896+4*32377, 65049+4*111457)
    assert low_r < near < high_r
    assert 9**near.denominator * 2**near.numerator > 8**near.denominator * 3**near.numerator
    assert 9**high_r.denominator * 2**high_r.numerator < 8**high_r.denominator * 3**high_r.numerator
    assert 4*(32377-111457*near) < 18641*near-5415
    assert 3*65436*111457 < 2**(79595-65436)
    num2, den2 = 51273, 176506
    assert Fraction(num2, den2) == Fraction(18896+32377, 65049+111457)
    width = 5302*den2-18252*num2
    returns = [j for j in range(len(pattern)-borders[-1], 46409)
               if min(j*num2 % den2, -j*num2 % den2) < width]
    assert returns == [36893, 37282, 46408]
    assert 2*37282+36893 == 111457
    assert 3*37282+2*46408+36893 == 241555
    assert 18641*2651-9126*5415 == 1

    # Return to the same winner band by balancing the unused groups.
    forced_groups = 4+2378*8+1435*7
    forced_odds = 8+2378*14+1435*12
    assert (forced_groups, forced_odds) == (29073, 50520)
    assert 2**(forced_groups+479) < base**forced_odds < 2**(forced_groups+480)
    clocks = {}
    for marker, distance, resets, twos in [('A', 36893, 10717, 4729),
                                           ('B', 37282, 10830, 5005),
                                           ('C', 46408, 13481, 11480)]:
        assert round(distance*near) == round(distance*high_r) == resets
        gap_size = distance-forced_groups
        assert 0 < twos < gap_size
        last = 0
        for i in range(1, gap_size+1):
            count = (i*twos+gap_size-1)//gap_size
            assert count-last in (0, 1)
            assert 0 <= count*gap_size-i*twos < gap_size
            last = count
        odd_count = forced_odds+gap_size+last
        assert odd_count+resets == 2*distance
        clocks[marker] = distance+odd_count
    assert sum(clocks[c] for c in 'BBA') == 301994
    assert sum(clocks[c] for c in 'BBCCBA') == 654496

    assert sum(2*d-r for d, r in [(37282, 10830)]*2+[(36893, 10717)]) == 190537
    assert 190537+2*46408-13481+2*46408-13481+2*37282-10830 == 412941
    assert 654496 < 2**20
    assert 17338+15*(3999+21) < 79595
    assert 301994*4000 > 17338+15*(4000+21)
    assert 2**4000 >= 2**3901*4000
    assert (2**4000-4000+1) > 2**3900*4001

    # Consecutive lifts of one word have exactly this spacing at its cut.
    for size in range(2, 11):
        for seed in range(1, (1 << size)+1):
            x, y, odd_power = seed, seed+(1 << size), 1
            for cut in range(size):
                assert y-x == odd_power << (size-cut)
                assert x % 2 == y % 2
                if x % 2:
                    odd_power *= 3
                    x, y = 3*x+1, 3*y+1
                x, y = x//2, y//2
            assert y-x == odd_power

    # Variable-length descriptions of all quota-preserving gap choices.
    costs = [comb(length, twos).bit_length() for length, twos in
             [(7820, 4729), (8209, 5005), (17335, 11480)]]
    assert costs == [7564, 7915, 15987]
    short_code = 1+costs[0]+2*costs[1]
    long_code = short_code+costs[1]+2*costs[2]
    assert (short_code, long_code) == (23395, 63284)
    assert 10*short_code < 301994 and 10*long_code < 654496
    assert 75000*4 < 301994 and 75000*7 < 654496
    assert (512+1).bit_length() == 10
    assert 512*(301994-3*100000) >= 10*100000
    assert 654496-6*100000 > 301994-3*100000
    # The most demanding endpoint of the elementary exponent comparison.
    assert 17339+15*(4000+21) < 20*4000
    assert 20 < 301994 and 20*4000+1 < 301994*4000//2
    assert 20*4000+7*75000 < (4000-1)*75000
    assert 8616 < 10*1000
    assert 3*8**4 == 12288 and 9**4 == 6561


def pooled_layers(length, jump=0):
    # Start in 90..120. Optionally change layer only at the middle step.
    assert jump in (-2, 0, 1) and (not jump or length % 2)
    middle = length//2
    stair = [1]
    for _ in range(121):
        stair.append((3*stair[-1]+1)//2)
    hits = []
    for layer in range(90, 121):
        low, high = (stair[layer-1]+1)//2, (stair[layer]-1)//2
        # y=(a*x+b)/d. Intersect all constraints in original x.
        stack = [(0, 1, 0, 1, low, high)]
        while stack:
            depth, a, b, d, left, right = stack.pop()
            if depth == length:
                x = left+((-b*pow(a, -1, d)-left) % d)
                while x <= right:
                    y = x
                    for i in range(length):
                        while y % 2:
                            y = (3*y+1)//2
                        y //= 2
                        idx = layer+(jump if i >= middle else 0)
                        assert stair[idx-1] <= 2*y < stair[idx]
                    hits.append((layer, x))
                    x += d
                continue
            target = layer+(jump if depth >= middle else 0)
            bottom, top = (stair[target-1]+1)//2, (stair[target]-1)//2
            change = jump if depth == middle else 0
            for odds in (1+change, 2+change):
                if odds < 0:
                    continue
                factor = 3**odds
                shift = factor-2**odds
                divisor = 2**(odds+1)
                aa, bb, dd = a*factor, b*factor+shift*d, d*divisor
                lo = max(left, -((bb-bottom*dd)//aa))
                hi = min(right, (top*dd-bb)//aa)
                if lo <= hi:
                    stack.append((depth+1, aa, bb, dd, lo, hi))
    return hits


def check_pooled_layers():
    assert pooled_layers(25) == [
        (115, 123287611935192050795), (117, 269086918837958450283),
        (118, 418435517114544876651), (119, 656108883022073155577),
        (120, 928315052526922951787)]
    assert not pooled_layers(26)
    for k, up, down in [(11, 93, 526), (12, 0, 15), (13, 0, 0)]:
        assert len(pooled_layers(2*k+1, 1)) == up
        assert len(pooled_layers(2*k+1, -2)) == down
    for seed in range(3, 4096, 2):
        u = seed
        while u % 2:
            u = (3*u+1)//2
        u //= 2
        if u % 2 == 0:
            source = (u-1)//3
            assert source % 2 and (3*source+1)//2 == u//2


def check_ordered_layers():
    """One run per constant layer, including the terminal point."""
    def tri(i):
        return i*(i+1)//2

    for start in (1, 6, 12):
        for steps in product((-2, -1, 0, 1, 3), repeat=6):
            height = start
            bill = start
            missed = crossed = inverted = 0
            drops = []
            for step in steps:
                if step > 0:
                    missed += sum(range(height+1, height+step))
                    crossed += step*sum(1+b for b in drops)
                if step < 0:
                    if step == -1:
                        inverted += drops.count(2)
                    drops.append(-step)
                height += step
                if height < 1:
                    break
                if step:
                    bill += height
            else:
                d, u = len(drops), drops.count(2)
                bound = (tri(height)-tri(start-1)+height*(2*d+u)
                         + d*d+2*d*u)
                assert bill+missed+crossed+inverted == bound
                # Local accounting includes both ends of a downward crossing.
                seen = Counter([start])
                balance = Counter()
                x = start
                for delta in steps:
                    y = x+delta
                    if x != y:
                        seen[y] += 1
                    if y < x:
                        balance.update(range(y, x+1))
                    elif y > x:
                        balance.subtract(range(x+1, y))
                    x = y
                balance.update(range(1, x+1))
                balance.subtract(range(1, start))
                assert balance == seen
                # The two subpaths count the level at the cut twice.
                levels = [start]
                for delta in steps:
                    levels.append(levels[-1]+delta)

                def weight(path):
                    return path[0]+sum(y for x, y in zip(path, path[1:]) if x != y)

                def capacity(lo, hi, count):
                    return tri(hi)-tri(lo-1)+3*count*(hi+count)

                for j, h in enumerate(levels):
                    left = sum(delta < 0 for delta in steps[:j])
                    right = d-left
                    rise = sum(max(0, delta) for delta in steps[j:])
                    assert height+2*right-h == rise+steps[j:].count(-1)
                    assert weight(levels[:j+1])+weight(levels[j:])-h == bill
                    split = capacity(start, h, left)+capacity(h, height, right)-h
                    assert split == capacity(start, height, d)-3*left*(height+2*right-h)
                    assert bill <= split

    stair = [1]
    while stair[-1] <= 2*10**12:
        stair.append((3*stair[-1]+1)//2)

    def level(x):
        return sum(v <= 2*x for v in stair)

    def group(x):
        while x % 2:
            x = (3*x+1)//2
        return x//2

    assert [group(x) for x in (63, 364, 182)] == [364, 182, 91]
    assert [level(x) for x in (63, 364, 182, 91)] == [11, 16, 14, 12]
    assert group(5) == 4 and group(4) == 2 and (4-1)//3 == 1
    hits = 0
    for seed in range(3, 4096, 2):
        values = [seed]
        for _ in range(30):
            x = values[-1]
            y = group(x)
            if y < seed or y in values:
                break
            if x % 2 == 0 and values[-2] % 2 and x < 3*seed+1:
                break
            if x < 3*seed+1 and level(x)-level(y) == 2:
                assert values[-2] == 2*x
                assert level(values[-2]) > level(x)
                hits += 1
            values.append(y)
    assert hits > 0


def check_first_crossing_loss():
    """Strict margins in §6.5, including the two-edges-per-run correction."""
    assert 2**1584 < 3**1000 < 2**1586
    for z in (Fraction(584, 1000), Fraction(586, 1000)):
        assert Fraction(215, 1000) < z*z/(1+z) < Fraction(217, 1000)
    bottom, top = Fraction(824, 1000), Fraction(163, 100)
    width = Fraction(177, 1000)
    loss = Fraction(1, 20)
    assert bottom*215 > width*1000
    assert top*217 < 2000*width
    assert Fraction(32, 100)**2/2 > loss
    cut = Fraction(37, 400)
    assert 3*cut*(2*(1-cut)-top) > loss
    assert (top-bottom-2*width)**2/4 > loss

    # First crossings. Compare the total weight of missing edges with
    # the sum of actual skipped heights and short-run deficits.
    for steps in product((-2, -1, 0, 1, 2, 3), repeat=5):
        levels = [3]
        for delta in steps:
            levels.append(levels[-1]+delta)
        if min(levels) < 1:
            continue
        skipped = sum(sum(range(a+1, b)) for a, b in zip(levels, levels[1:]))
        for k in (1, 2):
            lengths: list[list[int]] = []
            for h in levels:
                if lengths and lengths[-1][0] == h:
                    lengths[-1][1] += 1
                else:
                    lengths.append([h, 1])
            deficit = sum(max(0, h-size) for h, size in lengths if size <= k)
            missing = 0
            for edge in range(3, max(levels)):
                j = next(i for i, (h, _) in enumerate(lengths) if h > edge)
                if (lengths[j][0]-lengths[j-1][0] > 1 or
                        min(lengths[j-1][1], lengths[j][1]) <= k):
                    missing += edge-k
            assert missing <= 2*(skipped+deficit)


def check_threshold_pool():
    """Count threshold incidences directly on short paths, including skipped levels."""
    for steps in product((-2, -1, 0, 1, 3), repeat=5):
        path = [7]
        for delta in steps:
            path.append(path[-1]+delta)
        if min(path) < 1:
            continue
        runs: list[list[int]] = []
        for j, h in enumerate(path):
            if not runs or h != runs[-1][0]:
                runs.append([h, 0])
            runs[-1][1] += int(j < len(steps))
        s, e, peak = path[0], path[-1], max(path)
        skipped = sum(sum(range(a+1, b)) for a, b in zip(path, path[1:]))
        drops = [(a, a-b) for a, b in zip(path, path[1:]) if b < a]
        potential = e*(e+1)//2-s*(s-1)//2
        potential += sum((b+1)*a-b*(b+1)//2 for a, b in drops)
        assert potential == sum(h for h, _ in runs)+skipped
        for j, (h, _) in enumerate(reversed(drops), 1):
            assert h <= min(peak, e+2*j)

        # Use 1/5 and 2/9 in place of c. Sum over exact mesh cells.
        for p, q in ((1, 5), (2, 9)):
            missing = 0
            for cell in range(2*p*peak):
                for i in range(1, peak):
                    if not p*i <= cell < 2*p*i:
                        continue
                    k = cell//(2*q)
                    if i < s:
                        missing += 1
                        continue
                    j = next(j for j, (h, _) in enumerate(runs) if h > i)
                    if (runs[j][0]-runs[j-1][0] != 1 or
                            min(runs[j-1][1], runs[j][1]) <= k):
                        missing += 1
            deficit = sum(max(0, p*h-q*length) for h, length in runs)
            assert missing <= 4*(deficit+p*skipped)+p*s*(s-1)//2

    # A boundary touching two short runs still counts just once per threshold.
    for peak in range(1, 40):
        for d in range(1, 32):
            total = sum(min(peak, 2*j) for j in range(1, d+1))
            area = Fraction(4*d*d-max(0, 2*d-peak)**2, 4)
            assert area <= total <= area+peak
    for ratio in (Fraction(215, 1000), Fraction(217, 1000)):
        gamma = (1-2*ratio)/(8*(1+2*ratio))
        assert 1+4*gamma/3 > Fraction(60, 59)


def check_last_crossings():
    """Check the center bit and charge last descents on exact threshold cells."""
    for k in range(24):
        for a, b in ((13, 49), (34, 117)):
            words = {tuple(((x+(j+1)*a)//b - (x+j*a)//b)
                           for j in range(2*k+1)) for x in range(b)}
            assert len(words) == 2*k+2
            ones = sum(word[k] for word in words)
            assert ones == ((k+1)*a)//b - (-(k+1)*a)//b

    for steps in product((-2, -1, 0, 1, 3), repeat=5):
        levels = [7]
        for delta in steps:
            levels.append(levels[-1]+delta)
        if min(levels) < 1:
            continue
        runs: list[list[int]] = []
        for h in levels:
            if runs and runs[-1][0] == h:
                runs[-1][1] += 1
            else:
                runs.append([h, 1])
        peak, end = max(levels), levels[-1]
        split = next(j for j, (h, _) in enumerate(runs) if h == peak)
        for i in range(levels[0], peak):
            assert next(j for j, (h, _) in enumerate(runs) if h > i) <= split
        for p, q in ((1, 5), (2, 9)):
            # Cell width 1/(2p). The last run has one fewer input.
            deficit = sum(max(0, p*h-q*(size-int(j == len(runs)-1)))
                          for j, (h, size) in enumerate(runs) if j >= split)
            missing = single = 0
            for i in range(end, peak):
                j = max(j for j, (h, _) in enumerate(runs) if h > i)
                assert j >= split
                h, left = runs[j]
                low, right = runs[j+1]
                if h-low == 1:
                    single += p*h
                for cell in range(p*i, 2*p*i):
                    if h-low == 1 or min(left, right) <= cell//(2*q):
                        missing += 1
            assert missing <= 8*deficit + single + 4*p*len(runs)


def check_phase_runs():
    """Enumerate starting residues, then compare records on consecutive lifts."""
    for n in range(1, 4):
        for counts in product(range(3), repeat=n):
            stride = 2**(sum(counts)+n)
            def walk(x):
                ends = [x]
                for a in counts:
                    for _ in range(a):
                        if x % 2 == 0:
                            return []
                        x = (3*x+1)//2
                    if x % 2:
                        return []
                    x //= 2
                    ends.append(x)
                return ends

            u, = [x for x in range(1, stride+1) if walk(x)]
            for q in (1, 2, 3):
                limit = 1+(n+1)*(3*q-1)
                start = 4*limit
                previous = []
                blocks = 0
                longest = 0
                residues: list[int] = []
                for s in range(start, 2*start+1):
                    ends = walk(u+s*stride)
                    record = []
                    for y in ends:
                        d = 1
                        while d <= 2*y:
                            d = (3*d+1)//2
                        cell = sum((3*y)**q*2**j >= d**q*3**j for j in range(1, q))
                        record.append((d, cell, bool(record) and 3*(3*y-d) < y))
                    if record != previous:
                        blocks += 1
                        residues.clear()
                    previous = record
                    residues.append(ends[-1] % 4)
                    longest = max(longest, len(residues))
                    if len(residues) >= 4:
                        assert len(set(residues[-4:])) == 4
                assert blocks <= limit and longest >= 4

    # All starts in layer 16, including the inadmissible ones.
    stair = [1]
    while stair[-1] <= 1200:
        stair.append((3*stair[-1]+1)//2)
    assert stair[15:17] == [710, 1065]
    paths = []
    for x in range(355, 533):
        y = x
        for bit in (1, 1, 0, 0):
            if y % 2 != bit:
                break
            y = (3*y+1)//2 if bit else y//2
        else:
            paths.append((x, 2*y, y))
    assert [p[0] for p in paths] == list(range(355, 532, 16))
    assert 2*531**13 < 3*515**13 and 2*531**14 >= 3*515**14
    sizes = []
    for q in range(1, 29):
        labels = []
        for path in paths:
            cells = []
            for y in path:
                i = next(j for j, v in enumerate(stair) if v > 2*y)
                j = sum((3*y)**q * 2**k >= stair[i]**q * 3**k for k in range(1, q))
                cells.append((i, j))
            labels.append(tuple(cells))
        sizes.append(len(set(labels)))
        assert sizes[-1] <= 1+3*q
        assert (sizes[-1] == 12) == (len(set(zip(labels, (p[-1] % 2 for p in paths)))) == sizes[-1])
        if q == 10:
            assert labels[-2] == labels[-1] == ((16, 9), (17, 2), (15, 5))
    assert sizes[:10] == [3, 5, 6, 8, 11, 11, 8, 12, 12, 11]
    assert sizes[10:] == [12]*18


def check_halving_thresholds():
    """Compute the two grids by exact power comparisons, not by logarithms."""
    d = 1
    for level in range(2, 18):
        e = (3*d+1)//2
        f = (3*e+1)//2
        if level >= 10:
            starts = range(2*((e+3)//4), (f+1)//2, 2)
            def grid(num, den, q):
                lo, hi = 0, q
                a, b = num**q, den**q
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    if a*2**mid >= b*3**mid:
                        lo = mid
                    else:
                        hi = mid
                return lo

            first = last_bad = 0
            for q in range(1, f+1):
                seen = set()
                for x in starts:
                    step = e if x >= d else d
                    assert step > x and (step == d or d <= x)
                    seen.add((grid(3*x, f, q), step, grid(3*x, 2*step, q)))
                if len(seen) < len(starts):
                    last_bad = q
                elif not first:
                    first = q
                if 2*starts[-1]**q >= 3*(starts[-1]-2)**q:
                    break
            expected = [(8, 5, 8), (11, 8, 11), (18, 12, 18), (26, 19, 25),
                        (40, 29, 42), (59, 39, 66), (89, 57, 94), (133, 77, 152)]
            assert (len(starts), first, last_bad+1) == expected[level-10]
        d = e


def check_repeat_descent():
    def remaining(x):
        z = x+5
        return ((z & -z).bit_length()-1)//3

    def step(x):
        return (3*x+1)//2 if x % 2 else x//2

    for x in range(1, 4097):
        assert (remaining(x) > 0) == (x % 8 == 3)
        if remaining(x):
            y = step(step(step(x)))
            assert x < y and 8*(y+5) == 9*(x+5)
            assert remaining(y) == remaining(x)-1
    for n in (1, 2, 3, 8, 21, 60):
        x = 8**n-5
        last = {}
        for i in range(n+1):
            assert x == 9**i * 8**(n-i)-5
            assert remaining(x) == n-i
            for b in range(1, 9):
                value, tag = divmod(remaining(x), b)
                assert value < last.get((b, tag), n//b+1)
                last[b, tag] = value
            if i < n:
                x = step(step(step(x)))
                rank = x-x//3
                assert x % 3 == 1 and rank+(rank-1)//2 == x
    assert step(4) == 2 and remaining(4) == remaining(2) == 0

    # Independently lift the prescribed bits, then replay the actual integers.
    for s in (6, 7, 10, 16):
        block = '0'+'110'*s
        x = y = 0
        odd_factor = 1
        for j, bit in enumerate(block*12):
            if y % 2 != int(bit):
                x += 1 << j
                y += odd_factor
            if y % 2:
                odd_factor *= 3
            y = step(y)
        snapshot = None
        for _ in range(10):
            values = (x, x+5, x+10, x*x+2*x-3)
            current = tuple(v & -v for v in values)
            if snapshot is None:
                snapshot = current
            assert snapshot == current
            start = x
            for bit in block:
                assert x % 2 == int(bit)
                x = step(x)
            assert x > start and x % 3 == 1
            assert 2*8**s*x == 9**s*start+10*(9**s-8**s)


def check_joint_arcs():
    # Integer grid with four cosets. The new cut lies strictly inside either b-cell.
    for p, q in ((5, 17), (11, 38), (29, 101)):
        size, step = 4*q, 4*p
        cut = size-step

        def bit(t):
            return int(t % size >= cut)

        assert all(int(t >= step) == 1-bit(t-step) for t in range(size))
        labels = ['C' if bit(t) else 'B' if step <= t < size//2 else 'A'
                  for t in range(size)]
        pairs = [labels[t]+labels[(t+step) % size] for t in range(size)]
        assert list(dict.fromkeys(pairs)) == ['AB', 'AA', 'BA', 'BC', 'AC', 'CA']
        for beta in (1, cut-1, cut+1, size-1):
            previous = [set(range(size)), set(range(size))]
            for n in range(1, min(22, q//2)):
                tables = [defaultdict(set), defaultdict(set)]
                records = set()
                for t in range(size):
                    points = [(t+j*step) % size for j in range(n)]
                    b = tuple(map(bit, points))
                    a = tuple(bit(z)+int(z >= beta) for z in points)
                    records.add((b, a))
                    tables[0][b].add(a[0])
                    tables[1][b[::-1]].add(a[-1])
                assert len(records) == 2*n+1
                for side, sign in enumerate((1, -1)):
                    table = tables[side]
                    assert sorted(map(len, table.values())) == [1]*n+[2]
                    bad = {t for t in range(size) if len(table[tuple(
                        bit(t+sign*j*step) for j in range(n))]) == 2}
                    cuts = {(-j*step + side*(n-1)*step) % size for j in range(n+1)}
                    lo, hi = max(x for x in cuts if x < beta), min(
                        (x for x in cuts if x > beta), default=size)
                    assert bad == set(range(lo, hi)) <= previous[side]
                    previous[side] = bad
                assert {beta-1, beta} <= previous[0] & previous[1]
        # One additional cut in each cell forces four joint symbols, even with binary a.
        assert len({(bit(t), int(1 <= t < cut+1)) for t in range(size)}) == 4


def check_bounded_surplus():
    """检验切点类计数、有限平移和只有短字单读的反例。"""
    c = Fraction(117, 200)
    r = 1+c
    gap = Fraction(12, 5)-(r**3-r)
    assert gap == Fraction(24987, 8000000)
    for radius in (1, 3, 8, 23):
        error = (r*r-1)*radius+(r+1)*(2*radius+1+c*(radius+1))
        q = int(error/gap)+1
        assert (r*r-1)*(c*q+radius)+(r+1)*(c*q+2*radius+1+c*(radius+1)) < Fraction(12, 5)*q
    for p, q in ((5, 17), (17, 59), (29, 101)):
        size, step = 4*q, 4*p
        for h in range(1, min(18, q-2)):
            reads = defaultdict(set)
            for i in range(2*q):
                b = tuple((i+j)*p % q >= q-p for j in range(h))
                reads[b].add(tuple((i+j) % 2 if bit else 0 for j, bit in enumerate(b)))
            assert len(reads) == h+1
            assert all(len(a) == 1+int(any(b)) for b, a in reads.items())
            if h >= 4:
                assert sum(map(len, reads.values())) == 2*h+2
            # 第二条切点轨道平移三格。用三个独立坐标直接读字。
            points = {0, size-step, 2, (2+3*step) % size}
            cuts = {(v-j*step) % size for v in points for j in range(h)}
            words = {tuple((z >= size-step, z >= 2, z >= (2+3*step) % size)
                           for j in range(h) for z in [(t+j*step) % size])
                     for t in cuts}
            assert len(words) == len(cuts) == h+1+h+min(h, 3)
            for drift in (-4, 4):
                events = {i for i in range(q) for v in (0, 2)
                          if (v-1-i*step if drift > 0 else 1+i*step-v) % size < abs(drift)}
                direct = {i for i in range(q) for v in points
                          if (v-1-i*step if drift > 0 else 1+i*step-v) % size < abs(drift)}
                assert direct <= {(i+j) % q for i in events for j in range(-3, 4)}


def check_label_periods():
    """奇偶障碍与同一切点的双倍平移。"""
    from itertools import product
    c = Fraction(117, 200)
    r = 1+c
    # 直接约束间距，不把第二次事件的位置当作间距。
    assert c*r == Fraction(37089, 40000) < 1
    for radius in (1, 5, 19, 80):
        q = int(r*(2*radius+1)/(1-c*r))+1
        i_max = c*q+radius
        assert 2*radius+1+c*(i_max+radius+1+q) < q
    # 每种校验、每种相邻基。仅保留三次校验全奇且分母比小于四的步。
    vectors = [(1, 0), (0, 1), (1, 1)]
    for e, k in vectors:
        keep = set()
        for (u, v), (x, y), digit in product(vectors, vectors, range(1, 9)):
            if u*y == v*x:
                continue
            triple = [(u, v), (x, y), (u+digit*x, v+digit*y)]
            if digit < 4 and all((e*q+k*p) % 2 for q, p in triple):
                keep.add(digit)
        assert keep == {2}
    # 全 2 尾可通过奇偶检验，全 4 尾也可，但过不了双倍界。
    for digit in (2, 4):
        prev = cur = 1
        for _ in range(40):
            prev, cur = cur, prev+digit*cur
            assert cur % 2 and (cur < 4*prev) == (digit == 2)
    assert r*r-1 < Fraction(8, 5) < Fraction(13, 8)
    assert 1+c*(3+2*c) < Fraction(7, 2)
    rules = [(1, 0), (0, 1), (1, 1)]
    for a, b, d, f in product(range(1, 7), repeat=4):
        pairs = [(0, 1), (1, a)]
        for z in (b, d, f):
            pairs.append(tuple(x+z*y for x, y in zip(pairs[-2], pairs[-1])))
        big = [x for x, y in zip(pairs, pairs[1:]) if 5*y[1] >= 8*x[1]]
        if (a, b, d) == (1, 2, 1):
            assert len([x for x in big if x in pairs[:3]]) == 1
        assert len({(p % 2, q % 2) for p, q in big}) >= 2
        assert sum(all((e*q+k*p) % 2 for p, q in big) for e, k in rules) <= 1
    # 两种方向，含第二次平移跨零而第一次没有跨零的情形。
    signs = set()
    delayed = False
    for p, q, P, Q in [(2, 7, 9, 31), (3, 10, 11, 37), (5, 17, 22, 75)]:
        assert abs(p*Q-P*q) == 1
        step, size = 4*(p+P), 4*(q+Q)
        drift = q*step-p*size
        signs.add(drift > 0)
        for i in range(1, size, 4):
            def cross(t):
                return (t % size+drift)//size != 0

            first, second = cross(i), cross(i+q*step)
            delayed |= second and not first
            assert not (first and second)
            for h, hit in ((1, first), (2, first or second)):
                count = sum((i+j*step) % size >= size-step for j in range(h*q))
                assert abs(count-h*p) == int(hit)
                for e, k in rules:
                    if not hit:
                        assert (e*h*q+k*count) % 2 == h*(e*q+k*p) % 2
        hits = [i for i in range(2*(q+Q)) if cross(1+i*step)]
        assert all(y-x >= Q for x, y in zip(hits, hits[1:]))
    assert len(signs) == 2 and delayed


def check_moving_tail():
    """核最后离开门槛与两次有限读取，不能用首次达标代替。"""
    def walk(x, groups):
        points = [x]
        for _ in range(groups):
            while x % 2:
                x = (3*x+1)//2
            x //= 2
            points.append(x)
        return points

    assert walk(444, 4) == [444, 222, 111, 283, 319]
    for start, groups, threshold, offset in ((444, 4, 222, 3), (423, 3, 604, 1),
                                              (9667, 5, 10327, 4)):
        points = walk(start, groups)
        assert 1+max(i for i, x in enumerate(points) if x < threshold) == offset
        assert min(points[offset:]) >= threshold
    c = Fraction(117, 200)
    for radius in (1, 3, 16, 101):
        for q in (20*radius+10, 37*radius+51):
            for s in (q, 2*q):
                shift = s-q
                first = -(-117*s//200)
                assert first-1 < c*s <= first
                assert s+first <= 9*q
                # 最晚允许的首事件给第二段最坏起点。远处事件只在模型中使用。
                for i in (-radius, 0, shift+radius+first-1):
                    u = i+radius+1
                    assert 0 <= u < 4*q
                    length = -(-117*(u+s)//200)
                    assert length-1 < c*(u+s) <= length
                    assert u+s+length <= 10*q-2*radius
                    j = i+shift+2*radius+1+length
                    for event in (j-1, j, 100*q):
                        available = event-shift-i-2*radius-1
                        assert (available >= c*(u+s)) == (event >= j)


def check_cluster_height():
    """有限窗整数系数，簇内负项和截断误差，独立核层号。"""
    for p, q in ((5, 17), (17, 59), (47, 163)):
        for length in (2, 5, 9):
            cuts = sorted([0]+[(-j*p) % q for j in range(1, length+1)])
            values = [(i*i+3*i) % 7 for i in range(length+1)]
            jumps = {cuts[i]: values[i]-values[i-1] for i in range(1, length+1)}
            weights = [jumps[(-j*p) % q] for j in range(1, length+1)]
            coeff = [sum(weights[j:]) for j in range(length)]
            constant = values[0]-sum(w*(j*p//q) for j, w in enumerate(weights, 1))

            def potential(word):
                return sum(w*sum(word[:j]) for j, w in enumerate(coeff))

            for t in range(q):
                bits = [int((t+j*p) % q >= q-p) for j in range(length+1)]
                label = values[sum(cut <= t for cut in cuts)-1]
                assert label == (constant+sum(coeff)*bits[0]
                                 + potential(bits[1:])-potential(bits))
    for template in ((1,), (2, 0, -1), (-1, 1), (1, -2)):
        drift = sum(template)
        height = count = index = 0
        for gap in range(4, 32):
            count += 1
            for delta in template:
                height += delta
                assert abs(height-count*drift) <= sum(map(abs, template))
            assert height == count*drift
            index += len(template)
            for j in range(index, index+gap):
                assert height+j % 3-count*drift in (0, 1, 2)
            index += gap
    levels = [1]
    while levels[-1] <= 200000:
        levels.append((3*levels[-1]+1)//2)

    def level(y):
        return next(j for j, d in enumerate(levels) if d > 2*y)

    for x in range(1, 1025):
        a, y = 0, x
        while y % 2:
            a += 1
            y = (3*y+1)//2
        y //= 2
        bit = int(3*(3*y-levels[level(y)]) < y)
        assert level(y)-level(x) == a-2+bit


def check_cluster_tail():
    """独立核归一化尾和、取整余量以及簇首截断。"""
    from itertools import product
    B = Fraction(3, 2)
    for word in product(range(4), repeat=5):
        factor, extra, reciprocal = Fraction(1), Fraction(0), Fraction(0)
        for a in word:
            extra = (B**a*(extra+1)-1)/2
            factor *= B**a/2
            assert 2*extra/factor == 2+reciprocal-1/factor
            reciprocal += 1/factor
    for h in (1, 2, 7, 11):
        for u in range(1, 180):
            v, w, partial = u, u+3*2**h, Fraction(0)
            for j in range(h):
                assert v % 2 == w % 2
                partial += Fraction(v % 2, 2)/B**(j+1)
                v, w = (3*v+1)//2, (3*w+1)//2
            assert v/B**h-u == w/B**h-(u+3*2**h) == partial
            for _ in range(8):
                v = (3*v+1)//2
            assert 0 <= v/B**(h+8)-u-partial <= B**(-h)
    from bisect import bisect_left
    starts = [i*i+3*i for i in range(16)]
    for n in range(starts[-2]+1):
        k = bisect_left(starts, n)
        s, t = starts[k:k+2]
        actual = [n+j for j in range(1, t-n+3)
                  if bisect_left(starts, n+j)-k == 1]
        assert actual == list(range(s+1, t+1))
        if n == s:
            assert bisect_left(starts, n+1) > k


def check_cluster_transfer():
    """倒推与正推独立比较，含仿射相消及左端点。"""
    from itertools import combinations, product
    B = Fraction(3, 2)

    def transfer(word, tail):
        for a in reversed(word):
            tail = 1+(2*tail-1)/B**a
        return tail

    for m in range(1, 5):
        table = {}
        for word in product(range(3), repeat=m):
            y = Fraction(0)
            for a in word:
                y = (B**a*(1+y)-1)/2
            slope = B**sum(word)/2**m
            assert transfer(word, 0) == y/slope
            assert transfer(word, 1)-transfer(word, 0) == 1/slope
            table[word] = (1/slope, y/slope)
        for u, w in combinations(table, 2):
            if u[0] == w[0]:
                continue
            a, b = table[u]
            c, d = table[w]
            if a == c:
                assert b != d
                continue
            v = (d-b)/(a-c)
            if m == 1:
                assert v == Fraction(1, 2)
                continue
            power = m+min(sum(u), sum(w))-min(u[0], w[0])
            assert v.denominator & -v.denominator == 2**power
    for v in (1, Fraction(17, 16), 2):
        delta = transfer((0, 3), v)-transfer((1, 1), v)
        assert (delta > 0)-(delta < 0) == (v < Fraction(17, 16))-(v > Fraction(17, 16))
    for p, q in ((5, 17), (17, 59), (47, 163)):
        # 以 1 的左极限起读，两种累计修正分别停在零点的两侧。
        for correction in (0, 2):
            floors = [(4*q-1+4*p*j+(correction if j else 0))//(4*q)
                      for j in range(q+1)]
            assert floors[0] == 0
            assert all(floors[j] == 1+p*j//q for j in range(1, q))
            assert floors[q] == p+int(correction > 0)


def check_three_arc_repeats():
    """检查两组切点、相邻格和三次事件，不把有理样本当成无界整数轨道。"""
    c = Fraction(117, 200)
    r = 1+c
    assert 3**200 < 2**317 and r**3-r+Fraction(9, 3000) < Fraction(12, 5)
    assert r**2-1+(r+1)*(2+c) < 9
    assert 2+Fraction(5, 12) > Fraction(12, 5)
    signs = set()
    for p, m, q, big in ((34, 89, 21, 34), (29, 99, 17, 41),
                         (8066, 27767, 9126, 27767),
                         (13860, 33461, 5741, 13860)):
        # 直接枚举分母距离，独立检查指定分母对。
        distance = abs((p*q+m//2) % m-m//2)
        assert min(min(p*i % m, -p*i % m) for i in range(1, big)) == distance
        step, size = 4*p, 4*m
        drift = (step*q+size//2) % size-size//2
        signs.add(drift > 0)
        for beta in (2, size-step-2, size-step+2, size-2, 4*(m//2)+2):
            # 所有样本避开端点。先直接编码，再独立判断短弧跨过哪些切点。
            def label(z):
                return (z >= size-step, z >= beta)

            def crosses(z, cut):
                return (cut-z) % size < drift if drift > 0 else (z-cut) % size < -drift

            phases = [(1+i*step) % size for i in range(m)]
            labels = [label(z) for z in phases]
            events = set()
            for cut in (0, beta):
                hits = [i for i, z in enumerate(phases) if crosses(z, cut)]
                assert len(hits) == distance
                assert all(b-a >= big for a, b in zip(hits, hits[1:]+[hits[0]+m]))
                events.update(hits)
            for i, z in enumerate(phases):
                assert crosses(z, size-step) == crosses(phases[(i+1) % m], 0)
                if labels[i] != labels[(i+q) % m]:
                    assert i in events or (i+1) % m in events
            if q >= 3000 and big*5 >= 12*q:
                for start in (0, m//7, m//2, m-1):
                    hits = sorted((i-start) % m for i in events)
                    i, j, k = [h+a*m for a in range(3) for h in hits][:3]
                    assert k-i >= big
                    gaps = ((0, i-1), (i+1, j-i-2), (j+1, k-j-2))
                    assert any(length >= c*(q+offset) for offset, length in gaps)
                    for offset, length in gaps:
                        assert all(labels[t % m] == labels[(t+q) % m]
                                   for t in range(start+offset, start+offset+length))
    assert signs == {False, True}


def check_double_extension():
    """有限网格核方向和换标公式。独立枚举所有五格局部表。"""
    for p, q in ((7, 24), (16, 55), (41, 137)):
        def bit(t, j):
            return int((t+j*p) % q >= q-p)

        def block(t, start, length):
            return tuple(bit(t, start+j) for j in range(length))

        windows = sorted({block(t, -2, 5) for t in range(q)})
        assert len(windows) == 6
        # 对每张表检查 f = e + k*b_0 + g + g∘移位，在模二下计算。
        forms = set()
        for e, k in product(range(2), repeat=2):
            for coeff in product(range(2), repeat=4):
                def g(w):
                    return sum(c*z for c, z in zip(coeff, w)) % 2

                values = tuple(e ^ (k*w[2]) ^ g(w[:-1]) ^ g(w[1:]) for w in windows)
                forms.add(values)
                for w, tag in product(windows, range(2)):
                    after = tag ^ values[windows.index(w)]
                    assert after ^ g(w[1:]) == (tag ^ g(w[:-1]) ^ e ^ (k*w[2]))
        assert forms == set(product(range(2), repeat=6))
        # 周期三标签：网格每个起始相位分别配三种初值，不假定单个周期遍历三层。
        for n in range(1, 12):
            words = {block(t, 0, n) for t in range(q)}
            triples = {(w, tuple((a+i) % 3 for i in range(n)))
                       for w in words for a in range(3)}
            assert len(triples) == 3*(n+1)
        # 同一字的两读不必按字典序原样延伸。轮换标签和保持标签有相同单格表。
        tables = []
        for swap in (0, 1):
            rows = {(block(t, 0, 2), a, a ^ swap) for t in range(q) for a in (0, 1)}
            tables.append(rows)
        assert {(w[0], a) for w, a, _ in tables[0]} == {(w[0], a) for w, a, _ in tables[1]}
        assert not tables[0] & tables[1]


def check_recurrent_defects():
    """有限窗直接去重。平移同一偏差不能增加一条轨道。"""
    assert Fraction(39, 100)*(1+Fraction(200, 117)) > 1
    for p, q in ((29, 101), (41, 139)):
        for n in range(8, 28):
            base = {tuple(int((t+j*p) % q >= q-p) for j in range(n))
                    for t in range(q)}
            assert len(base) == n+1

            def added(offsets):
                return {tuple(int((7+j*p) % q >= q-p)+2*(j in offsets)
                              for j in range(i, i+n))
                        for i in range(1-n, max(offsets)+1)}

            single = added({0})
            assert len(base | single) == 2*n+1
            for width in (1, 3):
                double = added({0, width})
                assert len(base | double) == 2*n+1+width
                # 边缘只露出一个偏差，可能与另一代表重读。
                assert 3*n+1-width <= len(base | single | double) <= 3*n+1+width


def check_phase_swaps():
    """以有限末端替代无穷尾，直接比较取整和高度两种算法。"""
    B = Fraction(3, 2)
    levels = [1]
    while levels[-1] <= 10**10:
        levels.append((3*levels[-1]+1)//2)
    found = set()
    for start in (27, 97, 871, 4095, 9667, 6171):
        xs = [start]
        odd = []
        while xs[-1] > 1:
            x = xs[-1]
            a = 0
            while x % 2:
                x = (3*x+1)//2
                a += 1
            xs.append(x//2)
            odd.append(a)
        idx = [next(i for i, d in enumerate(levels) if d > 2*x) for x in xs]
        bits = [int(3*(3*x-levels[i]) < x) for x, i in zip(xs[1:], idx[1:])]
        for end in range(2, len(xs)):
            scale = Fraction(1)
            for i in range(end-1, -1, -1):
                scale *= B**odd[i]/2
                # B^(theta_end - (end-i)*rho + sum(bits[i:end]))
                phase = Fraction(3*xs[end], levels[idx[end]]) * 2**(end-i) * B**(sum(bits[i:end])-2*(end-i))
                cutoff = levels[idx[end]] / B**(idx[end]-idx[i])
                assert phase == 3*xs[end]/scale/cutoff
                assert phase >= Fraction(3*xs[i], levels[idx[i]])
                assert (phase >= B) == (2*xs[end]/scale >= cutoff)
                if phase >= B:
                    found.add(start)
    assert found == {27, 97, 871, 4095, 9667, 6171}
    for p, q in ((5, 17), (17, 59), (31, 107)):
        seen = set()
        for z in range(4*q):
            ideal = [(z+4*i*p)//(4*q) for i in range(q+2)]
            actual = [(z+4*i*p-Fraction(q+2-i, q+2))//(4*q) for i in range(q+2)]
            for i in range(1, q+1):
                if ideal[i] != actual[i]:
                    assert ideal[i]-ideal[i-1] == actual[i+1]-actual[i] == 1
                    assert ideal[i+1]-ideal[i] == actual[i]-actual[i-1] == 0
                    seen.add(i)
        assert len(seen) == q


def check_offset_ties():
    """固定未来后比较相邻偏移，核常值尾和下一簇的符号。"""
    B = Fraction(3, 2)
    for h in range(1, 10):
        for u in range(2**h):
            left, right = u, u+1
            for _ in range(h):
                left, right = (3*left+1)//2, (3*right+1)//2
            assert (right-left == 1) == (u == 2**h-1)
    for t, word in ((5, (2,)*10), (10, (0,)+(2,)*10)):
        y = -t
        for a in word:
            for _ in range(a):
                assert y % 2
                y = (3*y+1)//2
            assert y % 2 == 0
            y //= 2
        assert y == -5
        assert 2*(-t)+(2*t-1) == -1
    signs = set()
    for k in (2, 3, 5):
        t = (B**k-1)/(B**k-2)
        assert (B**k*(1-t)-1)/2 == -t
        for w in product(range(5), repeat=3):
            if w[0] == k:
                continue
            y, slope = -t, Fraction(1)
            for a in w:
                y = (B**a*(y+1)-1)/2
                slope *= B**a/2
            assert y != -t
            signs.add(y > -t)
            # Backward evaluation of V for w followed by the constant tail.
            v = t
            for a in reversed(w):
                v = 1+(2*v-1)/B**a
            assert v-t == (y+t)/slope
        for h in (1, 6, 13):
            s = k*h
            assert B**s/2**h * B**(-s-h) == Fraction(1, 3**h)
    assert signs == {False, True}


def check_rotation_tail_order():
    """核周期网格的跳幅递推、浅切点反例和真实斜率的排除区间。"""
    B = Fraction(3, 2)

    def back(word, value):
        for k in reversed(word):
            value = 1+(2*value-1)/B**k
        return value

    for p, q in ((5, 17), (17, 59), (29, 101)):
        bit = [int(i >= q-p) for i in range(q)]
        for r, s in ((1, 0), (-1, 0), (1, -1), (-1, 1), (0, 0)):
            table = [2+r*bit[i]+s*bit[(i+p) % q] for i in range(q)]
            word = [table[i*p % q] for i in range(q)]
            v = back(word, 0)/(1-2**q/B**sum(word))
            values = [0]*q
            for i in reversed(range(q)):
                v = back(word[i:i+1], v)
                values[i*p % q] = v
            jumps = [values[-j*p % q]-values[(-j*p-1) % q] for j in range(q)]
            for j in range(3, q):
                assert jumps[j] == 2*jumps[j-1]/B**table[-j*p % q]
                assert (jumps[j] == 0) == (r == s == 0)
            if (r, s) == (1, -1):
                assert jumps[1] < 0 < jumps[2]

    point = Fraction(1417, 512)
    assert back((2, 3, 2), point) == back((1, 3, 4), point)
    assert Fraction(19, 11) < point < 5
    # 在 1−ρ 两侧精确恢复前 18 格，唯一分歧来自 0 的两侧。
    floors = [0, 0]
    for j in range(1, 18):
        k = next(k for k in range(2*j+1) if B**k > 2**j)
        floors.append(1+2*j-k)
    for side in (0, 1):
        floors[1] = side
        prefix = [2+y-x for x, y in zip(floors, floors[1:])]
        if side:
            assert back(prefix, 5) < point
        else:
            assert back(prefix, Fraction(19, 11)) > point


def check_tail_inverse():
    """按实际斜率检验两种方向、跳隙、前缀外包及分母整除。"""
    from itertools import product
    B = Fraction(3, 2)

    def back(word, tail):
        for k in reversed(word):
            tail = 1+(2*tail-1)/B**k
        return tail

    # floor(j*rho) 用 3/2 的整数幂比较。每过一个切点恰一个前缀和加一。
    for depth in (7, 18, 29):
        floors = [0]+[2*j-next(k for k in range(1, 2*j+1) if B**k > 2**j)
                      for j in range(1, depth+1)]
        cuts = sorted(range(1, depth+1),
                      key=lambda j: B**(2*j-floors[j])/2**j, reverse=True)
        for sign in (1, -1):
            sums = floors.copy()
            cells = []
            for cut in [0]+cuts:
                if cut:
                    sums[cut] += 1
                bits = [b-a for a, b in zip(sums, sums[1:])]
                assert set(bits) <= {0, 1}
                word = [2+x if sign == 1 else 3-x for x in bits]
                lo, hi = back(word, Fraction(19, 11)), back(word, 5)
                cells.append((lo, hi))
                assert hi-lo == (5-Fraction(19, 11))*2**depth/B**sum(word)
            if sign == 1:
                cells.reverse()
            assert all(a < b and x < y for (a, x), (b, y) in zip(cells, cells[1:]))
            if depth == 18 and sign == 1:
                assert all(not (a <= Fraction(1417, 512) <= b) for a, b in cells)
    for m in (2, 3):
        seen = set()
        for word in product(range(4), repeat=m):
            total = sum(word)
            intercept = back(word, 0)
            assert (3**total*intercept).denominator == 1
            assert (total, intercept) not in seen
            for other, value in seen:
                if total != other:
                    v = (value-intercept)/(2**m/B**total-2**m/B**other)
                    bound = 2**m*abs(2**total*3**other-2**other*3**total)
                    assert bound % v.denominator == 0 and bound <= 2**m*6**(3*m)
            seen.add((total, intercept))


def check_cross_length_templates():
    """相同标量、不同路径；核相同前缀和跨长度区间的端点。"""
    B = Fraction(3, 2)

    def back(word, value):
        for k in reversed(word):
            value = 1+(2*value-1)/B**k
        return value

    def expand(word):
        return ''.join('O'*k+'E' for k in word)

    paths = [(2, 0, 0), (0, 1, 2), (0, 0, 4)]
    v = Fraction(43, 32)
    for y, residue, after in zip(paths, (3, 50, 60),
                                  (Fraction(91, 9), Fraction(230, 27), Fraction(604, 81))):
        assert back(y, v) == Fraction(16, 3)
        assert back((0,)+y, v) == Fraction(32, 3)
        assert back(y+(0,), v) == after
        for j in range(len(y)+1):
            assert back(y[:j], back(y[j:], v)) == back(y, v)
        bits = expand(y)
        for x in range(1, 2**len(bits)+1):
            z = x
            for bit in bits:
                if z % 2 != (bit == 'O'):
                    break
                z = (3*z+1)//2 if z % 2 else z//2
            else:
                assert x == residue
                continue
            assert x != residue

    for past in product(range(3), repeat=4):
        bounds = [0]
        for a in reversed(past):
            bounds.append(bounds[-1]+1+a)
        for pos in range(1, bounds[-1]+1):
            assert sum(x < pos <= y for x, y in zip(bounds, bounds[1:])) == 1
        for m in range(2, 5):
            u = past[-m:]
            for w in product(range(3), repeat=m):
                net = sum(w)-sum(u)
                if not net:
                    continue
                point = (back(w, 0)-back(u, 0))/(2**m/B**sum(u)-2**m/B**sum(w))
                if point <= 1:
                    continue
                den = point.denominator
                q = (den & -den).bit_length()-1
                p = next(i for i, (a, b) in enumerate(zip(expand(u), expand(w))) if a != b)
                assert p == bounds[m]+min(0, net)-q
                if u[0] != w[0]:
                    assert bounds[m-1] < q-min(0, net) <= bounds[m]


def check_equal_suffixes():
    """同值族从完整奇轮向量和展开单步两条路径复核。"""
    from itertools import product

    def back(word, value):
        for k in reversed(word):
            value = 1+(2*value-1)*Fraction(2, 3)**k
        return value

    def expanded(word):
        return ''.join('O'*k+'E' for k in word)

    def suffix_value(steps, v):
        z = v-1
        for step in reversed(steps):
            z = 2*z+1 if step == 'E' else Fraction(2, 3)*z
        return z

    u, w = (0, 3, 0), (1, 0, 3)
    v = Fraction(65, 64)
    assert back(u, v) == back(w, v) == Fraction(103, 27)
    assert back(u+(0,), v) == Fraction(56, 9)
    assert back(w+(0,), v) == Fraction(439, 81)
    assert expanded(u)[-6:] != expanded(w)[-6:]
    assert expanded(u)[-6:].count('E') == expanded(w)[-6:].count('E') == 3
    for m, cap in ((2, 6), (3, 4), (4, 3)):
        lines = sorted((sum(y), expanded(y), Fraction(2**m)*Fraction(2, 3)**sum(y),
                        back(y, Fraction(0))) for y in product(range(cap+1), repeat=m))
        for i, (_, first, a, b) in enumerate(lines):
            groups = defaultdict(list)
            for _, other, c, d in lines[i+1:]:
                if a != c and d-b > a-c:
                    groups[(d-b)/(a-c)].append(other)
            for tail, others in groups.items():
                q = (tail.denominator & -tail.denominator).bit_length()-1
                paths = [first, *others]
                assert q >= 3 and len(paths) <= 2+(q-3)*(q-2)//2
                assert len({x[-q:] for x in paths}) == len(paths)
                buckets = defaultdict(list)
                for path in paths:
                    k = path[-q:].count('E')
                    assert 1 <= k < q
                    buckets[k].append(path)
                for k, bucket in buckets.items():
                    if k <= 2:
                        assert len(bucket) == 1
                    x, y = bucket[0], bucket[-1]
                    h = len(y)-len(x)
                    assert h < q-k and y[:-q] == x[:-q]+'O'*h
                    assert suffix_value(y[-q:], tail) == Fraction(3, 2)**h*suffix_value(x[-q:], tail)


def decode_block(length, folds, z, tail):
    """给定步数、折半数和两端减一后的值，恢复以 E 结尾的唯一可能字。"""
    if not 1 <= folds <= length:
        return None
    odds = length-folds
    power = 3**odds
    offset = power*z - (1 << length)*tail
    if offset.denominator != 1 or offset < 0:
        return None
    n = offset.numerator
    bits = []
    for _ in range(length):
        if n % 2:
            if not folds or n < power:
                return None
            n = (n-power)//2
            folds -= 1
            bits.append('E')
        else:
            if not odds:
                return None
            n //= 2
            power //= 3
            odds -= 1
            bits.append('O')
    return ''.join(bits) if n == 0 and bits[-1] == 'E' else None


def recover_equal_paths(m, v, result):
    """枚举形式回代路径。输入正组数、精确尾值和结果，不检查实际轨道可达性。"""
    if type(m) is not int or m <= 0 or any(type(t) not in (int, Fraction) for t in (v, result)):
        raise ValueError("expected positive group count and exact rational values")
    v, result = Fraction(v), Fraction(result)
    if v <= 1:
        raise ValueError("tail must exceed one")

    def order(t):
        return (t.denominator & -t.denominator).bit_length()-1

    q, d = order(v), order(result)
    z = result-1
    if z <= 0:
        return

    def split_three(n):
        count = 0
        while n % 3 == 0:
            count += 1
            n //= 3
        return count, n

    a, b = split_three(v.denominator >> q)
    e, other = split_three(result.denominator >> d)
    if b != other:
        return
    if a or d:
        length = m+e-a if a else q-d
        if length < m or d != max(q-length, 0):
            return
        word = decode_block(length, m, z, v-1)
        if word is not None:
            yield word
        return
    # 只有 r 首次降到 q 以后才需要比较。每步候选总奇轮数增加一。
    r, prefix = m, []
    power = 1
    left = (result-1).numerator % result.denominator
    active = False
    right = (v-1).numerator % b
    three = result.denominator//b
    scale = 1 << q
    while r and z > 0 and z+1 <= (1 << r)*v:
        if r <= q:
            if not active:
                active = True
                power = 3**(q-r)
                left = left * power % result.denominator
            if left == three*right and (z+1)*power >= scale*v:
                word = decode_block(q, r, z, v-1)
                if word is not None:
                    yield ''.join(prefix)+word
        if active or not z.numerator % 2:
            left = 3*left % result.denominator
        right = 2*right % b
        if z.numerator % 2:
            z = (z-1)/2
            prefix.append('E')
            if active:
                power *= 3
            r -= 1
        else:
            z = 3*z/2
            prefix.append('O')
    if q == 0 and not r and z == v-1:
        yield ''.join(prefix)


def check_path_denominators():
    """穷举独立回代，覆盖奇分母、短字、首次试读前的奇轮和拒绝。"""
    for b in (1, 3, 7, 11, 13, 101, 303):
        for q in (0, 2, 6):
            v = 1+Fraction(1, b << q)
            expected = defaultdict(list)
            for h in range(1, 8):
                for bits in product('OE', repeat=h-1):
                    word = ''.join(bits)+'E'
                    y = v
                    for bit in reversed(word):
                        y = 2*y if bit == 'E' else 1+2*(y-1)/3
                    expected[word.count('E'), y].append(word)
            for (m, y), words in expected.items():
                found = list(recover_equal_paths(m, v, y))
                assert [w for w in found if len(w) <= 7] == words
                if b % 3 == 0:
                    assert found == words and len(found) == 1
                for x, z in zip(found, found[1:]):
                    k = len(z)-len(x)
                    assert (3**k-2**k) % b == 0
    v, y = Fraction(29, 28), Fraction(43, 21)
    assert 3*(y-1)-4*(v-1) == 3
    assert decode_block(2, 1, y-1, v-1) is None
    assert 'EO' not in recover_equal_paths(1, v, y)
    assert not list(recover_equal_paths(2, Fraction(15, 7), Fraction(15, 11)))


def check_block_decoder():
    """按长度穷举短字，比对反推、短路、长路和非法末步。"""
    def back(word, v):
        z = v-1
        for bit in reversed(word):
            z = 2*z+1 if bit == 'E' else Fraction(2, 3)*z
        return z+1

    for v in (Fraction(5, 3), Fraction(3, 2), Fraction(43, 32),
              Fraction(65, 64), Fraction(129, 128), Fraction(769, 768)):
        expected = defaultdict(list)
        for h in range(1, 10):
            for prefix in product('OE', repeat=h-1):
                word = ''.join(prefix)+'E'
                m = word.count('E')
                y = back(word, v)
                assert decode_block(h, m, y-1, v-1) == word
                expected[m, y].append(word)
        for (m, y), words in expected.items():
            actual = list(recover_equal_paths(m, v, y))
            assert [w for w in actual if len(w) <= 9] == words
            assert all(w.endswith('E') and w.count('E') == m and back(w, v) == y for w in actual)
    assert decode_block(2, 1, back('EO', Fraction(3))-1, Fraction(2)) is None
    assert list(recover_equal_paths(1, 2, 1)) == []
    assert list(recover_equal_paths(2, 3, 12)) == ['EE']
    assert list(recover_equal_paths(2, Fraction(65, 64), Fraction(65, 16))) == ['EE']
    for q in (32, 128, 513):
        v = 1+Fraction(1, 2**q)
        word = 'O'*(q-1)+'E'
        assert list(recover_equal_paths(1, v, back(word, v))) == [word]
    for args in ((0, 2, 2), (1, 1, 1), (1, 1.5, 3)):
        try:
            list(recover_equal_paths(*args))
        except ValueError:
            continue
        raise AssertionError(args)


def check_linear_paths():
    """由固定尾值和结果反推所有路径，再独立按组复算。"""
    B = Fraction(3, 2)

    def recover(m, v, result):
        q = (v.denominator & -v.denominator).bit_length()-1
        assert q > 0
        table = {}
        for mid in product('OE', repeat=q-1):
            s = ''.join(mid)+'E'
            z = v-1
            for bit in reversed(s):
                z = z/B if bit == 'O' else 2*z+1
            key = (s.count('E'), z)
            assert key not in table
            table[key] = s
        r, z, prefix = m, result-1, ''
        paths = []
        while r > 0 and z > 0 and (1+z)/2**r <= v:
            if (r, z) in table:
                paths.append(prefix+table[r, z])
            if z.denominator % 2 == 0:
                break
            if z.numerator % 2:
                z = (z-1)/2
                prefix += 'E'
                r -= 1
            else:
                z *= B
                prefix += 'O'
        return paths

    for v, result, words in (
        (Fraction(553, 512), Fraction(64, 3),
         [(2,1,0,0,0,0), (0,0,2,0,0,3), (0,0,0,1,2,3), (0,0,0,0,4,3)]),
        (Fraction(4157, 4096), Fraction(524, 27),
         [(2,1,1,0,1,0,0), (0,2,0,2,0,1,1), (0,0,0,4,0,2,1),
          (0,0,1,1,1,4,1), (0,0,2,0,0,6,1)])):
        q = v.denominator.bit_length()-1
        paths = recover(len(words[0]), v, result)
        assert paths == list(recover_equal_paths(len(words[0]), v, result))
        assert paths == [''.join('O'*k+'E' for k in w) for w in words]
        rights = set()
        for word in words:
            y, right = v, 2*v
            for a in reversed(word):
                y = 1+(2*y-1)/B**a
                right = 1+(2*right-1)/B**a
            assert y == result
            rights.add(right)
        assert len(rights) == len(words)
        r = paths[0][-q:].count('E')
        assert Fraction(5, 4)**(len(paths)-r) <= B**(q-r)


def check_path_span():
    """独立核同组增长、分母间距及跨组总跨度。"""
    B = Fraction(3, 2)

    def growth(h):
        return (1+B**h)/2

    for h in range(4):
        assert (B*growth(h))**683 > B**(500*(h+1))
    assert (growth(4)/growth(3))**683 > B**500
    for m, v, result in ((3, Fraction(161, 160), Fraction(24, 5)),
                         (3, Fraction(65, 64), Fraction(103, 27)),
                         (3, Fraction(43, 32), Fraction(16, 3)),
                         (6, Fraction(553, 512), Fraction(64, 3)),
                         (7, Fraction(4157, 4096), Fraction(524, 27))):
        paths = list(recover_equal_paths(m, v, result))
        q = (v.denominator & -v.denominator).bit_length()-1
        b = v.denominator >> q
        assert 2 <= len(paths) and 500*len(paths) < 683*q
        counts = [p[-q:].count('E') for p in paths]
        assert counts == sorted(counts, reverse=True)
        first, last = counts[0], counts[-1]
        groups = defaultdict(list)
        for k, p in zip(counts, paths):
            groups[k].append(len(p))
        total = sum(a[-1]-a[0] for a in groups.values())
        cost = Fraction(1)
        for lengths in groups.values():
            cost *= growth(lengths[-1]-lengths[0])
        assert cost <= B**(q-first)
        assert (2 if b > 1 else 1)*(len(paths)-len(groups)) <= total <= 2*(q-first)
        if b > 1:
            assert len(paths) <= q-1
            assert total == 0 and len(paths[-1])-len(paths[0]) == 2
        den = b*3**(q-first)
        ceiling = 0
        while B**ceiling < den:
            ceiling += 1
        t = first-last
        extra = len(paths[-1])-len(paths[0])-t-(t+1)*ceiling
        assert Fraction(5, 4)**extra <= B**(q-first)


def check_trial_budget():
    """记录解码器真实入口，包括空解集中的试读。"""
    from unittest.mock import patch

    original = decode_block
    calls = []

    def counted(h, r, z, tail):
        calls.append((h, r, z))
        return original(h, r, z, tail)

    rejected_all = False
    with patch.dict(recover_equal_paths.__globals__, decode_block=counted):
        for b in (1, 5, 7, 11, 13):
            for q in (1, 3, 6, 9):
                v = 1+Fraction(1, b << q)
                for m in (1, 3, 7):
                    for n in (2, 5, 8, 20, 41):
                        calls.clear()
                        paths = list(recover_equal_paths(m, v, 1+Fraction(n, 9*b)))
                        assert len(paths) <= len(calls) < 3*q
                        rejected_all |= bool(calls and not paths)
                        for h, r, z in calls:
                            assert h == q and (b*3**(q-r)) % z.denominator == 0
        assert rejected_all
        calls.clear()
        assert list(recover_equal_paths(3, Fraction(17, 16), Fraction(44, 9))) == [
            'EOOEE', 'EEOOOOE']
        assert calls == [(4, 2, Fraction(13, 9)), (4, 1, Fraction(2, 9)),
                         (4, 1, Fraction(1, 3))]
        for h in (3, 5, 11, 19):
            v = 1+Fraction(2**h, 3**h-2**(h+1))
            calls.clear()
            assert list(recover_equal_paths(7, v, v)) == [('O'*h+'E')*7]
            assert not calls


def check_joint():
    check_path_span()
    check_trial_budget()
    check_equal_suffixes()
    check_path_denominators()
    check_linear_paths()
    check_block_decoder()
    check_tail_inverse()
    check_cross_length_templates()
    check_joint_arcs()
    check_rotation_tail_order()
    check_offset_ties()
    check_phase_swaps()
    check_recurrent_defects()
    check_double_extension()
    check_bounded_surplus()
    check_label_periods()
    check_moving_tail()
    check_cluster_height()
    check_cluster_tail()
    check_cluster_transfer()
    check_three_arc_repeats()
    # Sample all 2q phases, the union of two rational orbits.
    for p, q in ((7, 24), (16, 55), (23, 79)):
        for n in range(1, q//2):
            words = defaultdict(set)
            for start in range(2*q):
                z = [(start + j*2*p) % (2*q) for j in range(n)]
                words[tuple(t >= 2*q-2*p for t in z)].add(tuple(t >= q for t in z))
            assert len(words) == n+1 and sum(map(len, words.values())) == 2*n+1
            counts = [sum(len({w[:j] for w in group}) for group in words.values())
                      for j in range(n+1)]
            assert counts == list(range(n+1, 2*n+2))
            # 取等时有且仅有一个首位歧义字，核对三格查表的误差并集。
            tables = {b: {v[0] for v in group} for b, group in words.items()}
            assert sorted(map(len, tables.values())) == [1]*n+[2]
            bad = next(b for b, values in tables.items() if len(values) == 2)
            prefixes = [tuple((i+j*2*p) % (2*q) >= 2*q-2*p for j in range(n))
                        for i in range(2*q)]
            errors = 0
            for i in range(2*q):
                indices = [(i+j*2*p) % (2*q) for j in range(3)]
                predicted = tuple(min(tables[prefixes[z]]) for z in indices)
                actual = tuple(z >= q for z in indices)
                if predicted != actual:
                    errors += 1
                    assert any(prefixes[z] == bad for z in indices)
            assert errors <= 3*prefixes.count(bad)
    for x in (27, 6171, 276199, 837799):
        inputs, runs = [], []
        while x not in inputs:
            inputs.append(x)
            a = 0
            while x % 2:
                x = (3*x+1)//2
                a += 1
            runs.append(a)
            x //= 2
        for n in range(1, 13):
            first = {}
            for i in range(len(runs)-n+1):
                w = tuple(runs[i:i+n])
                delta = inputs[i] - first.setdefault(w, inputs[i])
                assert delta % (1 << (n+sum(w))) == 0


def check_pairs():
    for m in range(1, 10):
        excess = set()
        for c in range(1, 3**(m+1)):
            if c % 3 == 0:
                continue
            todo = [(c, 1, 1)]
            units, leaves = 1, 0
            while todo and units <= m:
                y, p, q = todo.pop()
                factor = 2
                while factor*p < 3*q:
                    x, rem = divmod(factor*y-1, 3)
                    if not rem:
                        if x % 3:
                            units += 1
                            todo.append((x, factor*p, 3*q))
                        else:
                            leaves += 1
                    factor *= 2
            if units == m:
                excess.add(leaves)
        diagonal = 4 * (1 << ((3**(m-1)).bit_length()-1)) > 3**m
        assert 1 in excess and (0 in excess) == diagonal
        if m == 6:
            assert excess == {1, 3}


def prediction(k):
    if k % 2:
        return 0, 3*k+2
    if k % 3 != 2:
        return 1, 2*k+1
    q = k//6
    if q % 4 == 3:
        return 2, 9*q+4
    if not q % 3:
        return 3, 8*q+3
    if q % 9 in (2, 5):
        return 4, 8*q+3
    if q % 9 == 7 and (not q % 2 or q % 8 == 1):
        return 5, (16*q+5)//3
    return None


def check_ranks():
    counts = [0]*6
    steps = [1296, 864, 648, 576, 576, 384]
    parent = list(range(6*43200+5))

    def minimum(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for h in range(2, len(parent), 2):
        parent[h] = minimum(h//2)
        if h % 6 != 4 or h == 4:
            continue
        k = (h-4)//6
        left, right = minimum((h-1)//3), minimum(h)
        lost = max(left, right) if left != right else None
        if k in (6*8+2, 6*61+2):
            assert lost == (39 if k == 50 else 415)
        result = prediction(k)
        if result:
            group, seed = result
            assert seed == lost and seed % 2
            assert prediction(k+432) == (group, seed+steps[group])
            if k <= 432:
                counts[group] += 1
        parent[max(left, right)] = min(left, right)
    assert counts == [216, 144, 18, 18, 12, 5]
    assert sum(2*Fraction(n, d) for n, d in zip(counts, steps)) == Fraction(491, 576)


if __name__ == "__main__":
    check_root_boundary()
    check_forks()
    check_depth_loss()
    check_forest()
    check_peaks()
    check_joint()
    check_repeat_descent()
    check_pooled_layers()
    check_ordered_layers()
    check_first_crossing_loss()
    check_threshold_pool()
    check_last_crossings()
    check_phase_runs()
    check_halving_thresholds()
    check_periodic_cost()
    check_conditional_futures()
    check_pairs()
    check_ranks()
    print("Root boundaries, fork injection, forest weights, peak multiplicities and joint records verified")
