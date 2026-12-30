"""Cross-check exact rank distances by constructing finite first sweeps.

The first two examples use the least CRT residue instead of the proof's
larger representative. The shortest paths are found by undirected BFS.
"""
from collections import defaultdict, deque


def first_sweep(height):
    edges = defaultdict(set)
    rank = 0
    for label in range(1, height//2 + 1):
        if label % 3 == 0:
            continue
        rank += 1
        if rank % 2 == 0:
            x, y = rank - 1, label
            while y % 2 == 0:
                y //= 2
            edges[x].add(y)
            edges[y].add(x)
    return edges


def distance(graph, x):
    todo = deque([(x, 0)])
    seen = {x}
    while todo:
        y, d = todo.popleft()
        if y < x:
            return d
        for z in graph[y] - seen:
            todo.append((z, d+1))
            seen.add(z)
    return None


def sample(k):
    d = 2**(k+2)
    f = 3**(3*(k+1)+1)
    q = pow(d, -1, f)
    q += f * ((pow(3**(k+2), -1, d) - q) * pow(f, -1, d) % d)
    x = d*q - 1
    paired = 3**(k+2)*q - 1
    assert x % f == paired % d == 0
    peak = 2*paired  # The last odd step peaks before its paired halving.
    y = x
    for i in range(k+2):
        assert y >= x and y % 2
        y = 3*y + 1
        if i == k+1:
            assert y == peak
        while y % 2 == 0:
            y //= 2
    assert 0 < y < x
    return x, peak


def prescribed_samples():
    count = 0
    graph = first_sweep(30000)
    small = 0
    for d in range(2, 6):
        for y in range(1, 32, 2):
            if y % 3 == 0:
                continue
            # Directly scan the complete period modulo 3^(2d).
            m = 3**(2*d)
            for e in range(2*m//3):
                if (pow(2, 2*d+e, m)*y + 2**d - 3**d) % m == 0:
                    break
            else:
                raise AssertionError((d, y))
            q, rem = divmod((y << (d+e))+1, 3**d)
            x = (q << d)-1
            assert not rem and x > y and not x % 3**d
            z = peak = x
            for _ in range(d):
                z = 3*z+1
                peak = max(peak, z)
                z //= z & -z
            assert z == y
            if peak <= 30000:
                assert distance(graph, x) == d
                small += 1
            count += 1
    assert small > 0 and count == 44
    print("prescribed endpoints:", count, "finite graph checks:", small)


def return_links():
    # Invert actual odd steps, without reading the Lean witness table.
    worst = 0
    for z in range(1, 244):
        if z % 3 == 0:
            continue
        links = []
        for a in range(1, 35):
            w, rem = divmod((z << a)-1, 3)
            if rem or w % 2 == 0:
                continue
            for b in range(35-a):
                y = w << b
                if y % 81 == 56:
                    links.append((a+b, y))
        s, y = min(links)
        worst = max(worst, s)
        if z == 49:
            assert s == 34
        odd = 0
        for _ in range(s+1):
            odd += y % 2
            y = 3*y+1 if y % 2 else y//2
        assert odd == 1 and y == z
    assert worst == 34
    assert next(i for i in range(54) if (31 << i) % 81 == 56) == 53
    for budget in (0, 1, 8, 32):
        start = (57 << (54*(budget+1)))-1
        assert start % 81 == 56
        z = start
        for _ in range(budget+1):
            assert z == start or 2*z >= 3*start+1
            z = 3*z+1 if z % 2 else z//2
    print("162 reverse links, sharp bounds 53 and 34, four long waits: PASS")
    # All targets after 21845 are powers of two through 65536.
    other = set()
    times = []
    for k in range(270):
        z = 81*k+56
        if k < 269:
            w = z
            while w % 2 == 0:
                w //= 2
            w = 3*w+1
            while w % 2 == 0:
                w //= 2
                other.add(w)
        t = 0
        while z != 1 and t <= 211:
            z = 3*z+1 if z % 2 else z//2
            t += 1
        assert z == 1
        times.append(t)
    assert not other.intersection({21845} | {1 << j for j in range(17)})
    assert max(times) == 211 and times[269] == 17
    print("270 bases, last exception 269: PASS")


def verify_density():
    from math import comb
    for r in (210, 211, 300, 1000):
        tail = sum(comb(5*r, j) for j in range(2*r))
        assert tail * 256**r <= (1 << (5*r))*243**r
        assert (1 << 34)*49**(3*r) <= 3*16**(3*r)*(1 << (5*r))
    # Check the parity count on complete, small blocks independently.
    # The asymptotic estimate itself only applies for r >= 210.
    for r in (1, 2, 3):
        m = 5*r
        for a, d in ((0, 1), (270, 3), (512, 81)):
            total = 0
            for i in range(1 << m):
                z = 81*(a+d*i)+56
                odd = 0
                for _ in range(m):
                    odd += z % 2
                    z = (3*z+1)//2 if z % 2 else z//2
                total += odd > 3*r
            assert total == sum(comb(m, j) for j in range(2*r))
    for budget in (0, 7, 37):
        d = 1 << (54*(budget+1))
        a, rem = divmod(d*(81*271+57)-57, 81)
        assert not rem and a > 270 and d % 2 == 0
        for i in range(9):
            x = 81*(a+d*i)+56
            assert x+1 == d*(81*(271+i)+57)
            z = x
            for _ in range(budget+1):
                assert z == x or 2*z >= 3*x+1
                z = 3*z+1 if z % 2 else z//2
    print("four exact tails, nine parity blocks, 27 delayed starts: PASS")


def check_late():
    # Replay all legal prefixes from each smaller source independently.
    endpoints = set()
    for k in range(270, 351):
        if k == 270:
            sources = range(k)
        else:
            sources = (k-1,)
        for l in sources:
            z = 81*l+56
            odd = 0
            for _ in range(35):
                if z % 2:
                    if odd:
                        break
                    z = 3*z+1
                    odd = 1
                else:
                    z //= 2
                    if odd:
                        endpoints.add(z)
        y = 81*k+56
        hits = []
        for t in range(212):
            if y in endpoints:
                hits.append(t)
            y = 3*y+1 if y % 2 else y//2
        late = [t for t in hits if t >= 35]
        assert late
        if k == 278:
            assert hits[:3] == [15, 21, 62] and late[0] == 62
    print("81 late meeting checks; index 278: 15 vs 62 PASS")


def check_first_exit():
    def step(z):
        return z//2 if z % 2 == 0 else 3*z+1

    def collect(bound, fuel):
        high = 0
        for x in range(1, bound+1):
            z = x
            for _ in range(fuel+1):
                if z % 2:
                    high = max(high, z)
                z = step(z)
                if z <= bound:
                    break
            else:
                return None
        return high+(high-1)//2

    # In a separate pass follow every trajectory to 1. Do not stop at
    # reentry. Count actual survivor positions up to the largest odd value.
    for bound, fuel, capacity in ((1, 2, 1), (2, 1, 1), (3, 5, 7),
                                  (7, 10, 25), (26, 7, 79), (27, 95, 4615),
                                  (31, 90, 4615), (100, 72, 4615),
                                  (256, 48, 6559), (1024, 131, 125251)):
        assert collect(bound, fuel-1) is None
        assert collect(bound, fuel) == capacity == collect(bound, fuel+1)
        largest = 1
        for x in range(1, bound+1):
            z = x
            for _ in range(1000):
                if z == 1:
                    break
                if z % 2:
                    largest = max(largest, z)
                    z = (3*z+1)//2
                else:
                    z //= 2
            else:
                raise AssertionError((bound, x))
        assert capacity % 3 != 0
        assert sum(i % 3 != 0 for i in range(1, capacity+1)) == largest
    print("10 first-return thresholds and whole-orbit capacities: PASS")


def check_records():
    # Full orbit maxima by memoization, compared with a separate scan
    # that stops at the first drop or at the first new record.
    peaks = {1: 4, 2: 4, 4: 4}
    old = 4
    records = []
    for n in range(2, 100001):
        z = n
        path = []
        while z not in peaks:
            path.append(z)
            assert len(path) < 2000
            z = 3*z+1 if z % 2 else z//2
        high = peaks[z]
        for x in reversed(path):
            high = max(high, x)
            peaks[x] = high
        assert 2*3**(n.bit_length()-1)-2 <= old
        y = n
        steps = 0
        while n <= y <= old:
            y = y//2 if y % 2 == 0 else 3*y+1
            steps += 1
            assert steps <= min(2000, old-n+2)
        assert (y > old) == (peaks[n] > old)
        if y > old:
            assert n % 4 == 3
            records.append((n, steps, old, high))
            old = high
    assert len(records) == 17
    assert records[3] == (27, 10, 160, 9232)
    assert records[-1] == (77671, 62, 593279152, 1570824736)
    print("100000 starts, 17 increases after the initial peak: PASS")


def check_capacity_updates():
    # One new excursion versus a separate full orbit for each new seed.
    capacity = 1
    peak = 1
    tested = []
    for n in range(2, 1025):
        x = n
        new = capacity
        for t in range(1000):
            if x % 2:
                new = max(new, (3*x-1)//2)
            x = 3*x+1 if x % 2 else x//2
            if x <= n:
                break
        else:
            raise AssertionError(n)
        x = n
        for _ in range(1000):
            if x == 1:
                break
            if x % 2:
                peak = max(x, peak)
                x = (3*x+1)//2
            else:
                x //= 2
        else:
            raise AssertionError(n)
        assert new == peak+(peak-1)//2
        start, stop = (capacity+11)//18, (new+11)//18
        if n in (27, 28):
            assert (t, capacity, new, stop-start) == (
                (95, 79, 4615, 252) if n == 27 else (0, 4615, 4615, 0))
        tested.extend(range(stop-1, start-1, -1))
        capacity = new
    # Derive candidate seats directly from the first sweep.
    rank = 0
    expected = []
    for seat in range(1, capacity+1):
        if seat % 3:
            rank += 1
            if rank % 12 == 5:
                expected.append((rank-5)//12)
    assert sorted(tested) == expected
    print("1023 updates; candidate indices exactly once:", len(tested))


def check_peak_stop():
    # Compare the original and shortened scans, including small peak labels.
    def scan(r, z, fuel, stop):
        for _ in range(fuel):
            if (z % 2 and z > r) or (stop and z == 1 and r > 4):
                return False
            if z == r:
                return True
            z = 3*z+1 if z % 2 else z//2
        return False

    for r in range(41):
        for z in range(65):
            for fuel in (0, 1, 2, 3, 4, 19, 60):
                assert scan(r, z, fuel, True) == scan(r, z, fuel, False)
    assert scan(4, 1, 2, True) and not scan(4, 1, 1, True)
    assert scan(1, 4, 3, True) and scan(2, 1, 3, True)
    print("18655 peak scan comparisons: PASS")


def check_excursions(clearance, limit):
    def segment(z, n, height):
        seen = set()
        while n <= z <= height and z not in seen:
            seen.add(z)
            z = 3*z+1 if z % 2 else z//2
        return seen, z < n

    peaks = {}
    gaps = pairs = success_with_source = 0
    for n in range(3, limit+1, 2):
        height = 2*clearance[n][0]
        x = peak = n
        for _ in range(1000):
            x = 3*x+1 if x % 2 else x//2
            peak = max(peak, x)
            if x < n:
                break
        assert x < n and height <= peak
        peaks[n] = peak
        direct, ok = segment(n, n, height)
        assert ok == (peak == height)
        sources = []
        for w in range(1, n):
            y = 3*w+1 if w % 2 else w//2
            if not n <= y <= height:
                continue
            path, returned = segment(y, n, height)
            if not path.isdisjoint(direct):
                assert ok == returned
                if w % 4 == 3 and 2*n <= y:
                    sources.append(w)
                    if not ok:
                        assert height < peak <= peaks[w]
        assert ok or sources
        gaps += not ok
        pairs += len(sources)
        success_with_source += ok and bool(sources)
        if n in (5, 47):
            assert not ok and sources == [{5: 3, 47: 31}[n]]
        if n == 9:
            path, returned = segment(22, n, height)
            assert ok and height == 28 and not returned and path.isdisjoint(direct)
    assert (gaps, pairs, success_with_source) == (205, 227, 20)
    print("511 odd starts, 205 gaps, 227 relevant pairs, 20 returns with sources")


def check_rank_cut(clearance):
    totals = []
    for d in range(1, 8):
        count = 0
        for q in range(1, 125253//3**d+1, 2):
            n = 2**d*q-1
            if n % 9 != 6 or 3**(d-1)*q % 4 != 3:
                continue
            assert clearance[n][0] == 3**d*q-1
            count += 1
        totals.append(count)
    assert totals == [1159, 387, 129, 43, 14, 5, 1]
    # Reverse the standard-step graph independently at the two heights.
    def connects(height):
        seen = {58623}
        todo = [58623]
        while todo:
            z = todo.pop()
            edges = [3*z+1 if z % 2 else z//2, 2*z]
            if z % 6 == 4:
                edges.append((z-1)//3)
            for y in edges:
                if y < 58623:
                    return True
                if y <= height and y not in seen:
                    seen.add(y)
                    todo.append(y)
        return False

    assert not connects(2813919) and connects(2813920)
    x = peak = 45695
    for _ in range(42):
        x = 3*x+1 if x % 2 else x//2
        peak = max(peak, x)
    assert x == 3*58623+1 == 175870
    assert peak == 48*58623+16 == 2813920 < 2*3**8*229-2
    print("exact rank cuts:", totals, "depth 8 counterexample:", peak)


def check_last_rank():
    limit = 1024
    # Build rank components from survivor order only. Roots are minima.
    parent = {}
    def leader(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    clearance = {}
    rank = 0
    for seat in range(1, 125253):
        if seat % 3 == 0:
            continue
        rank += 1
        if rank % 2:
            continue
        a = leader(rank-1)
        y = seat
        while y % 2 == 0:
            y //= 2
        b = leader(y)
        if seat == 125252:
            assert 703 not in clearance
        if a != b:
            lost = max(a, b)
            assert lost not in clearance
            parent[lost] = min(a, b)
            clearance[lost] = (seat, rank)
    peak = 4
    last = 1
    events = []
    for n in range(3, limit+1):
        old = peak
        x = n
        for _ in range(2000):
            if x == 1:
                break
            x = 3*x+1 if x % 2 else x//2
            peak = max(peak, x)
        else:
            raise AssertionError(n)
        if n % 2 and (last == 1 or clearance[n] > clearance[last]):
            last = n
        seat, event = clearance[last]
        assert 2*seat == peak, (n, seat, peak)
        assert (old < peak) == (n == last)
        if n == last:
            events.append((n, event, peak))
    assert clearance[703] == (125252, 83502)
    assert clearance[27] == (4616, 3078)
    assert len(events) == 8
    check_excursions(clearance, limit)
    check_rank_cut(clearance)
    print("last-rank thresholds:", limit-2, "growth events:", events)


def check_clock_coverage():
    def step(z):
        return 3*z+1 if z % 2 else z//2

    def run(x, a):
        for _ in range(a):
            x = step(x)
        return x

    def pairs(x, a, b):
        found = set()
        y = x
        for i in range(a+1):
            pre = {y}
            for j in range(b+1):
                if min(pre) < x:
                    found.add((i, j))
                pre = {w for z in pre for w in
                       ([2*z, (z-1)//3] if z % 6 == 4 else [2*z])}
            y = step(y)
        return found

    for k in (0, 1, 2, 10, 100, 10**50):
        n = 58623+44079842304*k
        w = 45695+34359738368*k
        q = 229+172186884*k
        assert 0 < w < n and n % 9 == 6 and n+1 == 256*q and 3**7*q % 4 == 3
        assert run(w, 42) == step(n)
        assert max(run(w, j) for j in range(43)) == 48*n+16 < 2*3**8*q-2
    smaller = set()
    for m in range(1, 4647):
        for j in range(14):
            smaller.add(run(m, j))
    assert all(run(4647, i) not in smaller for i in range(12))
    for s in range(1, 256):
        k = 128//(s & -s)
        x = 4647+s*k
        assert x % 256 == 167 and run(x, 12) % 2 and 2*run(x, 12) > x
    for k in range(5000):
        n = 3+16*k
        assert run(n, 6) == 9*k+2 and run(n, 7+k % 2) < n
    assert run(19, 7) == 34 and run(3, 8) == 4
    # Enumerate every compressed test point for a=12, b=1 and stride 256.
    count = 0
    for r in range(96):
        for j in range((4647+256*r-1)//2+2):
            k = 96*j+r
            assert run(4647+256*k, 12) == step(2941+162*k)
            count += 1
    assert count == 806880
    for a, b in [(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (1, 2), (3, 0), (2, 3), (4, 2)]:
        width = 2**(a+1)*3**((b+1)//2)
        start = width*width//2+1
        for x in range(start, start+4*width):
            assert pairs(x, a, b) == pairs(x+width, a, b)
    assert (3, 0) not in pairs(4, 3, 0) and (3, 0) in pairs(20, 3, 0)
    for b, allowed in [(3, {16}), (5, {2, 4, 8, 11, 13, 16, 17})]:
        reached = {run(m, b) for m in range(1, 2048) if m < run(m, b)}
        assert all((x in reached) == (x % 18 in allowed) for x in range(1, 2048))
        assert all({(x+d) % 18 for x in allowed} != allowed for d in range(1, 18))
    for x in (63, 351, 639, 927):
        assert not pairs(x, 7, 6)
    print("clock coverage: 255 excluded strides, 806880 hits, 9 periods, 2 minimal periods")


def main():
    assert distance(first_sweep(36), 3) == 2
    for k in range(2):
        x, peak = sample(k)
        for height in (x, peak-1, peak, peak+30):
            shortest = distance(first_sweep(height), x)
            assert shortest is None or shortest >= k+2
            if height >= peak:
                assert shortest == k+2
            print("seed, height, distance:", x, height, shortest)
    for k in range(2, 32):
        sample(k)
    print("32 forward paths, 8 finite graph comparisons: PASS")
    for x, peak, d in ((15, 160, 4), (4959, 75328, 5)):
        q, remainder = divmod(x+1, 2**d)
        assert not remainder and x % 3**(d-3) == 0
        assert x % 3**(3*d-2) != 0
        assert (3**d*q - 1) % 2**d == 0
        assert distance(first_sweep(peak-1), x) is None
        assert distance(first_sweep(peak), x) == d
        assert distance(first_sweep(peak+100), x) == d
    assert distance(first_sweep(1054), 527) == 1
    assert distance(first_sweep(1456), 63) == 11
    print("weaker ternary hypothesis and two missing-condition comparisons: PASS")
    graph = first_sweep(40000)
    for x, expected in ((351, 167), (1215, 9233)):
        assert (x+1) % 32 == x % 27 == 0
        y = x
        for _ in range(5):
            y = 3*y + 1
            while y % 2 == 0:
                y //= 2
        assert y == expected
        length = distance(graph, x)
        assert (length is not None and length <= 5) == (expected < x)
    assert (3**5*11-1) % 32 != 0
    print("five-step endpoint comparisons: PASS")
    assert 4479 % 9 == 6 and 4480 == 128*35
    assert distance(first_sweep(153087), 4479) is None
    assert distance(first_sweep(153088), 4479) == 7
    print("single ternary factor, distance seven: PASS")
    prescribed_samples()
    return_links()
    verify_density()
    check_late()
    check_first_exit()
    check_records()
    check_capacity_updates()
    check_peak_stop()
    check_last_rank()
    check_clock_coverage()
    for k in range(100):
        x = 144*k + 99
        y = x
        for _ in range(6):
            y = y//2 if y % 2 == 0 else 3*y+1
        assert y == 81*k+56 < x and y % 3 == 2
    assert distance(first_sweep(448), 99) == 2


if __name__ == "__main__":
    main()
