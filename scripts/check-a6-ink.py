"""Check finite A6 return and crossing records. No blank-tape entry assumed here.

Machine and word definitions: google-deepmind/cryptids, artifacts/a6/PROOF.md
at b4d84c3c5a9561a5b5eaac611262014a367e8446. Independent literal simulation.
"""
from bisect import bisect_right
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

# (written bit, head displacement, new state), indexed by read bit.
RULE = {
    'A': ((1, 1, 'B'), (0, -1, 'F')),
    'B': ((1, 1, 'C'), (0, 1, 'A')),
    'C': ((1, -1, 'D'), (0, 1, 'B')),
    'D': ((0, -1, 'E'), (0, -1, 'C')),
    'E': ((0, -1, 'A'), (0, -1, 'C')),
    'F': ((0, -1, 'B'), None),
}
X, Y, Z = '10', '01', '00'
P = X*8 + Y*10 + Z
Q = X*36 + Y*17 + Z + X*91 + Y*38 + Z + X*15 + Y*93 + Z


# Repeated block, skipped copies on the left, first mismatch after exit.
ENTRY_SIZE = 791761176
SCANS = ((P, 1, 61), (X, 4, 10), (Q, 1, 883))


def configuration(n, size):
    u = X + Y + Z + X*8 + Z + X*5 + Y*11 + Z
    tail = Y*9 + Z + X*21 + Y*41 + Z + X*15 + Y*93 + Z
    w = X*14 + Z + X*5 + Z + X
    left = -363 - 102*n
    word = u + P*n + X*size + tail + Q*n + w
    head = 2*size + 103 + 522*n
    assert left + len(word) == head
    ones = {left+i for i, bit in enumerate(word + Y*6) if bit == '1'}
    assert len(ones) == size + 231 + 308*n
    a = left + len(u)
    b = a + len(P)*n
    c = b + 2*size + len(tail)
    return head, ones, (a, b, c)


def merge(parts, *, words=None, merged=None):
    """Follow the head through ordered visits. Check both sides and states."""
    cursor = [0]*len(parts)
    i = len(parts)-1
    result = []
    expected = parts[i][0][0]
    assert expected is None or expected[0] == -1
    while True:
        start = expected
        net = low = high = length = first = 0
        counts = {}
        word = []
        while True:
            entry, exit_event, delta, lo, hi, ticks, when, bins = parts[i][cursor[i]]
            if words is not None:
                word.extend(net+x for x in words[cursor[i]])
            cursor[i] += 1
            assert entry == expected
            for j, count in bins.items():
                counts[net+j] = counts.get(net+j, 0) + count
            low = min(low, net+lo)
            if net+hi > high:
                high = net+hi
                first = length+when
            length += ticks
            net += delta
            if exit_event is None:
                assert i == len(parts)-1
                break
            direction, state = exit_event
            j = i + direction
            if not 0 <= j < len(parts):
                break
            expected = (direction, state)
            i = j
        if merged is not None:
            merged.append(word)
        result.append((start, exit_event, net, low, high, length, first, counts))
        if cursor == list(map(len, parts)):
            return result
        assert exit_event is not None
        expected = parts[i][cursor[i]][0]
        assert expected[0] == -exit_event[0]


def shape(table):
    return [row[:5] for row in table]


def difference(a, b):
    assert shape(a) == shape(b)
    return [(x[5]-y[5], x[6]-y[6]) for x, y in zip(a, b)]


def check_insertions(visits, words):
    """Compare the actual pre-write words for one block versus two."""
    pieces = {}
    for i in (1, 5):
        block = visits[i]
        doubled = []
        both = merge([block, block], words=words[i], merged=doubled)
        assert [v[:3] for v in both] == [v[:3] for v in block]
        for j, (one, two) in enumerate(zip(words[i], doubled, strict=True)):
            if one == two:
                continue
            size = len(two)-len(one)
            assert size > 0
            k = next((k for k in range(len(one)) if one[k] != two[k]), len(one))
            assert one[k:] == two[k+size:]
            pieces[i, j] = two[k:k+size]

    joint = []
    cursor = [0]*7
    i, offset = 6, 0
    while True:
        j = cursor[i]
        entry, leave, net = visits[i][j][:3]
        if (i, j) in pieces:
            joint.append((i, entry[0], [offset+x for x in pieces[i, j]]))
        cursor[i] += 1
        offset += net
        if leave is None:
            break
        i += leave[0]
    assert len(joint) == 256 and cursor == list(map(len, visits))
    for stream in (joint, *(list(filter(lambda v: v[0] == i, joint)) for i in (1, 5))):
        half = len(stream)//2
        assert half == (128 if stream is joint else 64)
        for (i, d, a), (j, e, b) in zip(stream[:half], stream[half:], strict=True):
            assert (i, d, len(a)) == (j, e, len(b))
            shifted = [x+154 for x in a]
            assert shifted != b
            assert any(shifted[k:]+shifted[:k] == b for k in range(1, len(a)))


def check_delay(tape, end, p, delay):
    state, ink = 'C', 0
    values = [ink]
    for x in range(end-1, end-p-delay-1, -1):
        old = int(x in tape)
        bit, direction, state = RULE[state][old]
        assert direction == -1
        ink += bit-old
        values.append(ink)
        if x == end-p:
            assert (state, ink) == ('C', 0)
    assert values[:-1] == [values[j % p] for j in range(p+delay)]
    assert values[-1] != values[delay % p]


def entry_cost(p, delay, count, labels, limit):
    """Worst readings and sum over uniform entrance candidates, excluding division."""
    excess = count - labels*limit
    if excess <= 0:
        return 0, 0
    total = (excess+limit)*(p+delay+1) + p*(excess-1)*(excess+2*limit)//2
    return p*excess+delay+1, total


def weighted_frontier(markers, weights, labels, limit):
    """Earliest stopping. Return (worst cap, best weighted sum) at improvements."""
    count = len(weights)
    assert count == len(markers) and labels > 0 and limit > 0
    assert all(w > 0 for w in weights)
    assert all(a < b for a, b in zip([0] + list(markers), markers))
    excess = count - labels*limit
    if excess <= 0:
        return [(0, 0)]
    frontier = []
    for j in range(excess-1, count-limit):
        early = sorted(w*t for w, t in zip(weights[:j], markers[:j]))
        late = sorted(weights[j+1:])
        cost = sum(early[:excess-1]) + markers[j]*(weights[j] + sum(late[:limit]))
        if not frontier or cost < frontier[-1][1]:
            frontier.append((markers[j], cost))
    return frontier


def prefix_cost(words, weights, labels, limit, cap):
    """Minimum weighted total with fixed labels, or infinity if the deadline fails."""
    assert len(words) == len(weights) and labels > 0 and limit > 0
    assert all(len(w) >= cap for w in words) and cap >= 0
    assert all(w > 0 for w in weights)
    if len(words) <= labels*limit:
        return 0

    # A node keeps its original children, even if their weights coincide.
    kinds = sorted(set(weights))
    kind = {w: i for i, w in enumerate(kinds)}
    zero = (0,)*len(kinds)
    children, counts = [{}], [list(zero)]
    for word, w in zip(words, weights):
        v = 0
        counts[v][kind[w]] += 1
        for h in range(cap):
            y = word[h]
            if y not in children[v]:
                children[v][y] = len(children)
                children.append({})
                counts.append(list(zero))
            v = children[v][y]
            counts[v][kind[w]] += 1

    def profiles(bounds, budget):
        # Never enumerate the full Cartesian product when few can be exempt.
        partial = [((), budget)]
        for bound in bounds:
            partial = [(p+(n,), left-n) for p, left in partial
                       for n in range(min(bound, left)+1)]
        return [p for p, _ in partial]

    inf = float('inf')
    tables = {}
    for v in reversed(range(len(children))):
        total = sum(counts[v])
        weight = sum(n*w for n, w in zip(counts[v], kinds))
        options = profiles(counts[v], (labels-1)*limit)
        node = {}
        # pool[r] includes the cost of the next read by all continuing candidates.
        pool = {}
        if children[v]:
            for r in range(1, labels+1):
                merged = {zero: 0}
                for child in children[v].values():
                    combined = {}
                    for x, base in merged.items():
                        for y, add in tables[child][r].items():
                            z = tuple(i+j for i, j in zip(x, y))
                            if sum(z) <= (labels-r)*limit:
                                combined[z] = min(combined.get(z, inf), base+add)
                    merged = combined
                pool[r] = [(z, cost+weight-sum(n*w for n, w in zip(z, kinds)))
                           for z, cost in merged.items()]
        for a in range(1, labels+1):
            row = {}
            for e in options:
                excluded = sum(e)
                if excluded > (labels-a)*limit:
                    continue
                if total-excluded <= a*limit:
                    row[e] = 0
                    continue
                best = inf
                for r in range(1, a+1):
                    target = excluded + (a-r)*limit
                    for z, cost in pool.get(r, ()):
                        if sum(z) == target and all(i <= j for i, j in zip(e, z)):
                            best = min(best, cost)
                if best < inf:
                    row[e] = best
            node[a] = row
        tables[v] = node
        for child in children[v].values():
            del tables[child]
    return tables[0][labels].get(zero, inf)


def first_read_mass(words, weights, labels, limit, cap):
    """Minimum weight still waiting after the free label, under the deadline."""
    if len(words) <= labels*limit:
        return 0
    groups = {}
    for word, weight in zip(words, weights, strict=True):
        groups.setdefault(tuple(word[:cap]), []).append(weight)
    groups = [sorted(group) for group in groups.values()]
    best = float('inf')
    for reserved in range(labels):
        slots = (labels-reserved)*limit
        need = len(words)-reserved*limit
        pool = sorted(w for group in groups for w in group[:slots])
        if len(pool) >= need:
            best = min(best, sum(pool[:need]))
    return best


def rounded_cost(words, weights, labels, limit, cap, precision):
    """Upper estimate within 1 + 1/precision. Exact integer arithmetic."""
    assert len(words) == len(weights) and labels > 0 and limit > 0
    assert cap >= 0 and all(len(w) >= cap for w in words)
    assert isinstance(precision, int) and precision >= 1
    assert all(isinstance(w, int) and w > 0 for w in weights)
    mass = first_read_mass(words, weights, labels, limit, cap)
    if mass in (0, float('inf')):
        return mass
    from fractions import Fraction
    ratio = Fraction(2*precision+1, 2*precision)
    ceiling = 2*cap*mass+1
    grid = [Fraction(mass, 2*precision*len(words)*cap)]
    while grid[-1] < ceiling:
        grid.append(min(ceiling, grid[-1]*ratio))
    from bisect import bisect_left
    rounded = [grid[bisect_left(grid, min(w, ceiling))] for w in weights]
    return prefix_cost(words, rounded, labels, limit, cap)


def sibling_bound(counts, labels, limit):
    """Counts in binary lexicographic order at the first sufficient depth."""
    width = len(counts)
    size, cap = sum(counts), labels*limit
    assert width >= 2 and not width & (width-1)
    assert width*cap//2 < size <= width*cap
    parents = list(zip(counts[::2], counts[1::2]))
    bound = size*width.bit_length() - width*cap
    bound += sum((-x-y) % limit for x, y in parents)
    if width == 2:
        return bound, int(max(counts) > cap)

    def tight(left, right):
        if max(*left, *right) > cap:
            return False
        poor, other = sorted((left, right), key=sum)
        if sum(poor) >= cap:
            return True
        spare = cap-limit
        take = sum(poor)-spare
        if take <= 0:
            return False
        for pair, quota in ((poor, take), (other, limit-take)):
            total = sum(pair)
            if total-quota < spare or (total-1) % limit + 1 > quota:
                return False
            if sum(max(0, x-spare) for x in pair) > quota:
                return False
        return True

    return bound, sum(not tight(a, b) for a, b in zip(parents[::2], parents[1::2]))


def deep_bound(words, labels, limit):
    """Equal-length binary histories, including duplicate histories."""
    cap = labels*limit
    if len(words) <= cap:
        return 0
    h = ((len(words)-1)//cap).bit_length()
    depth = len(words[0])
    assert all(len(w) == depth and set(w) <= {'0', '1'} for w in words)
    if depth < h:
        return float('inf')
    counts = Counter(w[:h] for w in words)
    base, bad = sibling_bound([counts[format(i, f'0{h}b')] for i in range(1 << h)],
                              labels, limit)
    # Replace the single charge for each overloaded sibling pair.
    bad -= len({v[:max(0, h-2)] for v, n in counts.items() if n > cap})
    assert bad >= 0
    total = base + bad
    for j in range(h, depth):
        children = Counter(w[:j+1] for w in words)
        for v, n in counts.items():
            if n > cap:
                total += n-cap
                if v+'0' not in children or v+'1' not in children:
                    total += limit
        counts = children
    return total if max(counts.values()) <= cap else float('inf')


def check_integer_windows():
    def orbit(x, depth):
        yield x
        for _ in range(depth):
            x = x//2 if x % 2 == 0 else (3*x+1)//2
            yield x

    def history(x, depth):
        return ''.join(str(y % 2) for y in orbit(x, depth-1))

    def representative(bits):
        start = 0
        for i, bit in enumerate(bits):
            if list(orbit(start, i))[-1] % 2 != bit:
                start += 1 << i
        return start or 1 << len(bits)

    # All phases full. Test the endpoint where the two objectives separate.
    for m in (2, 4, 5, 6, 9):
        x = ('0'*(m-1)+'1')*2+'0'
        block = x[1:]+x[0]
        p = len(block)
        for extra in sorted({0, max(0, (m-4)//2), m//2}):
            length = 3*p-1+extra
            bits = [int(block[i % p]) ^ int(i == length) for i in range(length+1)]
            start = representative(bits)
            tape = history(start, length+2*p)
            assert list(map(int, tape[:length+1])) == bits
            words = [tape[i:i+length+1] for i in range(2*p)]
            baseline = 6*m*m+4*m
            assert prefix_cost(words, [1]*len(words), 2, 1, 2*m-1) == float('inf')
            for cap in (2*m, 2*m+1+extra, 2*m+2+extra, length+1):
                saving = max(0, m-4-2*extra) if cap >= 2*m+2+extra else 0
                assert prefix_cost(words, [1]*len(words), 2, 1, cap) == baseline-saving

    # Exhaust short templates, including nonprimitive words for peak bounds.
    from itertools import product
    for period in range(1, 6):
        for block in product((0, 1), repeat=period):
            for length in (3*period, 5*period+1, 9*period+2):
                bits = [block[i % period] ^ int(i == length) for i in range(length+1)]
                start = representative(bits)
                xs = list(orbit(start, length))
                assert [x % 2 for x in xs] == bits
                assert all(a < b for a, b in zip(xs, orbit(start+(1 << (length+1)), length)))
                diff = xs[period]-xs[0]
                assert abs(diff) % (1 << (length-period+1)) == 1 << (length-period)
                envelope = 0
                for j, value in enumerate(xs):
                    scale = (1 << (length-j))*3**sum(bits[:j])
                    assert scale <= value*(1 << (2*period)) and value < 3*scale
                    envelope = max(envelope, scale)
                    peak = max(xs[:j+1])
                    assert envelope <= peak*(1 << (2*period)) and peak < 3*envelope
                    if j >= period:
                        edge = xs[j-period+1:j+1] if diff > 0 else xs[:period]
                        assert peak == max(edge)
                        assert (value-xs[j-period])*(1 << (j-period)) == diff*3**sum(bits[:j-period])

    for k in (0, 1, 3, 11, 35):
        sparse = [history(x, k+3) for x in (1, 2, 2**(k+2), 2**(k+3))]
        assert deep_bound(sparse, 1, 1) == 9+2*k == prefix_cost(sparse, [1]*4, 1, 1, k+3)
        for count, labels, limit in ((4, 1, 1), (7, 2, 2), (9, 3, 1)):
            for odd in (1, 5):
                words = [history(odd << (k+i), k+count) for i in range(count)]
                worst, cost = entry_cost(1, k-1, count, labels, limit)
                assert prefix_cost(words, [1]*count, labels, limit, worst) == cost
                assert prefix_cost(words, [1]*count, labels, limit, worst-1) == float('inf')
                assert prefix_cost(words, [1]*count, labels, limit, k+count) == cost

    # A repeated parity block followed by one differing bit.
    for block, base in (('0', 0), ('1', -1), ('10', 1), ('01', 2)):
        period = len(block)
        for limit in (1, 2, 3):
            count = (limit+1)*period+1
            for length in (count+period-1, count+period+7):
                start = (1 << length)+base
                tape = history(start, length+count)
                expected = (block*(length+1))[:length+1]
                assert tape[:length] == expected[:length] and tape[length] != expected[length]
                words = [tape[i:i+length+1] for i in range(count)]
                worst = length+1-limit*period
                total = (count*(length+1)-count*(count-1)//2
                         -period**2*limit*(limit+1)//2)
                assert prefix_cost(words, [1]*count, 1, limit, worst) == total
                assert prefix_cost(words, [1]*count, 1, limit, worst-1) == float('inf')

    # Shared labels across rotations. Compare with the full prefix tree.
    for block in ('0', '10', '001', '1011'):
        p = len(block)
        rotations = [block[i:]+block[:i] for i in range(p)]
        depths = [next(j for j in range(p+1)
                       if sum(y[:j] == x[:j] for y in rotations) == 1)
                  for x in rotations]
        for b, m in ((2, 1), (2, 2), (3, 1)):
            for n in (b*m*p, b*m*p+1, (b*m+1)*p):
                for length in (n+p-1, n+2*p):
                    tape = (block*(length+1))[:length]+str(1-int(block[length % p]))
                    words = [(tape[i:]+'0'*i) for i in range(n)]
                    upper = loss = 0
                    for r, depth in enumerate(depths):
                        size = len(words[r::p])
                        common = length-r-(size-1)*p
                        zero = size if size == b*m else (b-1)*m
                        _, local = entry_cost(p, common-p, size, b, m)
                        upper += local+zero*depth
                        loss += zero*max(0, 2*depth-common)
                    worst = length+1-b*m*p if n > b*m*p else max(depths)
                    cost = prefix_cost(words, [1]*n, b, m, length+1)
                    assert upper-loss <= cost <= upper
                    assert prefix_cost(words, [1]*n, b, m, worst) <= upper
                    if worst:
                        assert prefix_cost(words, [1]*n, b, m, worst-1) == float('inf')
    assert prefix_cost(['10', '01', '10'], [1]*3, 2, 1, 2) == 2


def check_siblings():
    from random import Random
    rng = Random(158)
    def check(counts, labels, limit):
        bound, bad = sibling_bound(counts, labels, limit)
        h = len(counts).bit_length()-1
        words = [format(i, f'0{h}b')+format(j, '05b')
                 for i, count in enumerate(counts) for j in range(count)]
        cost = prefix_cost(words, [1]*len(words), labels, limit, h+5)
        assert (cost == bound) == (bad == 0)
        assert bound+bad <= deep_bound(words, labels, limit) <= cost
        return bound, bad, cost

    for labels, limit in ((1, 1), (2, 1), (2, 2), (2, 3), (3, 2)):
        for h in range(1, 5):
            cap = labels*limit
            for _ in range(30):
                counts = [rng.randrange(cap+2) for _ in range(1 << h)]
                if cap << (h-1) < sum(counts) <= cap << h:
                    check(counts, labels, limit)
    assert check([1,2,2,3,2,3,2,3], 2, 2) == (44, 0, 44)
    assert check([1,2,1,4,2,3,2,3], 2, 2) == (44, 1, 45)
    assert check([1]+[0]*7+[1]*8, 1, 1) == (29, 2, 33)


def check_general_observation():
    """Independent literal label enumeration, including unresolved terminal ties."""
    from itertools import product
    # Identical totals need not give identical costs. Equal weights do not
    # license erasing which next symbol each candidate produces.
    split = ('0', '1', '2')
    assert prefix_cost(split, (4, 1, 1), 2, 1, 1) == 2
    assert prefix_cost(split, (2, 2, 2), 2, 1, 1) == 4
    assert prefix_cost(('0','0','0','1'), [1]*4, 2, 1, 1) == float('inf')
    assert prefix_cost(tuple((i,) for i in range(256)), [1]*256, 4, 1, 1) == 253
    paired = ('00', '01', '02', '10', '11')
    assert prefix_cost(paired, (9,9,1,1,1), 2, 1, 2) == 24
    assert prefix_cost(paired, (9,1,1,9,1), 2, 1, 2) == 23
    cases = [
        (paired, 2, 1),
        (('00', '01', '10', '11'), 2, 1),
        (('000', '001', '010', '011', '100', '100', '111'), 3, 2),
        (('000', '001', '010', '100', '101', '110'), 3, 1),
        (('00', '00', '00', '01', '10'), 2, 1),
        (('00', '00', '00', '01', '10', '11', '11'), 3, 2),
    ]
    for words, labels, limit in cases:
        size, depth = len(words), len(words[0])
        profiles = {}
        for tags in product(range(labels), repeat=size):
            if tags[0]:
                continue  # rename only
            times = [float('inf')]*size
            for h in range(depth+1):
                keys = list(zip(tags, (w[:h] for w in words)))
                freq = Counter(keys)
                for i, key in enumerate(keys):
                    if freq[key] <= limit:
                        times[i] = min(times[i], h)
            profiles[tags] = times
        samples = [[1]*size, list(range(size, 0, -1)), [1+i%2 for i in range(size)]]
        if words == paired:
            samples.extend([(9,9,1,1,1), (9,1,1,9,1)])
        samples.append([10**80] + [i*i for i in range(1, size)])
        for weights in samples:
            for cap in range(depth+1):
                expected = min((sum(w*t for w, t in zip(weights, ts))
                                for ts in profiles.values() if max(ts) <= cap),
                               default=float('inf'))
                args = words, weights, labels, limit, cap
                assert prefix_cost(*args) == expected
                mass = min((sum(w for w, t in zip(weights, ts) if t)
                            for ts in profiles.values() if max(ts) <= cap),
                           default=float('inf'))
                assert first_read_mass(*args) == mass
                for precision in (1, 5):
                    estimate = rounded_cost(*args, precision)
                    assert expected <= estimate and precision*estimate <= (precision+1)*expected
        if limit == 1 and size == 2*labels:
            assert min(map(sum, profiles.values())) == size
            assert min(sum(ts) for tags, ts in profiles.items()
                       if 1 in Counter(tags).values()) == size+1
            assert all(len(set(tags)) == labels and set(ts) == {1}
                       for tags, ts in profiles.items() if sum(ts) == size)


def check_weighted(times, weights, labels, limit, worst, markers):
    """Compare all fixed assignments with the proposed simultaneous optimum."""
    count = len(weights)
    cut = count-labels*limit
    if cut <= 0:
        assert weighted_frontier(markers, weights, labels, limit) == [(0, 0)]
        return
    quota = (labels-1)*limit
    tail = sorted(weights[cut:], reverse=True)
    selected = sum(tail[:quota])
    deadlines = sorted({0, worst, *(t for row in times for t in row)})
    best = [sum(weights)]*len(deadlines)
    constrained = best.copy()
    attainable = False
    target, envelope = [], []
    for h in deadlines:
        # A candidate with its own first deviation already observed is unique.
        left = [w for j, w in enumerate(weights) if h < markers[j]]
        target.append(sum(left)-selected if h < worst else 0)
        envelope.append(sum(sorted(left, reverse=True)[quota:]) if h < worst else 0)
    for row in times:
        waiting = [sum(w for w, t in zip(weights, row) if t > h) for h in deadlines]
        best = list(map(min, best, waiting))
        if max(row) == worst:
            constrained = list(map(min, constrained, waiting))
            attainable |= waiting == target
    assert best == envelope
    assert attainable and constrained == target
    assert (best == target) == (selected == sum(sorted(weights, reverse=True)[:quota]))
    # Reuse the same exhaustive stopping vectors for all worst-time caps.
    by_time = {}
    for row in times:
        cost = sum(t*w for t, w in zip(row, weights))
        cap = max(row)
        by_time[cap] = min(cost, by_time.get(cap, cost))
    exact = []
    for cap, cost in sorted(by_time.items()):
        if not exact or cost < exact[-1][1]:
            exact.append((cap, cost))
    assert exact == weighted_frontier(markers, weights, labels, limit)
    return exact[-1][1]


def check_entry_cost():
    from itertools import product

    word, _, delay = SCANS[1]
    width = len(word)
    # Exhaust all assignments on small marker traces. At time t all unmarked
    # candidates with the same label still agree, while marked ones are unique.
    for count in range(1, 8):
        for labels in range(1, 4):
            for limit in range(1, 4):
                expected = entry_cost(width, delay, count, labels, limit)
                attainable = False
                assignments = set()
                for tags in product(range(labels), repeat=count):
                    times = []
                    for i, tag in enumerate(tags):
                        for j in range(i+2):
                            if j > i or tags[j:].count(tag) <= limit:
                                times.append(width*j + delay + 1 if j else 0)
                                break
                    assignments.add(tuple(times))
                    actual = max(times), sum(times)
                    assert all(a >= b for a, b in zip(actual, expected))
                    attainable |= actual == expected
                assert attainable
                markers = [width*j+delay+1 for j in range(1, count+1)]
                for weights in product((1, 2), repeat=count):
                    check_weighted(assignments, weights, labels, limit, expected[0], markers)
                if (count, labels, limit) == (3, 2, 1):
                    for weights, optimum in [((3, 2, 1), 45), ((10, 9, 1), 143)]:
                        assert check_weighted(assignments, weights, labels, limit, expected[0], markers) == optimum
    assert entry_cost(width, delay, ENTRY_SIZE-96+1, 1, 1)[0] == 1583522171


def verify(n, size):
    head, ones, starts = configuration(n, size)
    final_head, final_ones, ends = configuration(n+1, size)
    copies = (n, size, n)
    cuts = []
    for a, b, (word, offset, delay), count, shift in zip(
            starts, ends, SCANS, copies, (-102, -64, -64)):
        width = len(word)
        lo = a + offset*width
        hi = lo + width
        assert b-a == shift and b <= lo < hi <= b + (count + (word != X))*width
        assert a <= lo < hi <= a + count*width
        cuts.extend((lo, hi))
        # First arrival from the right: these cells are still untouched.
        left_limit = (-363-102*n, starts[1]-len(P), starts[1]+size*len(X))[len(cuts)//2-1]
        assert lo-delay >= left_limit
        check_delay(ones, hi, width, delay)
    assert sorted(set(cuts)) == cuts and min(head, final_head) >= cuts[-1]
    records = [[] for _ in cuts]
    steps = [0]*7
    initial = [0]*7
    for x in ones:
        initial[bisect_right(cuts, x)] += 1
    assert initial[1::2] == [18, 1, 290]
    # Twice the change in local ink, minus crossings at the left boundary
    # counted in either direction, plus crossings on the right boundary.
    residual = [0]*7
    low = [0]*7
    high = [0]*7
    state = 'B'
    segment = 6
    last_entry = [None]*7
    turns = [0]*7
    duration = 384*size + 167034 + 119808*n
    visits = [[] for _ in range(7)]
    entry = None
    net = lo = hi = ticks = first = 0
    baseline = len(ones)
    local, direct = {}, {}
    words = {1: [], 5: []}
    word = []
    earliest = None
    for elapsed in range(1, duration+1):
        before = head in ones
        delta = len(ones)-baseline
        direct[delta] = direct.get(delta, 0)+1
        if segment in words:
            word.append(net)
        local[net] = local.get(net, 0)+1
        rule = RULE[state][before]
        assert rule is not None
        bit, move, state = rule
        if bit:
            ones.add(head)
        else:
            ones.discard(head)
        ticks += 1
        net += bit-before
        if net < lo:
            lo = net
        if net > hi:
            hi, first = net, ticks
        assert 0 <= len(ones)-baseline <= 310
        if earliest is None and len(ones)-baseline == 310:
            earliest = elapsed
        steps[segment] += 1
        residual[segment] += 2*(bit-before)
        head += move
        dest = bisect_right(cuts, head)
        if dest != segment:
            i = min(segment, dest)
            event = (move, state)
            visits[segment].append((entry, event, net, lo, hi, ticks, first, local))
            if segment in words:
                words[segment].append(word)
                word = []
            local = {}
            entry = event
            net = lo = hi = ticks = first = 0
            records[i].append((move, state))
            residual[i] += 1
            residual[i+1] -= 1
            if segment % 2:
                assert residual[segment] == 0
                turns[segment] += last_entry[segment] == i
            last_entry[dest] = i
        for j in (segment, dest) if dest != segment else (segment,):
            low[j] = min(low[j], residual[j])
            high[j] = max(high[j], residual[j])
        segment = dest
    assert (state, head, ones) == ('B', final_head, final_ones)
    assert sum(residual) == 616
    for j in (1, 3, 5):
        assert records[j-1] == records[j]
    assert [len(r) for r in records] == [198, 198, 192, 192, 192, 192]
    assert steps[1::2] == [7296, 384, 112512]
    assert turns[1::2] == [70, 0, 64]
    # First sweep enters each untouched copy from the right in C.
    for i, (word, _, _) in zip((1, 3, 5), SCANS, strict=True):
        width = len(word)
        enter, leave, change, _, _, sweep_ticks, _, _ = visits[i][0]
        assert enter == leave == (-1, 'C') and sweep_ticks == width and change == 0
    assert low == [-1, -5, -17, -1, -3, -3, 0]
    assert high == [301, 5, 5, 3, 5, 5, 328]
    assert sum(low[::2]) + min(low[1::2]) == -26
    assert sum(high[::2]) + max(high[1::2]) == 644
    visits[6].append((entry, None, net, lo, hi, ticks, first, local))
    assert list(map(len, visits)) == [99, 198, 195, 192, 192, 192, 97]
    assert merge(visits) == [(None, None, 308, 0, 310, duration, earliest, direct)]
    print(n, size, duration, earliest)
    check_insertions(visits, words)
    return visits


def check_powers(visits):
    # The fixed itinerary makes the time coordinates of a merge linear.
    for i in (1, 3, 5):
        block = visits[i]
        twice = merge([block, block])
        assert (shape(twice) != shape(block)) == (i == 1)
        base = twice if i == 1 else block
        following = merge([base, block])
        third = merge([following, block])
        assert difference(third, following) == difference(following, base)
        assert third == merge([base, block, block])

    def joined(k, m):
        parts = visits[:1] + [visits[1]]*(1+k) + visits[2:3]
        parts += [visits[3]]*(1+m) + visits[4:5]
        parts += [visits[5]]*(1+k) + visits[6:]
        [row] = merge(parts)
        assert row[:7] == (None, None, 308, 0, 310,
                       1162362 + 119808*k + 384*m, 1131649 + 116752*k + 370*m)
        return row

    for k in range(3):
        for m in range(2):
            joined(k, m)
    return joined


def check_half_turn(visits, changes, rows):
    """Test the ordered pairing before folding, keeping the two blocks separate."""
    cursor = [0]*7
    segment, offset = 6, 0
    streams = {i: [] for i in changes}
    joint = []
    while True:
        pos = cursor[segment]
        entry, leave, net = visits[segment][pos][:3]
        cursor[segment] += 1
        if segment in changes and changes[segment][pos]:
            terms = changes[segment][pos]
            assert all(c > 0 for c in terms.values())
            bins = tuple(sorted((offset+j, c) for j, c in terms.items()))
            assert all(0 <= j <= 310 for j, _ in bins)
            assert entry == leave and net == 0
            item = (segment, entry, bins)
            streams[segment].append(item)
            if segment != 3:
                joint.append(item)
        offset += net
        if leave is None:
            break
        segment += leave[0]
    assert cursor == list(map(len, visits)) and offset == 308

    totals = {}
    for i, stream in streams.items():
        total = [0]*311
        for _, _, bins in stream:
            for j, c in bins:
                total[j] += c
        totals[i] = total
        folded = [sum(total[j::308]) for j in range(308)]
        period = next(p for p in range(1, 309) if folded[p:]+folded[:p] == folded)
        assert period == (308 if i == 3 else 154)
        if i == 3:
            assert len(stream) == 192
            def counts(shift):
                return Counter(tuple(sorted(((j+shift) % 308, c) for j, c in bins))
                               for _, _, bins in stream)
            assert sum((counts(0)-counts(154)).values()) == 102
        else:
            assert len(stream) == 128
            assert sum(a[1] == b[1] for a, b in zip(stream, stream[64:])) == (24 if i == 1 else 32)
    assert len(joint) == 256
    for (i, entry, bins), (j, other, shifted) in zip(joint, joint[128:]):
        assert (i, entry[0]) == (j, other[0])
        assert tuple((x+154, c) for x, c in bins) == shifted
    assert all((totals[1][j]+totals[5][j], totals[3][j]) == (a, b)
               for j, (_, a, b) in enumerate(rows))
    print('128 ordered pairs; separate periods P=154 X=308 Q=154')


def check_occupations(visits, joined):
    # Signed differences: Counter subtraction would discard negative entries.
    def diff(a, b):
        assert [r[:3] for r in a] == [r[:3] for r in b]
        return [{j: x[7].get(j, 0) - y[7].get(j, 0)
                 for j in x[7].keys() | y[7].keys()
                 if x[7].get(j, 0) != y[7].get(j, 0)}
                for x, y in zip(a, b)]

    changes = {}
    for i in (1, 3, 5):
        block = visits[i]
        twice = merge([block, block])
        thrice = merge([twice, block])
        changes[i] = diff(twice, block)
        assert diff(thrice, twice) == changes[i]

    base = joined(0, 0)[7]
    x, y = joined(1, 0)[7], joined(0, 1)[7]
    assert set(base) == set(x) == set(y) == set(range(311))
    rows = [(base[j], x[j]-base[j], y[j]-base[j]) for j in range(311)]
    assert all(r > 0 and a >= 0 and b >= 0 for r, a, b in rows)
    assert [sum(col) for col in zip(*rows)] == [1162362, 119808, 384]
    assert rows[0] == (8, 0, 0) and rows[310] == (1510, 150, 1)
    rare = [r for r, a, b in rows if not a and not b]
    assert len(rare) == sum(a == 0 for _, a, _ in rows) == 115
    assert sum(rare) == 18686
    data = 'increment,base,n_slope,N_slope\n' + ''.join(
        f'{i},{r},{a},{b}\n' for i, (r, a, b) in enumerate(rows))
    assert Path(__file__).with_name('a6-occupation.csv').read_text(encoding='ascii') == data

    # Absolute ink, grouped by the 308-unit baseline increment.
    slopes = [a for _, a, _ in rows[:308]]
    for j in range(3):
        slopes[j] += rows[308+j][1]
    assert sum(a == 0 for a in slopes) == 112
    assert slopes[:154] == slopes[154:]
    assert [j for j, a in enumerate(slopes) if a == max(slopes)] == [93, 247]
    assert max(slopes) == 988
    assert rows[3] == (48, 0, 0)
    assert rows[154] == (8748, 924, 2)
    assert rows[0][0] + rows[308][0] - rows[308][1] == 8380
    assert rows[308] == (9296, 924, 4)
    print('311 exact bins, 115 zero-frequency offsets, absolute slope period 154')
    check_half_turn(visits, changes, rows)
    return rows


def wrong_state():
    # Changing just B to A destroys this return.
    head, ones, _ = configuration(8, 96)
    state = 'A'
    baseline = len(ones)
    reached = set()
    for _ in range(1162362):
        reached.add(len(ones)-baseline)
        bit, move, state = RULE[state][head in ones]
        if bit:
            ones.add(head)
        else:
            ones.discard(head)
        head += move
    assert reached == set(range(281))
    assert (state, head, ones) != ('B', *configuration(9, 96)[:2])


if __name__ == '__main__':
    assert 384*ENTRY_SIZE + 167034 + 119808*8 == 304037417082
    assert 7296 + 112512 == 2*59904 == 119808
    check_entry_cost()
    check_general_observation()
    check_siblings()
    check_integer_windows()
    visits = verify(8, 96)
    joined = check_powers(visits)
    rows = check_occupations(visits, joined)
    for n, size in [(11, 117), (16, 103)]:
        [actual] = merge(verify(n, size))
        assert actual == joined(n-8, size-96)
        assert actual[7] == {j: r + (n-8)*a + (size-96)*b
                             for j, (r, a, b) in enumerate(rows)}
    wrong_state()
