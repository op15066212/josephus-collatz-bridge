"""Independently replay the finite inputs of ForwardSeatCycleBound.lean.

Run from the public repository: python -B scripts/check-seat-cycle-floor.py
These checks do not test whether a cycle exists at the arithmetic boundary.
"""

from math import comb

def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def slowest_to_one(starts, fuel):
    slowest = (0, 0)
    for start in starts:
        x = start
        for depth in range(fuel + 1):
            if x == 1:
                slowest = max(slowest, (depth, start))
                break
            x = step(x)
        else:
            raise AssertionError(("failed to reach 1", start, fuel))
    return slowest


def slowest_first_drop(starts, fuel):
    slowest = (0, 0)
    for start in starts:
        x = start
        for depth in range(1, fuel + 1):
            x = step(x)
            if x < start:
                slowest = max(slowest, (depth, start))
                break
        else:
            raise AssertionError(("failed to drop", start, fuel))
    return slowest


def first_not_excluded(floor, depth_limit):
    q = 0
    for depth in range(1, depth_limit + 1):
        # Increasing q weakens the floor inequality at fixed depth.
        while 3 ** (q + 1) < 2**depth:
            q += 1
        if (3 * floor + 1) ** q >= 2**depth * floor**q:
            return depth, q
    return None


def lowest_mask8():
    kept = []
    for r in range(256):
        x = r
        q = 0
        for j in range(1, 9):
            q += x % 2
            x = step(x)
            if x <= r and 3**q < 2**j:
                break
        else:
            kept.append(r)
    return kept


def lift_descent_threshold(r, horizon):
    """Return the least lift with a drop anywhere in the finite horizon."""
    y = r
    q = 0
    eligible = []
    for k in range(1, horizon + 1):
        q += y % 2
        y = step(y)
        gap = 2**k - 3**q
        if gap > 0:
            rate = gap * 2 ** (horizon - k)
            eligible.append(max(0, (y - r) // rate + 1))
    return min(eligible, default=None)


def has_drop(start, horizon):
    x = start
    for _ in range(horizon):
        x = step(x)
        if x < start:
            return True
    return False


def verify_lift_thresholds():
    count = 0
    for horizon in range(11):
        for r in range(2**horizon):
            cut = lift_descent_threshold(r, horizon)
            for lift in (0, 1, 2, 17):
                assert has_drop(r + 2**horizon * lift, horizon) == (cut is not None and cut <= lift), (
                    horizon, r, lift, cut
                )
                count += 1
    return count


def verify_odd_progression_counts():
    rows = []
    for n in (1, 2):
        horizon = 8 * n
        size = 2**horizon
        for start, stride in ((147, 1), (251, 3), (256, 1), (4096, 5)):
            count = sum(not has_drop(start + stride * i, horizon) for i in range(size))
            if count * (2 * 8192**n) > 6561**n * size:
                raise AssertionError(("progression count", start, stride, n, count))
            if n == 1 and (start, stride) == (256, 1) and count != 19:
                raise AssertionError(("exact aligned count", count))
            rows.append((start, stride, horizon, count))
    for horizon in (1, 8, 16, 40, 128):
        # A long all-odd word can occur even above the floor.
        witness = 149 * 2**horizon - 1
        if has_drop(witness, horizon):
            raise AssertionError(("unexpected all-odd drop", witness, horizon))
    return rows


def verify_weighted_windows():
    checks = 0
    for horizon in range(9):
        size = 2**horizon
        binomial = [comb(horizon, q) for q in range(horizon + 1)]
        for start, stride in ((0, 1), (147, 3), (251, 5)):
            histogram = [0] * (horizon + 1)
            for i in range(size):
                x = start + stride * i
                odds = 0
                for _ in range(horizon):
                    odds += x % 2
                    x = step(x)
                histogram[odds] += 1
            if histogram != binomial:
                raise AssertionError(("parity histogram", horizon, start, stride, histogram))
            for even, odd in ((0, 0), (0, 1), (1, 2), (10, 17), (13, 1)):
                mass = sum(c * even ** (horizon - q) * odd**q for q, c in enumerate(histogram))
                if mass != (even + odd) ** horizon:
                    raise AssertionError(("weighted mass", histogram, even, odd))
                checks += 1
    for n in (1, 2, 3, 8, 16):
        # Independent binomial tail capacity, not a measured orbit count.
        horizon = 27 * n
        tail = sum(comb(horizon, q) for q in range(17 * n + 1, horizon + 1))
        if tail * 17 * 5**n > 10 * 2**n * 2**horizon:
            raise AssertionError(("binomial capacity", n, tail))
    return checks


def verify_first_contraction_windows():
    def first_contraction(x, horizon):
        gain = 1
        for k in range(1, horizon + 1):
            if x % 2:
                gain *= 3
            x = step(x)
            if gain < 2**k:
                return k
        return None

    def first_drop(start, horizon):
        x = start
        for k in range(1, horizon + 1):
            x = step(x)
            if x < start:
                return k
        return None

    checks = 0
    for horizon in range(11):
        cutoff = (horizon + 2) // 3
        for r in range(2**horizon):
            contraction = first_contraction(r, horizon)
            threshold = lift_descent_threshold(r, horizon)
            if (threshold is None) != (contraction is None) or (threshold is not None and threshold > cutoff):
                raise AssertionError(("threshold classifier", horizon, r, threshold, contraction))
            for t in (cutoff, cutoff + 1, cutoff + 73):
                x = r + 2**horizon * t
                if first_drop(x, horizon) != contraction:
                    raise AssertionError(("first contraction versus first drop", x, horizon, contraction))
                checks += 1
    if first_contraction(1, 2) != 2 or first_drop(1, 2) is not None:
        raise AssertionError("missing small-height boundary case")
    return checks


def verify_prefix_count_rows():
    def explicit_words(horizon):
        counts = [0] * (horizon + 1)

        def visit(depth, q, gain):
            if depth == horizon:
                counts[q] += 1
                return
            modulus = 2 ** (depth + 1)
            if gain >= modulus:
                visit(depth + 1, q, gain)
            if 3 * gain >= modulus:
                visit(depth + 1, q + 1, 3 * gain)

        visit(0, 0, 1)
        return counts

    def orbit_histogram(horizon, start, stride):
        size = 2**horizon
        counts = [0] * (horizon + 1)
        for x in range(start, start + stride * size, stride):
            y = x
            q = 0
            for _ in range(horizon):
                q += y % 2
                y = step(y)
                if y < x:
                    break
            else:
                counts[q] += 1
        return counts

    results = []
    for horizon, expected in ((8, 19), (16, 2114), (24, 286581)):
        words = explicit_words(horizon)
        if sum(words) != expected:
            raise AssertionError(("prefix word count", horizon, words))
        if horizon <= 16:
            minimum = (horizon * 2**horizon + 2) // 3
            aligned = 2**horizon * ((horizon + 2) // 3)
            for start, stride in ((aligned, 1), (minimum, 3), (minimum + 1, 17)):
                if words != orbit_histogram(horizon, start, stride):
                    raise AssertionError(("odd-stride histogram", horizon, start, stride))
        results.append((horizon, sum(words)))
    if sum(orbit_histogram(1, 2, 2)) != 0 or sum(orbit_histogram(2, 1, 1)) != 2:
        raise AssertionError("expected failure of exact count outside its hypotheses")
    low_blocks = 0
    for horizon in range(13):
        words = explicit_words(horizon)
        for start in (0, 1, 2, 3):
            for stride in (1, 3, 17):
                expected = words.copy()
                expected[0] += int(start == 0 and horizon >= 1)
                if horizon >= 2 and (start == 1 or (start == 0 and stride == 1)):
                    expected[(horizon + 1) // 2] += 1
                got = orbit_histogram(horizon, start, stride)
                if got != expected:
                    raise AssertionError(("terminal correction", horizon, start, stride, got, expected))
                low_blocks += 1

    first_drop_blocks = 0
    for depth in range(12):
        horizon = depth + 1
        expected = [
            count if 3**q < 2**horizon else 0
            for q, count in enumerate(explicit_words(depth))
        ]
        minimum = (horizon * 2**horizon + 2) // 3
        for start, stride in ((minimum, 1), (minimum + 1, 3), (minimum + 2, 17)):
            got = [0] * (depth + 1)
            for x in range(start, start + stride * 2**horizon, stride):
                y = x
                q = 0
                for _ in range(depth):
                    q += y % 2
                    y = step(y)
                    if y < x:
                        break
                else:
                    if step(y) < x:
                        if y % 2 != 0:
                            raise AssertionError(("first drop must end even", horizon, x))
                        got[q] += 1
            if got != expected:
                raise AssertionError(("first-drop histogram", horizon, start, stride, got, expected))
            first_drop_blocks += 1
    seeded_blocks = 0
    for stem in range(1, 5):
        for start in range(2, 18):
            y, count, safe = start, 0, True
            for depth in range(1, stem + 1):
                count += y % 2
                y = step(y)
                safe = safe and 2**depth <= 3**count
            row = [0] * (stem + 1)
            if safe:
                row[count] = 1
            for extra in range(7):
                depth = stem + extra
                for odd_stride in (1, 3, 17):
                    stride = 2**stem * odd_stride
                    got = [0] * (depth + 1)
                    for i in range(2**extra):
                        x = y = start + stride * i
                        q = 0
                        for _ in range(depth):
                            q += y % 2
                            y = step(y)
                            if y < x:
                                break
                        else:
                            got[q] += 1
                    if got != row:
                        raise AssertionError(("seeded histogram", stem, start, extra, stride, got, row))
                    seeded_blocks += 1
                row = [
                    ((row[q] if q < len(row) else 0) + (row[q - 1] if q else 0))
                    if 2**(depth + 1) <= 3**q else 0
                    for q in range(depth + 2)
                ]
    return results, first_drop_blocks, low_blocks, seeded_blocks


def verify_compatible_odd_tails():
    def path(start, count):
        x = start
        for _ in range(count):
            yield x
            x = step(x)

    def endpoint(start, count):
        for _ in range(count):
            start = step(start)
        return start

    def safe(start, count):
        q = 0
        for j, x in enumerate(path(start, count), 1):
            q += x % 2
            if 3**q < 2**j:
                return False
        return True

    count = 0
    for depth in range(9):
        size = 2**depth
        for residue in range(size):
            if not safe(residue, depth):
                continue
            d = 3**sum(x % 2 for x in path(residue, depth))
            a = endpoint(residue, depth) + 1
            prior = residue
            for extra in range(6):
                modulus = 2**extra
                t = (-a * pow(d, -1, modulus)) % modulus
                y = residue + size * t
                if y % (size * (modulus // 2 or 1)) != prior:
                    raise AssertionError(("odd-tail compatibility", depth, residue, extra))
                actual = [
                    x for x in range(residue, size * modulus, size)
                    if all(v % 2 for v in path(endpoint(x, depth), extra))
                ]
                if actual != [y] or not safe(y, depth + extra):
                    raise AssertionError(("odd-tail occurrence", depth, residue, extra, actual))
                prior = y
                count += 1
    mixed = 0
    for depth in range(5):
        for residue in range(2**depth):
            if not safe(residue, depth):
                continue
            p, y = depth, residue
            for stage in range(6):
                before_p, before_y = p, y
                word = [1] * (p + stage + 2) + [0]
                for bit in word:
                    if endpoint(y, p) % 2 != bit:
                        y += 2**p
                    p += 1
                observed = [x % 2 for x in path(endpoint(y, before_p), len(word))]
                if observed != word or y % 2**before_p != before_y or not safe(y, p):
                    raise AssertionError(("mixed continuation", depth, residue, stage))
                high = y + 2**p * ((p + 2) // 3)
                if any(x < high for x in path(high, p + 1)):
                    raise AssertionError(("mixed continuation actual descent", depth, residue, stage))
                candidate = stage - 1
                if candidate >= 0 and candidate % 2**p == y:
                    raise AssertionError(("unexpected natural realization", candidate, stage))
                mixed += 1
    balanced = 0
    for depth in range(6):
        for residue in range(2**depth):
            if not safe(residue, depth):
                continue
            x = residue
            bits = [y % 2 for y in path(x, depth)]
            start_odds = sum(bits)
            for n in range(12):
                p = len(bits)
                diagonal = endpoint(n, p + 3) % 2
                block = (1, 1, 1, 0, 1, 0) if diagonal else (1, 1, 1, 1, 0, 0)
                prev = x
                for i, bit in enumerate(block, p):
                    if endpoint(x, i) % 2 != bit:
                        x += 2**i
                    bits.append(bit)
                horizon = len(bits)
                if x % 2**p != prev or [y % 2 for y in path(x, horizon)] != bits:
                    raise AssertionError(("balanced word was not realized", depth, residue, n))
                if bits[p + 3] == diagonal or sum(bits) != start_odds + 4 * (n + 1):
                    raise AssertionError(("balanced diagonal or gain mismatch", depth, residue, n))
                if any(all(bits[j:j + 5]) for j in range(depth, horizon - 4)):
                    raise AssertionError(("balanced word has a long odd run", depth, residue, n))
                lifted = x + 2**horizon * ((horizon + 2) // 3)
                if not safe(x, horizon) or any(y < lifted for y in path(lifted, horizon + 1)):
                    raise AssertionError(("balanced stage contracts or descends", depth, residue, n))
                balanced += 1
    return count, mixed, balanced


def verify_offset_bound():
    max_threshold = 0
    worst_depth = 0
    contracting_words = 0

    def visit(depth, power, gain, offset):
        nonlocal max_threshold, worst_depth, contracting_words
        if gain < power:
            contracting_words += 1
            threshold = offset // (power - gain) + 1
            if threshold > max_threshold:
                max_threshold, worst_depth = threshold, depth
            return
        if depth < 24:
            visit(depth + 1, 2 * power, gain, offset)
            visit(depth + 1, 2 * power, 3 * gain, 3 * offset + power)

    visit(0, 1, 1, 0)
    if (max_threshold, worst_depth) != (25, 8):
        raise AssertionError(("first contraction envelope", max_threshold, worst_depth))
    for x in range(2, max_threshold):
        y, gain = x, 1
        for depth in range(1, 25):
            if y % 2:
                gain *= 3
            y = step(y)
            if (y < x) != (gain < 2**depth):
                raise AssertionError(("small first contraction", x, depth, y, gain))
            if y < x:
                break
        else:
            raise AssertionError(("small start failed to drop", x))
    return contracting_words


def verify_offset_256():
    max_threshold = 0
    worst_depth = 0
    for depth in range(256):
        power = 2**depth
        q = next(q for q in range(depth + 1) if 3**q >= power)
        gain = 3**q
        if gain >= 2 * power:
            continue
        threshold = q * gain // (3 * (2 * power - gain)) + 1
        if threshold > max_threshold:
            max_threshold, worst_depth = threshold, depth + 1
    if (max_threshold, worst_depth) != (6701, 233):
        raise AssertionError(("offset upper check through 256", max_threshold, worst_depth))

    longest = 0
    for x in range(2, max_threshold):
        y, gain = x, 1
        for k in range(1, 82):
            if y % 2:
                gain *= 3
            y = step(y)
            if (y < x) != (gain < 2**k):
                raise AssertionError(("small-start mismatch through 256", x, k))
            if y < x:
                longest = max(longest, k)
                break
        else:
            raise AssertionError(("small-start replay exhausted", x))
    if longest != 81:
        raise AssertionError(("unexpected small-start stopping maximum", longest))
    return max_threshold - 2


def main():
    slowest = slowest_to_one(range(1, 4096), 150)
    first = first_not_excluded(4096, 233)
    if first != (233, 147) or slowest != (150, 3711):
        raise AssertionError((first, slowest))
    mask = lowest_mask8()
    exact_mask = [r for r in range(256) if lift_descent_threshold(r, 8) is None]
    if mask != exact_mask or lift_descent_threshold(1, 5) != 1:
        raise AssertionError(("exact mask or threshold", mask, exact_mask))
    checked = verify_lift_thresholds()
    print(f"{verify_weighted_windows()} weighted progression totals independently replayed")
    print(f"{verify_first_contraction_windows()} first-contraction windows independently replayed")
    prefix_rows, first_drop_blocks, low_blocks, seeded_blocks = verify_prefix_count_rows()
    for horizon, count in prefix_rows:
        print(f"K={horizon}: {count} surviving prefix classes independently counted")
    print(f"{first_drop_blocks} exact first-drop histograms independently replayed")
    print(f"{low_blocks} low-start histograms independently checked with terminal corrections")
    print(f"{seeded_blocks} even-stride histograms independently checked with a fixed prefix")
    print(f"{verify_offset_bound()} first-contracting words independently checked against the offset bound")
    print(f"{verify_offset_256()} small starts independently replayed for the 256-step offset certificate")
    odd_stages, mixed_stages, balanced_stages = verify_compatible_odd_tails()
    print(f"{odd_stages} compatible odd-tail stages independently replayed")
    print(f"{mixed_stages} compatible mixed-tail stages independently replayed")
    print(f"{balanced_stages} bounded-run diagonal stages independently replayed")
    for start, stride, horizon, count in verify_odd_progression_counts():
        print(f"start={start}, stride={stride}, K={horizon}: {count}/{2**horizon} did not drop")
    candidates = [256 * t + r for t in range(16, 128) for r in mask]
    slowest2 = slowest_to_one(candidates, 200)
    first2 = first_not_excluded(32768, 485)
    if (len(mask), len(candidates), slowest2, first2) != (19, 2128, (194, 26623), (485, 306)):
        raise AssertionError((mask, len(candidates), slowest2, first2))
    # For excluded classes, direct replay on this interval must see a strict drop.
    for start in range(4096, 32768):
        if start % 256 in mask:
            continue
        x = start
        for _ in range(8):
            x = step(x)
            if x < start:
                break
        else:
            raise AssertionError(("excluded class failed to drop", start))
    print(f"4095 starts hit 1; longest prefix {slowest[0]} at start {slowest[1]}")
    print(f"first depth not excluded by the two inequalities at floor 4096: K={first[0]}, q={first[1]}")
    print(f"8-step mask keeps {len(mask)}/256 residues; {len(candidates)} starts replayed to 1")
    print(f"{checked} lifted finite windows independently replayed")
    print(f"first depth not excluded by the two inequalities at floor 32768: K={first2[0]}, q={first2[1]}")

    enlarged = [256 * t + r for t in range(128, 512) for r in mask]
    slowest3 = slowest_to_one(enlarged, 223)
    first3 = first_not_excluded(131072, 1539)
    low = 2**1054 <= 3**665
    high = 393217**306 < 2**(485 + 17 * 306)
    determinant = 485 * 665 - 1054 * 306
    if (len(enlarged), slowest3, first3, low, high, determinant) != (
        7296, (223, 106239), (1539, 971), True, True, 1
    ):
        raise AssertionError((len(enlarged), slowest3, first3, low, high, determinant))
    print(f"floor 131072: {len(enlarged)} additional starts hit 1; slowest {slowest3}")
    print(f"floor 131072: exact ratio window, first feasible counts K={first3[0]}, q={first3[1]}")

    drop_candidates = [256 * t + r for t in range(512, 1292) for r in mask]
    slowest_drop = slowest_first_drop(drop_candidates, 164)
    first4 = first_not_excluded(330750, 2593)
    floor = 330750
    upper = (3 * floor + 1)**971 < 2**1539 * floor**971
    boundary = (3 * (floor - 1) + 1)**971 >= 2**1539 * (floor - 1)**971
    adjacent = 1539 * 665 - 1054 * 971 == 1
    if (len(drop_candidates), slowest_drop, first4, upper, boundary, adjacent) != (
        14820, (164, 270271), (2593, 1636), True, True, True
    ):
        raise AssertionError((len(drop_candidates), slowest_drop, first4, upper, boundary, adjacent))
    print(f"floor 330752: {len(drop_candidates)} additional starts strictly drop; slowest {slowest_drop}")
    print(f"floor 330750: exact ratio window, first feasible counts K={first4[0]}, q={first4[1]}")

    next_floor = 583288
    next_candidates = [256 * t + r for t in range(1292, 2279) for r in mask]
    slowest_next = slowest_first_drop(next_candidates, 173)
    first5 = first_not_excluded(next_floor, 3647)
    upper = (3 * next_floor + 1)**1636 < 2**2593 * next_floor**1636
    previous = next_floor - 1
    boundary = (3 * previous + 1)**1636 >= 2**2593 * previous**1636
    adjacent = 2593 * 665 - 1054 * 1636 == 1
    if (len(next_candidates), slowest_next, first5, upper, boundary, adjacent) != (
        18753, (173, 381727), (3647, 2301), True, True, True
    ):
        raise AssertionError((len(next_candidates), slowest_next, first5, upper, boundary, adjacent))
    print(f"floor 583424: {len(next_candidates)} additional starts strictly drop; slowest {slowest_next}")
    print(f"floor 583288: exact ratio window, first feasible counts K={first5[0]}, q={first5[1]}")


if __name__ == "__main__":
    main()
