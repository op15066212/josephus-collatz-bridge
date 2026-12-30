"""Cross-check the Lean template inputs by running concrete Collatz walks.

The concrete walks do not use affine replay. A finite test does not
attempt to settle any of the still-uncovered residue classes.
"""

from pathlib import Path
import re


def step(n: int) -> int:
    return 3 * n + 1 if n % 2 else n // 2


def walk(n: int, bits: str) -> int:
    for bit in bits:
        assert n % 2 == int(bit), (n, bits)
        n = step(n)
    return n


def concrete_predecessor(n: int, bits: str) -> int:
    for bit in reversed(bits):
        if bit == "1":
            assert n % 6 == 4
            n = (n - 1) // 3
        else:
            n *= 2
    return n


def old_residual(n: int) -> bool:
    return (
        (n % 12 == 7 or n % 36 == 23)
        and n % 16 != 3
        and n % 108 not in (67, 103)
        and n % 64 not in (43, 15)
        and n % 32 != 23
    )


def main() -> None:
    source = Path(__file__).resolve().parents[1] / "JosephusTrunkReplay.lean"
    table = source.read_text(encoding="utf-8").split("def templates :", 1)[1]
    table = table.split("private def proposesPredecessor", 1)[0]
    rows = re.findall(r'⟨(\d+),word "([01]+)",(?:word "([01]+)"|\[\])⟩', table)
    templates = {int(base): (left, right) for base, left, right in rows}
    assert len(rows) == len(templates) == 12

    old = screened = walks = 0
    for r in range(6912):
        if not old_residual(r):
            continue
        old += 1
        if r % 256 not in templates:
            continue
        screened += 1
        left, right = templates[r % 256]
        assert len(left) != len(right)
        for q in (0, 1, 7):
            x = 6912 * q + r
            common = walk(x, left)
            w = concrete_predecessor(common, right)
            assert 0 < w < x and w % 2 and w % 3 and x % 3
            assert walk(w, right) == common
            walks += 1

    assert (old, screened, old - screened, walks) == (320, 120, 200, 360)
    assert old_residual(7) and old_residual(1735)
    assert 7 % 1728 == 1735 % 1728 and 1735 % 256 not in templates
    assert walk(7, templates[7][0]) == 5
    fail = 1735
    for _ in range(11):
        fail = step(fail)
    assert fail == 6592 and fail > 1735
    print(f"{screened} screened classes, {walks} concrete checks, {old-screened} residual classes")

    previous = removed = checks = 0
    for r in range(62208):
        if not old_residual(r) or r % 256 in templates:
            continue
        previous += 1
        if r % 162 != 91:
            continue
        removed += r % 486 in (91, 253)
        for q in (0, 1, 7):
            x = r + 62208 * q
            m = (x - 91) // 162
            w = 128 * m + 71
            y = w
            for _ in range(10):
                y = step(y)
            assert 0 < w < x and w % 2 and y == x
            assert (w % 3 != 0) == (x % 486 in (91, 253))
            checks += 1
    assert (previous, removed, previous - removed) == (1800, 40, 1760)
    print(f"{removed} new classes, {checks} triadic walks including rejected sources")

    families = ((1139, 799), (2597, 1823), (1333, 935),
                (4249, 2983), (1891, 1327), (3349, 2351))

    def was_pending(x: int) -> bool:
        return bool(old_residual(x) and x % 256 not in templates and x % 486 not in (91, 253))

    period = 559872
    before = sum(was_pending(x) for x in range(period))
    counts = []
    for x0, w0 in families:
        checked = 0
        for i in range(128):
            if not was_pending(x0 + 4374 * i):
                continue
            for m in (i, i + 128, i + 7 * 128):
                x, w = 4374 * m + x0, 3072 * m + w0
                assert 0 < w < x and w % 2 and w % 3
                y = w
                for _ in range(15):
                    y = step(y)
                assert y == x
            checked += 1
        counts.append(checked)
    assert (before, counts, before - sum(counts)) == (15840, [20] * 6, 15720)
    for w, x in ((2847, 4055), (1959, 2791), (303, 433)):
        # These use the same words but the source label was pruned.
        assert 0 < w < x and w % 3 == 0
        y = w
        for _ in range(15):
            y = step(y)
        assert y == x
    print("120 six-odd classes, 360 concrete checks and 3 pruned-source contrasts")

    text = source.read_text(encoding="utf-8")
    seven_table = text.split("def sevenOddFamilies :", 1)[1].split("def sevenOddResidues", 1)[0]
    seven_rows = [(int(n), bits) for n, bits in re.findall(r'⟨(\d+),word "([01]+)"⟩', seven_table)]
    assert len(seven_rows) == len({n for n, _ in seven_rows}) == 14
    six_offsets = {n for n, _ in families}
    old_seven = lambda x: was_pending(x) and x % 4374 not in six_offsets
    claimed = set()
    rejected = count = walks = 0
    for n, bits in seven_rows:
        assert bits.count("1") == 7 and len(bits) == 18
        accepted = 0
        for j in range(3):
            x0 = n + 4374 * j
            w0 = concrete_predecessor(x0, bits)
            assert 0 < w0 < x0 and w0 % 2 and walk(w0, bits) == x0
            if w0 % 3 == 0:
                rejected += 1
                continue
            accepted += 1
            claimed.add(x0)
            for i in range(128):
                x = x0 + i * 13122
                if not old_seven(x):
                    continue
                count += 1
                for t in (i, i + 128, i + 7 * 128):
                    target = x0 + t * 13122
                    w = concrete_predecessor(target, bits)
                    assert 0 < w < target and w % 2 and w % 3 and walk(w, bits) == target
                    walks += 1
        assert accepted == 2
    before = sum(old_seven(x) for x in range(1679616))
    assert (len(claimed), rejected, count, walks, before, before - count) == (28, 14, 560, 1680, 47160, 46600)
    print("28 seven-odd offsets, 560 new classes, 1680 replayed paths and 14 pruned sources")


def check_direct_clock_barrier() -> None:
    # Build the reference paths by direct inverse steps, then run the
    # translated paths with the ordinary forward step function.
    frontier = [(1, 0, 0)]
    checks = 0
    for clock in range(19):
        following = []
        for v, odds, evens in frontier:
            for q in (1, 3):
                w = v + (2 * 2**evens) * q
                n = 1 + (2 * 3**odds) * q
                y, got_odds = w, 0
                for _ in range(clock):
                    got_odds += y % 2
                    y = step(y)
                assert (y, got_odds, clock - got_odds) == (n, odds, evens)
                assert w >= n
                checks += 1
            following.append((2 * v, odds, evens + 1))
            if v % 6 == 4:
                following.append(((v - 1) // 3, odds + 1, evens))
        frontier = following
    for budget in (0, 1, 2, 5, 8, 15):
        modulus = 3 ** (budget + 7)
        residue = 1 + modulus * ((254 * pow(modulus, -1, 256)) % 256)
        assert 1 < residue < 256 * modulus
        for q in (0, 1, 7):
            x = residue + 256 * modulus * q
            assert x % 256 == 255 and x % 2187 == 1
            assert (x - 1) % (2 * 3**budget) == 0
    n = y = 406783
    for _ in range(24):
        y = step(y)
    assert y == 244346 < n and (n - 1) == 2 * 3**7 * 93
    print(f"{checks} reflected forward walks, 18 residue checks and the 24-step contrast")


def check_forward_screen() -> None:
    source = Path(__file__).resolve().parent.parent / "JosephusTrunkReplay.lean"
    text = source.read_text(encoding="utf-8")
    table = text.split("def templates :", 1)[1].split("private def proposesPredecessor", 1)[0]
    used_binary = set(map(int, re.findall(r"⟨(\d+),word", table)))
    table = text.split("theorem seven_odd_checked_rows", 1)[1].split(":= by", 1)[0]
    used_seven = set(map(int, re.findall(r"\d+", table)))
    used_six = {1139, 2597, 1333, 4249, 1891, 3349}

    def binary(x: int) -> bool:
        return (x % 4 == 3 and x % 16 != 3 and x % 64 not in (43, 15)
                and x % 32 != 23 and x % 256 not in used_binary)

    def triadic(x: int) -> bool:
        return ((x % 3 == 1 or x % 9 == 5) and x % 27 not in (13, 22)
                and x % 486 not in (91, 253) and x % 4374 not in used_six
                and x % 13122 not in used_seven)

    def pending(x: int) -> bool:
        return (old_residual(x) and x % 256 not in used_binary and x % 486 not in (91, 253)
                and x % 4374 not in used_six and x % 13122 not in used_seven)

    selected = []
    bslots = [r for r in range(8192) if binary(r)]
    tslots = [r for r in range(1, 13122, 2) if triadic(r)]
    for r in bslots:
        slope, x = 8192, r
        for j in range(65):
            if x < r and slope <= 8192:
                selected.append(r)
                for q in (0, 1, 7):
                    seed = y = r + q * 8192
                    for _ in range(j):
                        y = step(y)
                    assert y < seed
                break
            if slope % 2:
                break
            x, slope = step(x), (3 * slope if x % 2 else slope // 2)
    assert (len(bslots), len(selected), len(tslots)) == (640, 318, 2330)
    assert all(pending(x) == (binary(x) and triadic(x)) for x in range(0, 13122 * 8))
    assert (len(bslots) * len(tslots), len(selected) * len(tslots)) == (1491200, 740940)
    for b in (0, 2, 7, 12):
        mod = 3 ** (b + 7)
        r = 1 + mod * ((254 * pow(mod, -1, 8192)) % 8192)
        for j in (0, 1, 7):
            n = y = r + 8192 * mod * j
            assert pending(n) and n % 8192 == 255 and (n - 1) % (2 * 3**b) == 0
            for _ in range(21):
                y = step(y)
            assert y < n
    print("318 binary slots, 2330 triadic slots, 740940 screened classes; "
          "954 forward walks and 12 barrier/descent samples")

    late_table = text.split("def lateWindowSlots :", 1)[1].split("private def lateSlotCheck", 1)[0]
    late_expected = set(map(int, re.findall(r"\d+", late_table)))
    late = set()
    for r in set(bslots) - set(selected):
        x, slope = r, 8192
        for j in range(65):
            if slope <= 3 * 8192 and x < 3 * r + 1 and slope % 18 == 0 and x % 6 == 4 and x % 9 != 1:
                late.add(r)
                for q in (0, 1, 7):
                    seed = y = r + 8192 * q
                    for _ in range(j):
                        y = step(y)
                    w = (y - 1) // 3
                    assert 0 < w < seed and w % 2 and w % 3 and step(w) == y
                break
            if slope % 2:
                break
            x, slope = step(x), (3 * slope if x % 2 else slope // 2)
    assert late == late_expected and len(late) == 17
    assert len(late) * len(tslots) == 39610 and (len(bslots) - len(selected) - len(late)) * len(tslots) == 710650
    path = [487]
    for _ in range(14):
        path.append(step(path[-1]))
    assert pending(487) and 487 not in selected and min(path) == 487
    assert path[-1] == step(463) == 1390 and (487 - 1) == 2 * 3**5
    print("17 later-meeting slots, 39610 screened classes; "
          "51 concrete joins and the pre-descent contrast")

    pair_table = text.split("def pairedWindows :", 1)[1].split("def pairedWindowSlots", 1)[0]
    records = re.findall(r'⟨(\d+),word "([01]+)",word "([01]+)"⟩', pair_table)
    pair_slots = set()
    for r, forward, inverse in records:
        r = int(r)
        assert r in bslots and r not in selected and r not in late and r not in pair_slots
        pair_slots.add(r)
        for q in (0, 1, 7):
            n = r + 8192 * q
            z = walk(n, forward)
            w = concrete_predecessor(z, inverse)
            assert 0 < w < n and w % 2 and w % 3 and walk(w, inverse) == z
    assert len(pair_slots) == 11 and len(pair_slots) * len(tslots) == 25630
    assert (len(bslots) - len(selected) - len(late) - len(pair_slots)) * len(tslots) == 685020

    n = 17659
    path = [n]
    for _ in range(19):
        path.append(step(path[-1]))
    assert min(path) == n and path[-1] == walk(16763, "101001") == 56578
    # Bounds of 1 and 3 halvings respectively come from Lean, not search fuel.
    for z in path:
        for a in range(2):
            y = 2**a * z
            w = (y - 1) // 3
            assert not (0 < w < n and w % 2 and w % 3 and 3 * w + 1 == y)
        for a in range(1, 4):
            for b in range(4 - a):
                v = (2**b * z - 1) // 3
                w = (2**a * v - 1) // 3
                assert not (0 < w < n and w % 2 and w % 3 and v % 2
                            and 3 * w + 1 == 2**a * v and 3 * v + 1 == 2**b * z)
    print("11 paired slots, 25630 screened classes; 33 concrete joins and a strict shorter-source contrast")

    # Enumerate forward from every smaller seed, independently of Lean's
    # predecessor graph and reverse search.
    def small_endpoints(root, fuel, budget):
        endpoints = set()
        for source in range(root):
            z, odds = source, 0
            for t in range(fuel + 1):
                endpoints.add(z)
                if t == fuel:
                    break
                odds += z % 2
                if odds > budget:
                    break
                z = step(z)
        return endpoints

    assert 91 not in small_endpoints(91, 9, 4)
    assert walk(71, "1010100100") == 91
    n = 24859
    path = [n]
    for _ in range(18):
        path.append(step(path[-1]))
    assert min(path) == n and not (set(path) & small_endpoints(n, 11, 4))
    assert path[-1] == walk(20975, "1010101001") == 159286
    print("strict 10-step bound; forward enumeration from 91 + 24859 smaller seeds")

    def height(n):
        return 2 * (n + 1) if n % 2 else n + 2

    for n in range(1, 257):
        z, odds = n, 0
        for _ in range(33):
            assert 2**odds * height(z) <= 3**odds * height(n)
            odds += z % 2
            z = step(z)
    for k in range(1, 10):
        for q in range(1, 8):
            n = z = 2**(k + 1) * q - 1
            odds = 0
            for t in range(2 * k + 2):
                assert odds == (t + 1) // 2
                assert 2**odds * height(z) == 3**odds * height(n)
                odds += z % 2
                z = step(z)
    for k in range(1, 7):
        n = z = 2 * 4**(k + 1) - 1
        shorter = small_endpoints(n, 2, 1)
        for _ in range(2 * k + 2):
            assert z not in shorter
            z = step(z)
    print("8448 potential bounds, 756 alternating checkpoints, 54 one-odd exclusions")

    def affine_drop(m, r):
        a, b = m, r
        for j in range(65):
            if a <= m and b < r:
                return j
            if a % 2:
                return None
            a, b = (3 * a, 3 * b + 1) if b % 2 else (a // 2, b // 2)
        return None

    remain = set(bslots) - set(selected) - late - pair_slots
    roots = remain.copy()
    assert len(roots) == 294
    for depth, (num_hit, first_drop) in enumerate(((0, 0), (123, 24), (356, 26),
                                                   (0, 0), (748, 29)), start=1):
        m = 8192 << depth
        children = remain | {r + m // 2 for r in remain}
        hits = {r: j for r in children if (j := affine_drop(m, r)) is not None}
        assert len(hits) == num_hit
        for r, first in hits.items():
            assert first == first_drop
            for q in (0, 1, 7):
                n = z = r + m * q
                for _ in range(first):
                    assert z >= n
                    z = step(z)
                assert z < n
        remain = children - hits.keys()

    m = 8192 << 5
    # Independent flat traversal of all final lifts agrees with the pruned tree.
    old_flat = {r + 8192 * q for r in roots for q in range(32)}
    remain_flat = {r for r in old_flat if all(
        affine_drop(8192 << k, r % (8192 << k)) is None for k in range(1, 6))}
    assert remain == remain_flat and len(remain) == 6252
    assert (m * 6561, len(old_flat) * len(tslots), len(remain) * len(tslots)) == (
        1719926784, 21920640, 14567160)
    assert 31 % 8192 == 98335 % 8192 and 31 in remain and 98335 in old_flat - remain
    y = 31
    for _ in range(30):
        assert y >= 31
        y = step(y)
    print("3156 refined binary classes; 3681 independent standard-step walks")

    def inverse_join(a, b, root, left, odds, fuel, right=""):
        if (0 < b < root and a <= m and a % 6 == 0 and b % 2 and b % 3
                and len(left) != len(right)):
            return a, b, right
        if not odds or not fuel or a > m * 3**odds:
            return None
        if a % 6 == 0 and b % 6 == 4:
            out = inverse_join(a // 3, (b - 1) // 3, root, left, odds - 1, fuel - 1, "1" + right)
            if out is not None:
                return out
        return inverse_join(2 * a, 2 * b, root, left, odds, fuel - 1, "0" + right)

    certificates = {}
    for r in sorted(remain):
        a, b, left = m, r, ""
        for _ in range(65):
            out = inverse_join(a, b, r, left, 7, 17)
            if out is not None:
                c, d, right = out
                assert right.count("1") <= 7 and len(right) <= 17
                assert len(left) != len(right)
                for q in (0, 1, 7):
                    n, w = m * q + r, c * q + d
                    assert 0 < w < n and w % 2 and w % 3
                    assert walk(n, left) == walk(w, right) == a * q + b
                certificates[r] = (left, right)
                break
            if a % 2:
                break
            left += str(b % 2)
            a, b = (3 * a, 3 * b + 1) if b % 2 else (a // 2, b // 2)
    assert len(certificates) == 736 and len(certificates) * len(tslots) == 1714880
    assert (len(remain) - len(certificates)) * len(tslots) == 12852280
    assert certificates[895] == ("101010101010100", "101010101001")
    assert walk(895, certificates[895][0]) == walk(671, certificates[895][1]) == 7654
    print("736 new join classes; 2208 independently replayed pairs")

    # Check the synchronized-prefix identity without using affine replay.
    def iterate(n, fuel):
        for _ in range(fuel):
            n = step(n)
        return n

    for j in range(1, 17):
        for q in range(1, 33, 2):
            phase = (3**j * q) % 4
            if phase == 3:
                w = 2**j * q - 1
                assert iterate(2 * w + 1, 2 * j + 3) == iterate(w, 2 * j + 2)

    mixed = {r for r in remain - certificates.keys() if r % 2048 == 1535}
    tag_count = sum(1 for t in tslots if t % 9 == 5)
    assert len(mixed) == 91 and tag_count == 715 and len(mixed) * tag_count == 65065
    assert (len(remain) - len(certificates)) * len(tslots) - len(mixed) * tag_count == 12787215
    for r in mixed:
        q = next(q for q in range(9) if (r + m * q) % 9 == 5)
        for shift in (0, 1, 7):
            n = r + m * (q + 9 * shift)
            w = (n - 1) // 2
            assert 0 < w < n and w % 2 and w % 3 and iterate(n, 19) == iterate(w, 18)
    assert 794111 % m == 531967 % m and 794111 % 9 == 5 and 531967 % 9 == 4
    assert iterate(794111, 19) == iterate(397055, 18) == 15264166 and 397055 % 3 != 0
    assert iterate(531967, 19) == iterate(265983, 18) == 10225318 and 265983 % 3 == 0
    print("91 binary slots × 715 triadic slots; 273 mixed-phase pairs and 128 general pair checks")

    # Count only the certificates whose controlling binary modulus
    # divides m. The Lean hit predicate also allows other individual seeds.
    half_new = set()
    quarter_new = {}
    tails = ((256, 147, 9, 11), (512, 79, 11, 13), (512, 211, 11, 13))
    for r in remain - certificates.keys():
        depth = ((r + 1) & -(r + 1)).bit_length() - 1
        odd = (r + 1) >> depth
        if depth > 2:
            Y = 3**(depth - 2) * odd
            for modulus, phase, left, right in tails:
                if m % (2**depth * modulus) == 0 and Y % modulus == phase:
                    quarter_new[r] = (depth, left, right)
                    break
        if r not in mixed and 1 < depth <= 16 and (3**(depth - 1) * odd) % 4 == 3:
            half_new.add((r, depth))
    assert len(half_new) == 116 and set(quarter_new) == {183295, 236031, 242175}
    assert not (set(quarter_new) & (mixed | {r for r, _ in half_new}))
    assert 116 * tag_count + len(quarter_new) * len(tslots) == 89930
    assert 12787215 - 89930 == 12697285
    for r, depth in half_new:
        q = next(q for q in range(9) if (r + m * q) % 9 == 5)
        for shift in (0, 1, 7):
            n = r + m * (q + 9 * shift)
            w = (n - 1) // 2
            assert w % 2 and w % 3 and iterate(n, 2 * depth + 1) == iterate(w, 2 * depth)
    for r, (depth, left, right) in quarter_new.items():
        for q in range(3):
            n = r + m * q
            w = (n + 1) // 4 - 1
            assert w % 2 and w % 3 == n % 3
            assert iterate(n, 2 * depth + left) == iterate(w, 2 * (depth - 2) + right)
    assert 91647 % 3 == 0 and 45823 % 3 == 1
    assert iterate(183295, 29) == iterate(45823, 27) == 743188
    print("at least 89930 newly covered classes; 357 directly replayed partner pairs")


if __name__ == "__main__":
    main()
    check_direct_clock_barrier()
    check_forward_screen()
