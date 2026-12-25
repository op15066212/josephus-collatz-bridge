"""Bounded exact-integer discovery and replay; the Lean theorems are the evidence."""
from dataclasses import dataclass
import re
from itertools import product
from pathlib import Path
from runpy import run_path


def step(x: int) -> int:
    return 3 * x + 1 if x % 2 else x // 2


def iterate(x: int, clock: int) -> int:
    for _ in range(clock):
        x = step(x)
    return x


def smaller_one_step_meeting(
    modulus: int, residue: int, limit: int
) -> tuple[int, int, int] | None:
    """Find (clock, a, b) with meeting seed a*q+b for modulus*q+residue."""
    a, b = modulus, residue
    for clock in range(1, limit + 1):
        if a % 2:
            break  # parity is not uniform in q
        a, b = (3 * a, 3 * b + 1) if b % 2 else (a // 2, b // 2)
        if a % 6 == 0 and b % 2 == 0 and b % 3 == 1:
            c, d = a // 3, (b - 1) // 3
            if d % 2 == 1 and c <= modulus and 0 < d < residue:
                return clock, c, d
    return None


@dataclass(frozen=True)
class Meeting:
    large: tuple[int, int]
    small: tuple[int, int]
    left: tuple[bool, ...]
    right: tuple[bool, ...]


def forward(a: int, b: int, limit: int):
    word: tuple[bool, ...] = ()
    for _ in range(limit):
        if a % 2:
            return
        odd = bool(b % 2)
        word += (odd,)
        a, b = (3 * a, 3 * b + 1) if odd else (a // 2, b // 2)
        yield a, b, word


def backward(a: int, b: int, limit: int):
    layer = [(a, b, ())]
    for _ in range(limit):
        next_layer = []
        for slope, offset, suffix in layer:
            if offset > 0:
                next_layer.append((2 * slope, 2 * offset, (False,) + suffix))
            # For all q the inverse must be a positive odd integer.
            if slope % 6 == 0 and offset % 6 == 4:
                next_layer.append((slope // 3, (offset - 1) // 3, (True,) + suffix))
        yield from next_layer
        layer = next_layer


def search_meetings(modulus: int, residue: int, left_limit: int, right_limit: int):
    for a, b, left in forward(modulus, residue, left_limit):
        for c, d, right in backward(a, b, right_limit):
            if len(left) != len(right) and c <= modulus and 0 < d < residue:
                yield Meeting((modulus, residue), (c, d), left, right)


def certificate_rows() -> dict[str, Meeting]:
    path = Path(__file__).resolve().parents[1] / "AffineMeeting.lean"
    regex = r"^def (mod\d+) : Certificate := ⟨⟨(\d+), (\d+)⟩, ⟨(\d+), (\d+)⟩, \[([^\]]+)\], \[([^\]]+)\]⟩$"

    def bits(text: str) -> tuple[bool, ...]:
        words = text.split(", ")
        if any(x not in {"true", "false"} for x in words):
            raise ValueError(f"bad fixture word: {text}")
        return tuple(x == "true" for x in words)

    result = {}
    for name, a, b, c, d, left, right in re.findall(regex, path.read_text(encoding="utf8"), re.M):
        if name in result:
            raise ValueError(f"duplicate fixture: {name}")
        result[name] = Meeting((int(a), int(b)), (int(c), int(d)), bits(left), bits(right))
    return result


def normal_form(word: tuple[int, ...]) -> tuple[int, ...]:
    """Shortest repeated root, then the lexicographically least rotation."""
    if not word:
        raise ValueError("empty word has no positive period")
    for length in range(1, len(word) + 1):
        root = word[:length]
        if len(word) % length == 0 and root * (len(word) // length) == word:
            return min(root[i:] + root[:i] for i in range(length))
    raise AssertionError("whole word is always a root")


def word_affine(word: tuple[int, ...]) -> tuple[int, int, int]:
    gain, denominator, offset = 1, 1, 0
    for k in reversed(word):
        scale = 2 ** (k + 1)
        offset = scale * (gain + offset)
        gain *= 3**k
        denominator *= scale
    return gain, denominator, offset


def replay_word(start: int, word: tuple[int, ...]) -> bool:
    """Replay each halving edge and every intervening accelerated odd step."""
    x = start
    for k in word:
        if x <= 0 or x % 2 != 0:
            return False
        x //= 2
        for _ in range(k):
            if x % 2 != 1:
                return False
            x = (3 * x + 1) // 2
        if x % 2 != 0:
            return False
    return x == start


def check_exact_word_clocks(limit: int = 3000, clock: int = 40) -> tuple[int, int]:
    accepted = rejected = 0
    for seed in range(2, limit + 1, 2):
        boundaries = {0: seed}
        x = seed
        t = length = labels = 0
        while t < clock:
            x //= 2
            t += 1
            k = 0
            while x % 2 and t < clock:
                x = (3 * x + 1) // 2
                t += 2
                k += 1
            if t > clock or x % 2:
                break
            length += 1
            labels += k
            if t != length + 2 * labels:
                raise ValueError(f"wrong word clock: {seed=}, {t=}")
            boundaries[t] = x

        x = previous = seed
        for t in range(clock + 1):
            boundary = t == 0 or (previous % 2 == x % 2 == 0)
            if boundary != (t in boundaries) or (boundary and boundaries[t] != x):
                raise ValueError(f"standard boundary mismatch: {seed=}, {t=}, {x=}")
            if boundary:
                accepted += 1
            else:
                rejected += 1
            previous, x = x, step(x)
    return accepted, rejected


def check_normalized_clock_weights() -> None:
    count = shortened = 0
    for length in range(1, 9):
        for word in product(range(3), repeat=length):
            canonical = normal_form(word)
            # Independent primitive length: the first cyclic shift fixing the word.
            d = next(k for k in range(1, length + 1) if word[k:] + word[:k] == word)
            t = length + 2 * sum(word)
            clock = len(canonical) + 2 * sum(canonical)
            if len(canonical) != d or length % d or clock * (length // d) != t:
                raise ValueError(f"normalized clock mismatch: {word=}, {canonical=}, {d=}")
            count += 1
            shortened += d < length
    if (count, shortened) != (9840, 135):
        raise ValueError(f"normalized clock coverage changed: {count=}, {shortened=}")
    print(f"Normalized clock weights: {count} words, {shortened} proper powers")


def check_standard_clock_catalogue() -> None:
    words: list[list[tuple[int, ...]]] = [[()]]
    accepted = []
    for clock in range(1, 17):
        words.append([
            (k,) + tail
            for k in range((clock + 1) // 2)
            for tail in words[clock - (2 * k + 1)]
        ])
        for word in words[clock]:
            if len(word) + 2 * sum(word) != clock:
                raise ValueError(f"wrong catalogue layer: {clock=}, {word=}")
            gain, den, offset = word_affine(word)
            if den <= gain:
                continue
            q, rem = divmod(offset, den - gain)
            if rem or q <= 2 or q % 2:
                continue
            if not replay_word(q - 2, word) or iterate(q - 2, clock) != q - 2:
                raise ValueError(f"catalogue candidate failed exact replay: {clock=}, {word=}")
            accepted.append((clock, word, q - 2))
    total = sum(map(len, words))
    if total != 2584 or accepted != [(3 * k, (1,) * k, 2) for k in range(1, 6)]:
        raise ValueError(f"standard clock catalogue fixture changed: {total=}, {accepted=}")
    print(f"Standard clock catalogue: {total} words through clock 16; only trivial returns")


def check_lifted_meetings() -> None:
    """Compare balanced slopes with direct integer replay, including rejection."""
    def run(seed: int, clock: int) -> tuple[int, tuple[int, ...]]:
        word = []
        for _ in range(clock):
            word.append(seed % 2)
            seed = step(seed)
        return seed, tuple(word)

    def check(n: int, m: int, a: int, b: int, positive: bool | None = None) -> bool:
        left_end, left_word = run(n, a)
        right_end, right_word = run(m, b)
        if left_end != right_end or not 0 < m < n or a == b:
            raise ValueError(f"not a smaller unequal-clock meeting: {n=}, {m=}, {a=}, {b=}")
        left_odd, right_odd = sum(left_word), sum(right_word)
        left_slope = 2 ** (a + 1) * 6 ** right_odd
        right_slope = 2 ** (b + 1) * 6 ** left_odd
        cross_left = 3 ** left_odd * 2 ** (b - right_odd)
        cross_right = 3 ** right_odd * 2 ** (a - left_odd)
        uniform_order = right_slope <= left_slope
        if uniform_order != (cross_left <= cross_right) or (
            positive is not None and positive != uniform_order
        ):
            raise ValueError(f"unexpected lifted gain order: {n=}, {m=}, {a=}, {b=}")

        for q in (1, n - m + 1):
            large, small = n + left_slope * q, m + right_slope * q
            x, w = run(large, a)
            y, v = run(small, b)
            if x != y or (w, v) != (left_word, right_word):
                raise ValueError(f"lifted meeting changed: {n=}, {m=}, {a=}, {b=}, {q=}")
            if q == n - m + 1 and (0 < small < large) != uniform_order:
                raise ValueError(f"lifted order changed unexpectedly: {n=}, {m=}, {a=}, {b=}, {q=}")
        factor = 2 ** (left_odd + right_odd)
        compact_left = 2 ** (a - left_odd + 1) * 3 ** right_odd
        compact_right = 2 ** (b - right_odd + 1) * 3 ** left_odd
        if (left_slope, right_slope) != (factor * compact_left, factor * compact_right):
            raise ValueError(f"wrong stride compression: {n=}, {m=}, {a=}, {b=}")
        x, w = run(n + compact_left, a)
        y, v = run(m + compact_right, b)
        if x != y or (w, v) != (left_word, right_word):
            raise ValueError(f"compressed stride changed the meeting: {n=}, {m=}, {a=}, {b=}")

        offset = min(a, b)
        first = next(s for s in range(offset + 1)
                     if iterate(n, a - offset + s) == iterate(m, b - offset + s))
        i, j = a - offset + first, b - offset + first
        _, first_l = run(n, i)
        _, first_r = run(m, j)
        first_order = 2 ** (j + 1) * 6 ** sum(first_l) <= 2 ** (i + 1) * 6 ** sum(first_r)
        if first_order != uniform_order:
            raise ValueError(f"first diagonal meeting changed the result: {n=}, {m=}, {a=}, {b=}")
        return uniform_order

    for cert in certificate_rows().values():
        check(cert.large[1], cert.small[1], len(cert.left), len(cert.right), True)
    check(5, 3, 3, 5, True)
    check(5, 3, 3, 11, False)

    for t in range(1, 25):
        check(5, 3, 3 + t, 5 + t, True)
        check(5, 3, 3 + t, 11 + t, False)
    print("Common-tail invariance: 48 replays over unchanged clock offsets")

    # Search alternate positive strides independently of the balanced formula.
    # Return affine coefficients only when every parity is parameter-independent.
    def alternatives(seed: int, clock: int) -> dict[tuple[int, int], int]:
        endpoints = {}
        for stride in range(1, 2049):
            slope, offset = stride, seed
            for _ in range(clock):
                if slope % 2:
                    break
                slope, offset = (3 * slope, 3 * offset + 1) if offset % 2 else (slope // 2, offset // 2)
            else:
                endpoints[(slope, offset)] = stride
        return endpoints

    lhs = alternatives(5, 3)
    for clock, expect in ((5, (170, 170)), (11, (8, 0))):
        rhs = alternatives(3, clock)
        pairs = lhs.keys() & rhs.keys()
        actual = len(pairs), sum(rhs[k] <= lhs[k] for k in pairs)
        if actual != expect:
            raise ValueError(f"alternate positive stride fixture changed: {clock=}, {actual=}")
    print("Alternate positive strides through 2048: early 170 ordered, late 8 matching but none ordered")

    by_endpoint: dict[int, list[tuple[int, int]]] = {}
    accepted = rejected = 0
    for n in range(1, 51):
        x = n
        for a in range(13):
            for m, b in by_endpoint.get(x, []):
                if a != b:
                    if check(n, m, a, b):
                        accepted += 1
                    else:
                        rejected += 1
            x = step(x)
        x = n
        for a in range(13):
            by_endpoint.setdefault(x, []).append((n, a))
            x = step(x)
    if not accepted or not rejected:
        raise ValueError("expected both slope-order cases")
    print(f"Lifted affine meetings through seed 50 and clock 12: {accepted} ordered, {rejected} reversed")
    print(f"First diagonal and compressed stride: {accepted + rejected} bounded meetings checked")

    checked = 0
    for seed in range(1, 51):
        for clock in range(13):
            _, word = run(seed, clock)
            need = 0
            for odd in reversed(word):
                need = max(1, need) if odd else need + 1
            for stride in range(129):
                slope, offset = stride, seed
                for odd in word:
                    if slope % 2:
                        break
                    slope, offset = (3 * slope, 3 * offset + 1) if odd else (slope // 2, offset // 2)
                else:
                    if stride % (2**need) or (2 ** (clock - sum(word))) * slope != 3 ** sum(word) * stride:
                        raise ValueError(f"dyadic slope check failed: {seed=}, {clock=}, {stride=}")
                    checked += 1
                    continue
                if stride % (2**need) == 0:
                    raise ValueError(f"dyadic budget rejected a legal stride: {seed=}, {clock=}, {stride=}")
                checked += 1
    print(f"Exact dyadic budget and slope: {checked} replay inputs checked")


def main() -> None:
    check_lifted_meetings()
    accepted, rejected = check_exact_word_clocks()
    if (accepted, rejected) != (21712, 39788):
        raise ValueError(f"exact word clock fixture count changed: {accepted=}, {rejected=}")
    print(f"Exact word clocks: {accepted} boundaries and {rejected} nonboundaries replayed")
    meetings = {
        r: cert
        for r in range(1, 64, 2)
        if (cert := smaller_one_step_meeting(64, r, 9)) is not None
    }
    if meetings.get(15) != (9, 54, 13):
        raise ValueError("missing nine-step meeting certificate")
    for r, (clock, a, b) in meetings.items():
        for q in range(32):
            large, small = 64 * q + r, a * q + b
            if not (0 < small < large and iterate(large, clock) == step(small)):
                raise ValueError(f"meeting replay failed: {r}, {q}")
    previous = run_path(str(Path(__file__).with_name("search-least-uncovered-residues.py")))
    read_nat_list = previous["read_nat_list"]
    source = previous["DEFAULT_LEAN"].read_text(encoding="utf8")
    seed = 1743
    audited_lists = (*previous["FILTERS"], (1_048_576, previous["DEFAULT_BASE_LIST"]))
    if seed % 96 not in previous["ALLOWED_MOD96"] or any(
        seed % modulus in read_nat_list(source, name) for modulus, name in audited_lists
    ):
        raise ValueError("1743 is already excluded by the prior tabulated sieve")
    if any(iterate(seed, t) < seed for t in range(34)):
        raise ValueError("1743 is not a valid contrast to the 33-step forward test")
    if seed % 64 != 15 or iterate(seed, 9) != iterate(54 * (seed // 64) + 13, 1):
        raise ValueError("1743 did not replay the new meeting")

    obstruction = (1, 2, 1, 1, 1, 1, 1)
    a, d, c = word_affine(obstruction)
    if (a, d, c, c % (d - a)) != (6561, 32768, 116492, 11664):
        raise ValueError("wrong seven-edge affine certificate")
    fixtures = certificate_rows()
    if set(fixtures) != {"mod48", "mod576", "mod64", "mod512"}:
        raise ValueError("missing or unexpected affine fixture")
    for name, cert in fixtures.items():
        if cert not in search_meetings(*cert.large, 14, 3):
            raise ValueError(f"exact search did not reproduce {name}")
        for q in (0, 1, 7, 137, 2**200):
            x, y = (a * q + b for a, b in (cert.large, cert.small))
            for n, word in ((x, cert.left), (y, cert.right)):
                for bit in word:
                    if bool(n % 2) != bit:
                        raise ValueError(f"{name}: incorrect parity at q={q}")
                    n = step(n)
            if not (0 < y < x and iterate(x, len(cert.left)) == iterate(y, len(cert.right))):
                raise ValueError(f"{name}: replay mismatch at q={q}")
    base = fixtures["mod64"]
    shared_even_step = Meeting(base.large, base.small, base.left + (False,), base.right + (False,))
    if shared_even_step not in search_meetings(*base.large, 10, 2):
        raise ValueError("failed a genuine two-step right-hand replay")
    audited_lists = (*audited_lists, (98304, "leastUncoveredBadResidues98304"))
    excluded = {m: set(read_nat_list(source, name)) for m, name in audited_lists}
    allowed288 = {7, 15, 27, 39, 63, 79, 91, 111, 123, 127, 135,
                  159, 187, 199, 207, 219, 223, 231, 255, 271}
    survivors = [
        n for n in range(1, 4096, 2)
        if n % 96 in previous["ALLOWED_MOD96"] and n % 288 in allowed288
        and n % 64 != 15 and n % 384 not in (7, 15, 135, 187, 271, 315)
        and n % 576 != 207 and n % 9 != 4
        and all(n % m not in banned for m, banned in excluded.items())
        and all(iterate(n, t) >= n for t in range(34))
    ]
    discovered = {r: set(search_meetings(512, r, 14, 3)) for r in {n % 512 for n in survivors}}
    if 3951 not in survivors or fixtures["mod512"] not in discovered.get(3951 % 512, set()):
        raise ValueError("new fixture missing from the independent survivor search")
    print(f"affine certificates: four replayed; {len(survivors)} old-screen survivors below 4096"
          f", new meetings for {sum(bool(v) for v in discovered.values())} residue classes mod 512")

    check_normalized_clock_weights()
    check_standard_clock_catalogue()
    samples = tuple(product(range(3), repeat=7))
    canonical = {normal_form(w) for w in samples}
    if (len(canonical) != 315 or normal_form((2, 1, 2, 1)) != (1, 2)
        or normal_form((1, 1, 1)) != (1,) or replay_word(4, (1,))):
        raise ValueError("primitive rotation or step-parity control failed")
    real = []
    for word in sorted(canonical):
        gain, denominator, offset = word_affine(word)
        gap = denominator - gain
        if gap <= 0:
            continue
        quotient, remainder = divmod(offset, gap)
        if remainder != 0 or quotient <= 2 or quotient % 2 != 0:
            continue
        if not replay_word(quotient - 2, word):
            raise ValueError(f"integer candidate failed parity replay: {word}")
        real.append((word, quotient - 2))
    if real != [((1,), 2)] or replay_word(2, obstruction):
        raise ValueError("seven-edge positive/negative controls failed")
    print(f"coverage: {len(meetings)} affine meetings, residues mod 64, clock <= 9")
    print(f"cycle: {len(samples)} seven-edge words, {len(canonical)} primitive rotation classes, one replayed candidate")


if __name__ == "__main__":
    main()
