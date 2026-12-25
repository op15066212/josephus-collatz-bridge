"""Bounded exact-integer discovery and replay; the Lean theorems are the evidence."""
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


def main() -> None:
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
    real = []
    for word in product(range(3), repeat=7):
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
    if real != [((1,) * 7, 2)] or replay_word(2, obstruction):
        raise ValueError("seven-edge positive/negative controls failed")
    print(f"coverage: {len(meetings)} affine meetings, residues mod 64, clock <= 9")
    print("cycle: 2187 seven-edge words, labels 0..2, exactly one replayed candidate")


if __name__ == "__main__":
    main()
