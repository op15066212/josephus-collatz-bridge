"""Bounded cross-check of cycle normalization by exact integer replay."""

from itertools import combinations
from pathlib import Path
from runpy import run_path

MAX_LENGTH = 8


def bounded_words(length: int, total: int):
    # Stars and bars, with a slack part so all sums <= total occur once.
    for bars in combinations(range(total + length), length):
        previous = -1
        word = []
        for bar in bars:
            word.append(bar - previous - 1)
            previous = bar
        yield tuple(word)


def replay_candidate(word, replay):
    # Compose in the original even state x (not the shifted coordinate x+2
    # of the existing backward affine calculation).
    gain, denominator, constant = 1, 1, 0
    for label in word:
        a, d = 3**label, 2 ** (label + 1)
        constant = a * constant + 2 * (a - 2**label) * denominator
        gain, denominator = a * gain, d * denominator
    if denominator <= gain:
        return None
    seed, remainder = divmod(constant, denominator - gain)
    return seed if not remainder and seed > 0 and replay(seed, word) else None


def main() -> None:
    companion = run_path(str(Path(__file__).with_name("check-bridge-certificates.py")))
    normal, replay = companion["normal_form"], companion["replay_word"]
    candidates = {}
    checked = 0
    for length in range(1, MAX_LENGTH + 1):
        # D > G is necessary for a positive cycle. The ratio G/D grows
        # strictly with label sum, so this covers all possible sums here.
        total = 0
        while 2 ** (length + total + 1) > 3 ** (total + 1):
            total += 1
        seen = set()
        for word in bounded_words(length, total):
            checked += 1
            seed = replay_candidate(word, replay)
            key = normal(word)
            if key not in candidates:
                candidates[key] = replay_candidate(key, replay)
            if (seed is None) != (candidates[key] is None):
                raise ValueError(f"normal form changed exact cycle existence: {word}, {key}")
            if seed is not None:
                seen.add((word, seed))
        if seen != {((1,) * length, 2)}:
            raise ValueError(f"unexpected accepted words at length {length}: {seen}")
    print(f"Cycle normalization: {checked} words, {len(candidates)} representatives, "
          f"labels of lengths 1 through {MAX_LENGTH}")


if __name__ == "__main__":
    main()
