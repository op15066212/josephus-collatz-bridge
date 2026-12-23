"""Finite computational cross-check for seven-fold Collatz label cycles.

Lean proves the necessary
budget sum(w) < 12 for a word of length 7; this script enumerates that finite
set with weak compositions and independently replays the returned cycle.
Run: python -B scripts/check-cycle-seven.py [--self-test]
"""
from __future__ import annotations

from fractions import Fraction
from collections.abc import Iterator
from math import comb
import sys


LENGTH = 7
SUM_LIMIT = 11  # 2**(7+12) <= 3**12, and a closed word must have D > G.


def weak_compositions(
    total: int, parts: int, prefix: tuple[int, ...] = ()
) -> Iterator[tuple[int, ...]]:
    """Yield each ordered nonnegative tuple of given sum exactly once."""
    if parts == 1:
        yield prefix + (total,)
        return
    for head in range(total + 1):
        yield from weak_compositions(total - head, parts - 1, prefix + (head,))


def bounded_words(length: int, total_limit: int) -> Iterator[tuple[int, ...]]:
    """All words of this exact length with total label at most total_limit."""
    for total in range(total_limit + 1):
        yield from weak_compositions(total, length)


def affine_data(word: tuple[int, ...]) -> tuple[int, int, int]:
    """Return (gain, denominator, offset) from Lean's recursive definitions."""
    gain, denominator, offset = 1, 1, 0
    for label in reversed(word):
        scale = 1 << (label + 1)
        gain, denominator, offset = (
            3**label * gain,
            scale * denominator,
            scale * (gain + offset),
        )
    return gain, denominator, offset


def folded_edge(state: Fraction, label: int) -> Fraction:
    """Apply the exact affine form of one labelled even-to-even fold edge."""
    return (Fraction(3**label) * (state + 2) + 2 ** (label + 1)) / 2 ** (label + 1) - 2


def direct_cycle(word: tuple[int, ...], start: int) -> bool:
    """Replay integer Collatz, with no use of the affine summary."""
    state = start
    for label in word:
        if state <= 0 or state % 2:
            return False
        state //= 2
        for _ in range(label):
            if state % 2 == 0:
                return False
            state = (3 * state + 1) // 2
        if state % 2:
            return False
    return state == start

def candidate(word: tuple[int, ...]) -> int | None:
    gain, denominator, offset = affine_data(word)
    gap = denominator - gain
    if not word or gap <= 0 or offset % gap:
        return None
    quotient = offset // gap
    start = quotient - 2
    if quotient <= 2 or quotient % 2 or start <= 0 or start % 2:
        return None
    if not direct_cycle(word, start):
        raise AssertionError((word, start, gain, denominator, offset))
    return start


def self_test() -> None:
    assert 2 ** (LENGTH + SUM_LIMIT + 1) <= 3 ** (SUM_LIMIT + 1)
    assert len(list(bounded_words(LENGTH, SUM_LIMIT))) == comb(LENGTH + SUM_LIMIT, LENGTH)
    assert candidate((1,) * LENGTH) == 2
    assert candidate((0,) * LENGTH) is None
    # Check the recursive affine summary against independent exact edge replay.
    for length in range(1, 5):
        for total in range(6):
            for word in weak_compositions(total, length):
                gain, denominator, offset = affine_data(word)
                for start in range(2, 34, 2):
                    summarized = Fraction(gain * (start + 2) + offset, denominator) - 2
                    replayed = Fraction(start)
                    for label in word:
                        replayed = folded_edge(replayed, label)
                    assert summarized == replayed, (word, start, summarized, replayed)
    print("self-test: PASS")


def main() -> None:
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] != "--self-test"):
        raise SystemExit("usage: python -B scripts/check-cycle-seven.py [--self-test]")
    if len(sys.argv) == 2:
        self_test()
        return
    words = 0
    candidates: list[tuple[tuple[int, ...], int]] = []
    for word in bounded_words(LENGTH, SUM_LIMIT):
        words += 1
        start = candidate(word)
        if start is not None:
            candidates.append((word, start))
    assert words == comb(LENGTH + SUM_LIMIT, LENGTH) == 31824
    print(f"length={LENGTH}, total-label<= {SUM_LIMIT}, words={words}")
    print(f"closed-start candidates={len(candidates)}")
    for word, start in candidates:
        print(f"word={word}, start={start}")
    print("status=finite computational evidence; not a formal theorem")


if __name__ == "__main__":
    main()
