"""Independently replay the finite standard Collatz convergence theorem.

Memoize only inputs within its range and only after attaching their path
to a suffix already known to reach 1. This is not the Lean certificate.
"""

LIMIT = 330752
FUEL = 1000


def standard_step(n: int) -> int:
    return 3 * n + 1 if n % 2 else n // 2


def main() -> None:
    stopping = {1: 0}
    peak = 1
    for seed in range(1, LIMIT):
        x = seed
        prefix = []
        while x not in stopping:
            if len(prefix) >= FUEL:
                raise ValueError(f"no known suffix within {FUEL} steps: {seed=}, {x=}")
            prefix.append(x)
            x = standard_step(x)
            peak = max(peak, x)
        distance = stopping[x]
        for state in reversed(prefix):
            distance += 1
            if state < LIMIT:
                stopping[state] = distance
    longest = max((clock, seed) for seed, clock in stopping.items())
    if (len(stopping), longest, peak) != (330751, (442, 230631), 24648077896):
        raise ValueError(f"standard convergence fixture changed: {len(stopping)=}, {longest=}, {peak=}")
    print(f"Standard finite convergence: {len(stopping)} seeds; longest {longest}; peak {peak}")


if __name__ == "__main__":
    main()
