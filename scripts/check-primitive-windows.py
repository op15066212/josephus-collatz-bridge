"""Exhaust circular binary words, not hypothetical Collatz cycles."""
from itertools import product

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def windows(w, p):
    n = len(w)
    return [sum(w[(i+j) % n] for j in range(p)) for i in range(n)]


assert windows((1, 0, 0, 0, 1, 0), 3) == [1, 0, 1, 1, 2, 1]
assert windows((1, 0, 0, 1, 0, 0), 3) == [1]*6
cases = mixed = 0
for n in range(1, 11):
    for w in product((0, 1), repeat=n):
        for p in range(2*n+1):
            counts = windows(w, p)
            total = p*sum(w)
            assert sum(counts) == total
            repeats = all(w[i] == w[(i+p) % n] for i in range(n))
            assert (min(counts) == max(counts)) == repeats
            if not repeats and total % n == 0:
                assert min(counts) < total//n < max(counts)
                mixed += 1
            cases += 1
assert mixed > 0
print('circular windows:', cases, 'nonflat integral mean:', mixed)
