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

# Integral means and exact partitions: check each phase independently.
phases = mixed_phases = partial = 0
for n in range(1, 11):
    for w in product((0, 1), repeat=n):
        for p in range(1, n):
            if n % p or p*sum(w) % n:
                continue
            t, a = n//p, p*sum(w)//n
            counts = windows(w, p)
            deviations = []
            for i in range(p):
                group = counts[i::p]
                assert len(group) == t and sum(group) == t*a
                mixed_sign = min(group) < a < max(group)
                assert mixed_sign == any(v != a for v in group)
                deviations.append(mixed_sign)
            assert any(deviations) == any(w[i] != w[(i+p) % n] for i in range(n))
            phases += p
            mixed_phases += sum(deviations)
            partial += 0 < sum(deviations) < p
assert (phases, mixed_phases, partial) == (4408, 2486, 828)
print('phases:', phases, 'mixed phases:', mixed_phases, 'partially mixed partitions:', partial)
