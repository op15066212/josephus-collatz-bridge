"""Exact numerical regression for the reflected screen and cycle clocks."""
L, M = 2**21, (4 * 2**21) // 3

def accelerated(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2

def mask():
    residues = []
    for r in range(256):
        n, odds = r, 0
        for t in range(1, 9):
            odds += n % 2
            n = accelerated(n)
            if n <= r and 3**odds < 2**t:
                break
        else:
            residues.append(r)
    return residues

residues = mask()
assert len(residues) == 19
longest = (0, 0)
for block in range(2**12, 2**13):
    for r in residues:
        s = x = 256 * block + r
        for t in range(1, 225):
            x = accelerated(x)
            if x < s:
                break
        else:
            raise AssertionError((s, x))
        longest = max(longest, (t, s))
assert longest == (224, 1126015), longest
A, B, C, D = 1054, 665, 7863, 4961
assert 3*M <= 4*L and 2*M <= 3*L + 1
assert B*C == D*A + 1 and 2**A <= 3**B
assert ((3*L+1)*(3*M+1))**D < 2**(2*C)*(L*M)**D
q = B + D
k = A*q//B + 1
assert (q, k, q+k) == (5626, 8917, 14543)
print(f'{4096*len(residues)} screened starts; longest {longest}; standard cycle floor {q+k}')
