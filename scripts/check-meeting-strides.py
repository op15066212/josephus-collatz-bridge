"""Independent forward parity enumeration with exact integer coefficients."""

from math import gcd


def advance(x, t):
    for _ in range(t):
        x = 3*x + 1 if x % 2 else x//2
    return x


def branches(t):
    # (input offset, input stride, output offset, output stride), parameter >= 0
    pieces = [(1, 1, 1, 1)]
    for _ in range(t):
        nxt = []
        for w, d, y, e in pieces:
            # Split an odd output slope by parameter parity, only when needed.
            factor = 1 + e % 2
            for r in range(factor):
                x, a = y + e*r, e*factor
                b, c = (3*x+1, 3*a) if x % 2 else (x//2, a//2)
                nxt.append((w+d*r, d*factor, b, c))
        pieces = nxt
    return pieces


def classify(t):
    # For n = 6j+3, y = 3n+1 = 18j+10. Solve on each forward piece.
    for w, d, y, e in branches(t):
        period = 18 // gcd(18, e)
        for i in range(period):
            if (y+e*i) % 18 != 10:
                continue
            n, stride = (y+e*i-1)//3, e*period//3
            source, delta = w+d*i, d*period
            if n <= source and stride <= delta:
                continue
            yield n, stride, source, delta


def main():
    pieces = list(classify(16))
    print(len(branches(16)), "positive input classes,", len(pieces), "candidate families")
    assert pieces == [(273, 1458, 191, 1024)]
    # Even multiples have target 3q. An odd step cannot produce a multiple
    # of three, so the only 16-step predecessor is 2**16 * 3q.
    for n in range(3, 6000, 3):
        y = advance(n, 1)
        if n % 2 == 0:
            assert y % 3 == 0 and y * 2**16 > n
        if n % 1458 == 273:
            w = 1024*(n//1458) + 191
            assert 0 < w < n and advance(w, 16) == y
    # Check both the success and failure cases without the symbolic splitter.
    for n in (273, 759, 1002, 1245, 1731, 4647):
        hits = [w for w in range(1, n) if advance(w, 16) == advance(n, 1)]
        expected = [191 + 1024*(n//1458)] if n % 1458 == 273 else []
        assert hits == expected, (n, hits)
    assert advance(2175, 18) == advance(3263, 16) == advance(4647, 1)
    assert advance(2175, 16) != advance(4647, 1)
    for k in (0, 1, 2, 17, 2**100 + 1):
        n, w = 2**59*k + 27, 2*3**36*k + 15
        assert 0 < w < n and advance(n, 95) == advance(w, 1)
    for k in (0, 1, 2, 3, 18, 100, 2**80 + 1):
        n = 4647 + 729*k
        w = n//2 if k % 2 else 3263 + 1024*(k//2)
        assert 0 < w < n and advance(n, 1) == advance(w, 0 if k % 2 else 16)
        n, w = 4647 + 256*k, 2941 + 162*k
        assert 0 < w < n and n % 2 and w % 2
        assert advance(n, 12) == advance(w, 1)
    assert not any(advance(w, 16) == advance(5376, 1) for w in range(1, 5376))
    print("exact family, six direct comparisons and clock change: PASS")


if __name__ == "__main__":
    main()
