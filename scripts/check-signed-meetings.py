"""Exact arithmetic certificates for topic 52. Run with python -B, without -O."""

A = 85
START = ((5, 7),)
HALF = ((4, 7), (3, 10), (1, 7), (1, 16), (8, 5))
LOOP = HALF + tuple((q, p) for p, q in HALF)
OLD = ((4, 7), (3, 10), (1, 7), (1, 8), (1, 14), (12, 3),
       (10, 1), (2, 3), (8, 1), (16, 1), (5, 8))


def step(x):
    return A*x + 1 if x % 2 else x // 2


def backward(state, p, q):
    t, u, c = state
    value, rem = divmod((c << (p+q)) + (1 << (t+p)) - (1 << (u+q)), A)
    if rem == 0:
        return t+p, u+q, value


def trace(path):
    state = (16, 0, 771)
    signs = []
    for p, q in path:
        state = backward(state, p, q)
        assert state is not None and state[2] != 0
        signs.append('+' if state[2] > 0 else '-')
    return state, ''.join(signs)


def affine(gaps):
    # Each gap is the number of halvings immediately after one odd step.
    scale, bias, denominator = 1, 0, 1
    for gap in gaps:
        scale *= A
        bias = A*bias + denominator
        denominator <<= gap
    return scale, bias, denominator


def check_cycle(block, cost):
    left, right = zip(*reversed(block))
    s, b, d = affine(left)
    r, c, e = affine(right)
    assert d == e and s == r and 483*s + b - (c << 14) == 483*d
    assert len(block)+sum(left) == cost
    assert trace(START+block)[1] == ('++++-----++' if cost == 72 else '++++------++')


def replay(path, swapped, e):
    first, second = zip(*path)
    left, right = ((0,)+second, (16,)+first) if swapped else ((16,)+first, (0,)+second)
    extra = sum(right)-sum(left)-e-1
    assert extra >= 1
    lword = (extra,)+left[::-1]
    rword = right[::-1]
    s, b, d = affine(lword)
    r, c, f = affine(rword)
    assert f == 2*d*(1 << e) and s == A*r and (b << (e+1)) == r+c
    period = f
    x = (-(b << e)*pow(s, -1, period)) % period or period
    time = len(rword)+sum(rword)
    for y in (x, x+period):
        z = 2*A*y+1
        lpos, rpos = [], []
        for i in range(time):
            assert y != z
            if y % 2:
                lpos.append(i)
            if z % 2:
                rpos.append(i)
            y, z = step(y), step(z)
        assert y == z and lpos[0] == e and rpos[0] == 0
        for seq, expected in ((lpos, lword), (rpos, rword)):
            assert tuple(v-u-1 for u, v in zip(seq, seq[1:]+[time])) == expected
    return x, period, time


def continuations(prefix, cap):
    # Try every positive gap pair, including both endpoint orientations.
    layers = [set() for _ in range(3)]
    hits = []

    def visit(state, suffix):
        t, u, c = state
        m = 1+len(prefix)+len(suffix)
        if 0 < len(suffix) <= 3:
            layers[len(suffix)-1].add(suffix)
        for x, y, v, swapped in ((t,u,c,False), (u,t,-c,True)):
            for e in range(y-x-1):
                if v == ((2**(e+1)-1) << x):
                    hits.append((suffix, replay(prefix+suffix, swapped, e)))
        for p in range(1, cap-t-m):
            for q in range(1, cap-u-m):
                child = backward(state, p, q)
                if child is not None:
                    visit(child, suffix+((p,q),))

    visit(trace(prefix)[0], ())
    return layers, hits


def check_pairs():
    common = START + HALF[:2]
    p = common + ((1,15),(9,14),(2,4),(5,12),(7,3),(12,6))
    q = common + ((1,7),(17,32),(4,3),(1,4),(9,6),(4,2))
    for path, z in ((p,2365), (q,31265)):
        assert trace(path)[0] == (64,78,z << 64)
        assert (z << 64) % A**2 == 665
        assert not continuations(path, 99)[1]
    a, hits = continuations(p, 100)
    b, missed = continuations(q, 100)
    assert a[:2] == b[:2] and list(map(len,a)) == [3,3,1]
    assert not b[2] and not missed
    assert hits == [(((6,4),(10,3),(1,2)), (51898081599010073263474851, 2**87, 100))]
    short = START + HALF[:3] + ((9,16),)
    assert not continuations(short, 53)[1]
    assert continuations(short, 55)[1] == [(((2,1),), (72583659997592, 2**48, 55))]


def main():
    if not __debug__:
        raise SystemExit('Assertions required')
    check_cycle(OLD, 74)
    check_cycle(LOOP, 72)
    for k in (0, 1, 2, 3, 6, 15, 32, 51, 128):
        path = START + LOOP*(k//2) + LOOP[:3+5*(k%2)]
        _, signs = trace(path)
        assert sum(u != v for u, v in zip(signs, signs[1:])) == k
        x, modulus, time = replay(path, k%2, 0)
        assert time == 36*(k+1) and modulus == 2**(31*(k+1))
        print(k, time, x if k < 4 else x.bit_length())
    check_pairs()
    print('Both cycles, parity words, first meetings and finite trees verified')


if __name__ == '__main__':
    main()
