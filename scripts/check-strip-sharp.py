"""双向整数证书：8:5 与 3:2 高度带。 Python >=3.8."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError('assertions required')
LOW, HIGH = 100001, 2**85 + 1
WITNESS = 31818615884618632590756346


def forward(n, width_ratio=F(8, 5)):
    cap = int(width_ratio * HIGH)
    # After i transitions: z_i=(m*z_0+c)/d. Unperturbed ratio m/d.
    width = width_ratio * F(200002, 200001)**n
    stack = [(0, 1, 0, 1, F(1), F(1))]
    count, candidates = 0, []
    while stack:
        i, m, c, d, lo, hi = stack.pop()
        if i == n:
            count += 1
            assert d > cap
            start = -c * pow(m, -1, d) % d
            if LOW <= start <= cap:
                candidates.append((start, (m*start+c)//d))
            continue
        for k in range(4):
            a, b = 3**k, 2**k
            r = F(a*m, 2*b*d)
            if max(hi, r) <= width * min(lo, r):
                stack.append((i+1, a*m, a*c+b*d, 2*b*d, min(lo, r), max(hi, r)))
    return count, candidates


def backward(n, width_ratio=F(8, 5)):
    cap = int(width_ratio * HIGH)
    h, g = width_ratio.numerator, width_ratio.denominator
    # Independent pruning: exact inverse affine forms, intersect real endpoint
    # intervals for [LOW,cap] and pairwise ratios <=h/g. No rotation bound.
    def visit(depth, forms, left, right):
        m, c, d = forms[-1]  # z_j=(m*z_n-c)/d
        if depth == n:
            assert d > cap
            end = c * pow(m, -1, d) % d
            if left <= end <= right:
                yield (m*end-c)//d, end
            return
        for k in range(4):
            a, b, e = 2**(k+1)*m, 2**k*(2*c+d), 3**k*d
            lo = max(left, (LOW*e+b+a-1)//a)
            hi = min(right, (cap*e+b)//a)
            if lo > hi:
                continue
            for u, v, w in forms:
                # Both comparisons are P*end <= R. Floor/ceil in integers.
                for p, r in ((g*a*w-h*u*e, g*b*w-h*v*e),
                             (g*u*e-h*a*w, g*v*e-h*b*w)):
                    if p > 0:
                        hi = min(hi, r//p)
                    elif p < 0:
                        lo = max(lo, -((-r)//p))
                    elif r < 0:
                        hi = lo-1
                if lo > hi:
                    break
            if lo <= hi:
                yield from visit(depth+1, forms+[(a,b,e)], lo, hi)
    return list(visit(0, [(1,0,1)], LOW, cap))


def records(y, n):
    # Standard Collatz steps, pairing odd steps with the next even step.
    out = [y]
    while len(out) < n:
        if y % 2:
            y = 3*y+1
            assert y % 2 == 0
            y //= 2
        else:
            y //= 2
            out.append(y)
    return out


if __name__ == '__main__':
    ys = records(WITNESS-1, 38)
    assert len(set(ys[:37])) == 37
    for shift in (0, 1):
        vals = [y+shift for y in ys]
        assert LOW <= min(vals[:37]) <= 2**85
        assert 5*max(vals[:37]) < 8*min(vals[:37])
        assert 5*max(vals) > 8*min(vals)
    for n, expected in ((36, [(WITNESS, ys[36]+1)]), (37, [])):
        count, f = forward(n)
        g = backward(n)
        print(n, count, f, g)
        assert f == g == expected

    # 3:2 带。正向剪枝只约束斜率，故必须再按原始轨道回放。
    def replay(pairs, n, shift):
        ok = set()
        for x, y in pairs:
            vals = [v + shift for v in records(x-1, n+1)]
            if vals[-1] != y-1+shift:
                continue
            top = min(min(vals), 2**85+shift)
            if top >= 100000+shift and 2*max(vals) <= 3*top:
                ok.add((x,y))
        return ok

    for n, words, kept, total in ((32,33,14,10), (33,34,0,0)):
        count, f = forward(n,F(3,2))
        g = backward(n,F(3,2))
        assert (count,len(f),len(g)) == (words,kept,total)
        for shift in (0,1):
            assert replay(f,n,shift) == replay(g,n,shift) == set(g)
        assert len({x for x,_ in g}) == total
        if n == 32:
            assert any(x == 17983109586009777191054444 for x,_ in g)
        print('3:2', n+1, 'records:', total, 'starts')
