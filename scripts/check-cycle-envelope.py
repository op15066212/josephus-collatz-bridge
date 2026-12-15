"""Exact rational certificate; no floating-point comparison, no trajectory cutoff."""
from fractions import Fraction as Q


def envelope(n):
    b = Q(3, 2)
    points = []
    x = Q(1)
    for _ in range(n):
        points.append(x)
        x /= 2
        while x < 1:
            x *= b
    assert len(set(points)) == n and max(points) < b
    total = sum(1 / y for y in points)
    peak = 0
    for x in sorted(points):
        peak = max(peak, x * total / n)
        total -= 1 / (3 * x)
    if n <= 64:
        direct = max(sum(x / y if y >= x else x / (b * y)
                         for y in points) / n for x in points)
        assert peak == direct
    return peak


if __name__ == '__main__':
    assert envelope(1) == 1 and envelope(2) == Q(17, 18)
    assert envelope(4) == Q(907, 1024)  # maximum is NOT the initial phase
    for k in (64, 389):
        c = envelope(k)
        bound = c * Q(200002, 200001) ** (k - 1)
        print(k, float(c), float(bound))
    assert Q(82414, 100000) < bound < Q(82415, 100000)
    log_lower = 2 * sum(Q(1, j * 5**j) for j in (1, 3, 5, 7, 9))
    assert Q(82415, 100000) < Q(2033, 1000) * log_lower
    # 对整圈的每个相对位置分别求和，不把漂移都按最大值算。
    assert k == 389
    r = Q(200001,200002)
    drift = (1-r**k)/(k*(1-r))
    assert (c-Q(2,9*34)) / drift < Q(20145,10000)*log_lower
    assert (c-Q(2,9*35)) / drift > Q(20145,10000)*log_lower
    print('3:2 ratio bound:', float((c-Q(2,9*34))/drift/log_lower))
