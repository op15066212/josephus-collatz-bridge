"""Exact rational certificate; no floating-point comparison, no trajectory cutoff."""
from fractions import Fraction as Q

if __package__:
    from .rotation_envelope import B, envelope, phases
else:
    from rotation_envelope import B, envelope, phases

if not __debug__:
    raise RuntimeError('请勿使用 -O')


def direct(n):
    points = phases(n)
    assert len(set(points)) == n and max(points) < B
    return max(sum(x / y if y >= x else x / (B * y)
                   for y in points) / n for x in points)


if __name__ == '__main__':
    for n in range(1, 65):
        assert envelope(n) == direct(n)
    assert len(set(phases(389))) == 389 and max(phases(389)) < B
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
