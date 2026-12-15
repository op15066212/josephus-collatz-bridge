"""Exact count of lifted rotation words; compare against direct enumeration."""
from fractions import Fraction as F
from itertools import product

B = F(3, 2)


def count_words(length, width):
    assert 1 <= width < B**2
    points = [F(1)]
    for _ in range(length):
        p = points[-1] / 2
        while p < 1:
            p *= B
        points.append(p)
    assert len(set(points)) == length + 1
    return sum(2**(sum((p / x if p >= x else B * p / x) <= width / B
                       for p in points) - 1) for x in points)


def direct(length, width):
    count = 0
    for word in product(range(4), repeat=length):
        path = [F(1)]
        for a in word:
            path.append(path[-1] * B**a / 2)
        count += max(path) <= width * min(path)
    return count


if __name__ == '__main__':
    for n in range(6):
        for w in (B, F(8, 5), F(27, 16), F(19, 10)):
            assert direct(n, w) == count_words(n, w)
    width = F(8, 5) * F(200002, 200001)**32
    assert B**53 * width < 2**32 < B**54 * width
    assert F(3, 5) * 2**85 < 2**86
    print('32 transitions:', count_words(32, width))
    assert count_words(32, width) == 784
