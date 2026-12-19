"""Verify selected paired-drop progressions by affine iteration."""

if not __debug__:
    raise RuntimeError('Run with assertions enabled')


def first_drop(start, time):
    """Each pair (A, B) stands for A*t+B for every integer t >= 0."""
    slope, base = start
    for step in range(time):
        assert slope >= start[0] and base >= start[1], (step, 'earlier drop')
        assert slope % 2 == 0, (step, 'parity depends on t')
        if base % 2:
            slope, base = 3 * slope, 3 * base + 1
        else:
            slope, base = slope // 2, base // 2
    assert slope <= start[0] and base < start[1], (time, 'not a strict drop')


def check(n, period, time, residues):
    # Check the congruence directly, without a second modular inverse.
    k, ell = length(n - 1), length(n)
    e, c = 2 ** (n + 1), 3 ** (n + 1)
    assert period == 2 ** (n + 2 + ell) and time == 10 + 2 * n + ell
    assert len(residues) == len(set(residues)) == k
    for a, q in enumerate(residues):
        assert 0 < q < period
        assert (c * (27*q + 1) + e * (2**a - 3)) % period == 0
        assert q % 2 == 1
        first_drop((16 * period, 16 * q - 1), time)
        first_drop((24 * period, 24 * q - 1), 8)
    print(f'N={n}: {k} residue classes modulo {period}, first drops ({time}, 8)')


def length(i):
    """Least nonnegative j with 2**(i+6+j) > 3**(i+4)."""
    return (3 ** (i + 4)).bit_length() - (i + 6)


def check_parameter(n):
    """Check the constructed residue classes for one parameter n >= 2."""
    k, ell = length(n - 1), length(n)
    period = 2 ** (n + 2 + ell)
    c, e = 3 ** (n + 1), 2 ** (n + 1)
    inverse = pow(27*c, -1, period)
    residues = [
        (-c - e * (2 ** a - 3)) * inverse % period
        for a in range(k)
    ]
    check(n, period, 10 + 2 * n + ell, residues)


if __name__ == '__main__':
    for n in range(2, 21):
        if n == 2:
            check(2, 64, 16, [61])
        elif n == 8:
            check(8, 65536, 32, [27117, 18413, 1005, 31725, 27629])
        else:
            check_parameter(n)
