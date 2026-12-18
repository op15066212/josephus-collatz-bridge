"""Verify the six full progressions in docs/PairedClasses.md by affine iteration."""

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
    # Solve (1) independently by modular inversion. No orbit formulas below.
    def length(i):
        return (3 ** (i + 4)).bit_length() - (i + 6)

    k, ell = length(n - 1), length(n)
    e, c = 2 ** (n + 1), 3 ** (n + 1)
    assert period == 2 ** (n + 2 + ell) and time == 10 + 2 * n + ell
    assert len(residues) == len(set(residues)) == k
    for a, q in enumerate(residues):
        assert q == (-c - e * (2 ** a - 3)) * pow(27 * c, -1, period) % period
        assert q % 2 == 1
        first_drop((16 * period, 16 * q - 1), time)
        first_drop((24 * period, 24 * q - 1), 8)
    print(f'N={n}: {k} residue classes modulo {period}, first drops ({time}, 8)')


if __name__ == '__main__':
    check(2, 64, 16, [61])
    check(8, 65536, 32, [27117, 18413, 1005, 31725, 27629])
