"""Cross-check the accelerated first-drop count by ordinary integer rows."""

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def clear(m):
    return (3 * m + 1) ** 2966 < 2**4701 * m**2966


assert clear(1166400) and not clear(1166399)
assert 665 * 4701 - 2966 * 1054 == 1 and 2**1054 < 3**665
row = [1]
h = 0
for j in range(1, 5755):
    while 3 ** (h + 1) < 2**j:
        h += 1
    assert h == 2966 * j // 4701
    row = [x + y for x, y in zip([0] + row, row + [0])][: j - h]
    if j in (4, 8, 12, 16):
        for step in (1, 3):
            hits = 0
            for x in range(1166400, 1166400 + step * 2**j, step):
                y = x
                for _ in range(j):
                    y = (3 * y + 1) // 2 if y % 2 else y // 2
                    if y < x:
                        break
                else:
                    hits += 1
            assert sum(row) == hits
    if j in (317, 5754):
        n = sum(row)
        scale = 10**14 if j == 317 else 10**98
        digits = n * scale // 2**j
        assert digits == (2728352 if j == 317 else 5111610)
        print(j, digits, '<= count *', scale, '/ block size <', digits+1)

# No residue grouping: compare both first drops directly.
longest = 0
witness = 0
for x in range(2, 1166400):
    y, num, den = x, 1, 1
    for j in range(1, 225):
        if y % 2:
            num *= 3
            y = (3*y+1)//2
        else:
            y //= 2
        den *= 2
        assert (num < den) == (y < x), (x, j)
        if y < x:
            if j > longest:
                longest, witness = j, x
            break
    else:
        raise AssertionError(x)
assert (longest, witness) == (224, 1126015)
print('small-start maximum:', longest, witness)
