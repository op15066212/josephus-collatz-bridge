"""Independent standard-step checks for the mixed one/two-halving family."""
from pathlib import Path
from runpy import run_path


def odd_step(n):
    assert n % 2
    y = 3*n + 1
    halves = 0
    while y % 2 == 0:
        halves += 1
        y //= 2
    return y, halves


def word(y, blocks):
    for _ in range(blocks):
        start = y
        double = 0
        for _ in range(8):
            y, h = odd_step(y)
            if h > 2:
                return False
            double += h == 2
            if double > 1:
                return False
            assert 4*y >= 3*start
        if double != 1:
            return False
        assert y >= 12*start
    return True


def main():
    assert odd_step(159) == (239, 1)
    assert word(159, 1) and word(239, 1)
    for x, a in [(135, 9), (159, 1), (2001, 13)]:
        good = [0]
        for j in range(1, 4):
            good = [t for r in good for k in range(512)
                    if word(x + 2*a*(t := r + k*512**(j-1)), j)]
            assert len(set(good)) == 8**j
            assert all(word(x + 2*a*(t + 29*512**j), j) for t in good)

    graph = run_path(str(Path(__file__).with_name("check-thin-band.py")))
    for base in (16384, 16385, 16391):
        height = 24*base - 1
        root = graph["group_by_rank"](height)
        labels = set()
        for n in range(base, base + base//4 + 1):
            if n % 8 != 7:
                continue
            y = odd_step(odd_step(n)[0])[0]
            if not word(y, 1):
                continue
            z = n
            for _ in range(10):
                z, h = odd_step(z)
                assert h <= 2 and z > base + base//4
            assert z > height
            assert root(n) not in labels
            labels.add(root(n))
        assert len(labels) >= 8
    assert 64**16 < 12**27
    print("Three progressions, depths 1–3, three rank graphs and 159 → 239")


if __name__ == "__main__":
    main()
