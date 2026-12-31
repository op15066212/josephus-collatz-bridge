"""Independent integer checks for the short-band rank criterion."""
from collections import Counter
from math import isqrt


def step(x):
    return x//2 if x % 2 == 0 else 3*x+1


def anchor(x):
    assert x > 0
    return x//(x & -x)


def check_tree(root, depth):
    # Derive the four branches from standard steps, not a residue table.
    paths = [(root, 0, 0)]
    for d in range(1, depth+1):
        new = []
        for z, total, cost in paths:
            children = []
            for e in range(2, 14):
                w, rem = divmod((z << e)-1, 3)
                if rem or w % 3 == 0:
                    continue
                assert w % 2 == 1
                x = w
                for _ in range(e+1):
                    x = step(x)
                assert x == z
                children.append((w, e))
            assert len(children) == 4
            for (w, e), bound in zip(children, (5, 7, 11, 13), strict=True):
                assert e <= bound
                new.append((w, total+e, cost+bound))
        paths = new
        assert len({anchor(w) for w, _, _ in paths}) == 4**d
        for (w, e, c), (_, _, other) in zip(paths, reversed(paths)):
            assert c+other == 18*d
            assert ((root-1) << e)+3**d <= 3**d*w <= root << e
        assert 2*sum(c <= 9*d for _, _, c in paths) >= len(paths)
    return sum(c <= 9*depth for _, _, c in paths)


def group_by_rank(height):
    # Generate edges solely from the ordered survivors in a sweep by 3.
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    rank = 0
    for seat in range(1, height//2+1):
        if seat % 3:
            rank += 1
            if rank % 2 == 0:
                parent[find(rank-1)] = find(anchor(seat))
    return find


def terminal(x, height):
    # Follow the deterministic graph until its exit or a cycle.
    path = {}
    while x <= height and x not in path:
        path[x] = len(path)
        last = x
        x = step(x)
    if x > height:
        return 'exit', last
    return 'cycle', min(z for z, i in path.items() if i >= path[x])


def exceptions(base, p, height):
    # For P >= 1 the band is at most a doubling wide. If two numbers
    # share an anchor and one exceeds H, that anchor must be exempt.
    labels = {anchor(y): y for y in range(base, base+base//p+1)}
    leader = group_by_rank(height)
    left = {}
    right = {}
    sizes = Counter()
    for label, y in labels.items():
        if y > height:
            continue
        a, b = leader(label), terminal(y, height)
        assert left.setdefault(a, b) == b
        assert right.setdefault(b, a) == a
        sizes[a] += 1
    return len(labels)-max(sizes.values(), default=0)


def first_height(base, p):
    cap = isqrt(isqrt(base))
    lo, hi = 0, 2*base
    while exceptions(base, p, hi) > cap:
        hi *= 2
        assert hi <= 2**20
    while lo+1 < hi:
        mid = (lo+hi)//2
        if exceptions(base, p, mid) <= cap:
            hi = mid
        else:
            lo = mid
    return hi, exceptions(base, p, hi-1), exceptions(base, p, hi)


def main():
    for n in (1, 2, 4, 5, 7, 8, 100, 4648):
        assert check_tree(n, 7) == 8927
    print("8 trees, 16384 distinct odd leaves each, 8927 within weight 63")
    for p, a, b in [(1, 2, 1), (5, 5, 3), (10, 8, 5), (100, 149, 94)]:
        assert 3**b < 2**a and p*2**a < (p+1)*3**b
    samples = [(81, 3, 9232, 9, 0), (256, 4, 9232, 23, 0),
               (1024, 10, 12148, 6, 5), (4096, 100, 20788, 9, 8)]
    for base, p, height, before, after in samples:
        assert first_height(base, p) == (height, before, after)
        assert after**4 <= base < before**4
    print("4 sharp connected-band thresholds, ranks vs standard orbits")


if __name__ == "__main__":
    main()
