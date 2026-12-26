"""Independently replay the same-capacity odd-meeting conversion."""
from collections import defaultdict
from itertools import combinations


def step(x):
    q, r = divmod(x, 2)
    return 3*x+1 if r else q


def seat(x):
    return x + (x-1)//2 if x % 2 else 0


def trace(x, n):
    out = [x]
    for _ in range(n):
        x = step(x)
        out.append(x)
    return out


def repair(n, a, m, b):
    left, right = trace(n, a), trace(m, b)
    joint = max(map(seat, left+right))
    assert left[a] == right[b]
    i, j = a, b
    while left[i] % 2 == 0:
        assert i > 0 and j > 0
        if left[i-1] != right[j-1]:
            break
        i -= 1
        j -= 1
    mid = left[i]
    assert mid == right[j]
    kind = "already-odd" if (i, j) == (a, b) else "rewind"
    while mid % 2 == 0:
        assert i > 0 and j > 0
        kind = "cross-branch-then-halve"
        mid //= 2
        i += 1
        j += 1
    lnew, rnew = trace(n,i), trace(m,j)
    assert lnew[-1] == rnew[-1] == mid
    bound = max(map(seat, lnew+rnew))
    assert bound <= joint
    return kind, (n,a,m,b,i,j,mid,joint,bound)


def main():
    all_ends = defaultdict(list)
    checked, modes, examples = 0, set(), {}
    for n in range(1, 64, 2):
        out = trace(n, 39)
        for t, x in enumerate(out):
            all_ends[x].append((n,t))
        for a in range(len(out)):
            for b in range(len(out)-a):
                assert max(map(seat,out[:a+b+1])) == max(
                    max(map(seat,out[:a+1])), max(map(seat,out[a:a+b+1])))
    for pairs in all_ends.values():
        for (n,a),(m,b) in combinations(pairs,2):
            if n == m:
                continue
            kind, details = repair(n,a,m,b)
            modes.add(kind)
            checked += 1
            examples.setdefault(kind,details)
    assert modes == {"already-odd", "rewind", "cross-branch-then-halve"}
    print(f"bounded clock/capacity decompositions: {32*820}")
    print(f"distinct-odd-seed common endpoints checked: {checked}")
    for kind, details in sorted(examples.items()):
        print(kind, "(n,a,m,b,i,j,odd,old-cap,new-cap) =", details)
    # Rewinding is necessary within budget: the next odd is too high.
    assert trace(11,2) == [11,34,17]
    assert trace(7,3) == [7,22,11,34]
    assert seat(11) < seat(17)
    assert repair(11,1,7,3)[1][6] == 11
    # Conversely, no odd merge is possible within both original clocks.
    assert trace(3,1)[1] == trace(13,3)[3] == 10
    assert not ({x for x in trace(3,1) if x % 2} & {x for x in trace(13,3) if x % 2})
    assert repair(3,1,13,3)[1][6] == 5
    # Repeating the closed 1 -> 4 -> 2 -> 1 segment never raises capacity.
    for r in (1, 4, 2):
        for k in range(1, 25):
            assert max(map(seat, trace(r,3*k))) == max(map(seat, trace(r,3)))


if __name__ == "__main__":
    main()