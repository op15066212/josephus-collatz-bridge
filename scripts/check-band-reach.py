"""Compare entire bounded standard prefixes against reverse minimax paths."""
from heapq import heappop, heappush


def anchor(n):
    return n // (n & -n)


def forward(y):
    x = y
    seen = set()
    while x <= y and x not in seen:
        seen.add(x)
        x = x//2 if x % 2 == 0 else 3*x+1
    return seen


def inverse(target, limit):
    # The initial value is charged too. Stop at the first arrival.
    best = {}
    queue = [(target, target)]
    while queue:
        cost, v = heappop(queue)
        if v in best or cost > limit:
            continue
        best[v] = cost
        heappush(queue, (max(cost, 2*v), 2*v))
        if v % 6 == 4:
            heappush(queue, (cost, (v-1)//3))
    return best


def main():
    checks = 0
    for base, p in ((81, 3), (256, 4), (4096, 100), (4096, 10), (16384, 2)):
        high = base+base//p
        seen = {y: forward(y) for y in range(base, high+1)}
        counts = []
        for x in (1, 2, 3, 4, 5, 6, 7, 11, 27, 47, 63, 205, base):
            rev = inverse(x, high)
            labels = set()
            for y, path in seen.items():
                assert (x in path) == (rev.get(y) == y)
                if x in path:
                    labels.add(anchor(y))
                    assert x == y or y % 2 == 0
                checks += 1
            if x % 3 == 0:
                assert labels <= {anchor(x)}
            counts.append(len(labels))
        if (base, p) == (16384, 2):
            assert counts[:7] == [1218, 1218, 1, 1218, 1132, 1, 209]
        print(base, p, counts)
    assert 3 in forward(3) and 3 in forward(6) and 3 in forward(12)
    assert 1 not in forward(3) and 1 in forward(16)
    assert checks == 113581
    print("own-peak comparisons", checks)


if __name__ == "__main__":
    main()
