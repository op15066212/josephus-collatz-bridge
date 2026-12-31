"""Check separated outlets and the failure of mere divisibility."""
from math import isqrt
from pathlib import Path
from runpy import run_path


def prefix(x, height):
    seen = set()
    while x <= height:
        assert x not in seen
        seen.add(x)
        x = x//2 if x % 2 == 0 else 3*x+1
    return seen


def main():
    tools = run_path(str(Path(__file__).with_name("check-thin-band.py")))
    # Both 64 and 96 are divisible by 32, but 63 reaches 95.
    assert 4*2**4 <= 3**4
    assert all((x+1) % 32 == 0 for x in (63, 95))
    assert prefix(63, 252) & prefix(95, 252) == {95}
    assert tools["group_by_rank"](252)(63) == tools["group_by_rank"](252)(95)
    for base, p in ((4096, 1), (8192, 1), (16384, 2), (32768, 2)):
        for k, d in ((2, 2), (3, 3), (4, 4), (5, 4), (8, 6)):
            assert k*2**d <= 3**d
            height = k*base
            root = tools["group_by_rank"](height)
            states, labels = set(), set()
            for x in range(base, base+base//p+1):
                if (x+1) % 2**(d+2) != 2**(d+1):
                    continue
                visited = prefix(x, height)
                assert len(visited) <= 2*d
                assert not (visited & states)
                states.update(visited)
                assert root(x) not in labels
                labels.add(root(x))
            count = tools["exceptions"](base, p, height)
            assert count >= len(labels)-1
            assert base < p*2**(d+2)*(count+3)
            assert count > isqrt(base)
            if base == 8192 and k == 2:
                assert len(labels) == 512 and count == 6490
    print("20 height budgets, distinct prefixes and rank components, 63 vs 95")


if __name__ == "__main__":
    main()
