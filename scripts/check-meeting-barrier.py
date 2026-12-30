"""Check simultaneous clock exclusions with standard steps and complete inverse layers."""


def step(x):
    return x//2 if x % 2 == 0 else 3*x+1


def blocked(x, a, b):
    y = x
    for _ in range(a+1):
        layer = {y}
        for _ in range(b+1):
            if min(layer) < x:
                return False
            layer = {2*z for z in layer} | {(z-1)//3 for z in layer if z % 6 == 4}
        y = step(y)
    return True


def main():
    cases = 0
    for a in range(8):
        for b in range(10):
            # Independent CRT construction, including the minimal residue.
            u, v = 2**(a+2), 3**(b+1)
            base = v * (-pow(v, -1, u) % u)
            for x in (base, base + u*v, base + u*v*10**24):
                assert x > 1 and (x+1) % u == x % v == 0
                assert blocked(x, 2*a+1, b), (a, b, x)
                cases += 1
    # Without ternary divisibility, 11 has the smaller direct source 7.
    assert (11+1) % 4 == 0 and step(step(7)) == 11
    assert not blocked(11, 1, 2)
    # Without the binary constraint, 6 descends on the first step.
    assert 6 % 3 == 0 and not blocked(6, 1, 0)
    assert blocked(27, 94, 16) and not blocked(27, 95, 1)
    assert blocked(7, 9, 16) and not blocked(7, 10, 1)
    print(cases, "clock boxes, two missing hypotheses, two exact endpoints: PASS")


if __name__ == "__main__":
    main()
