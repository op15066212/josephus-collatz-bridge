"""Independent replay of the finite odd-seat envelope conjectured interface.

The full reference scan ends only after an explicit capacity exit or an
actual repeated integer state, not when a provisional clock is exhausted.
"""


def step(x):
    return 3*x+1 if x % 2 else x//2


def seat(x):
    return x + (x-1)//2


def full_scan(n, capacity):
    values = set()
    for _ in range(3*capacity+3):
        if n in values or (n % 2 and seat(n) > capacity):
            return values
        values.add(n)
        n = step(n)
    raise AssertionError("no actual exit or repeat in conservative integer-state envelope")


def clock_scan(n, capacity):
    L = capacity - capacity//3
    bound = 2*((L+1)//2)+(L+3)//4
    found = set()
    peak = 0
    for _ in range(bound+1):
        if n % 2:
            peak = max(peak, seat(n))
        if peak <= capacity:
            found.add(n)
        n = step(n)
    return found


def test():
    count = positives = 0
    previous = {n: set() for n in range(1,100,2)}
    for capacity in range(65):
        known = {n: full_scan(n,capacity) for n in range(1,100,2)}
        for n, expected in known.items():
            values = clock_scan(n, capacity)
            assert values == expected, (n,capacity)
            assert previous[n] <= values, (n,capacity)
            previous[n] = values
            if any(values & other for m, other in known.items() if m < n):
                positives += 1
            count += 1
    assert not (clock_scan(13,18) & clock_scan(3,18))
    assert clock_scan(13,19) & clock_scan(3,19)
    assert not (clock_scan(1,3) & clock_scan(3,3))
    assert clock_scan(1,7) & clock_scan(3,7)
    print(f'bounded seed-capacity set equality cases: {count}; smaller-meeting positives: {positives}')


if __name__ == '__main__':
    test()