"""Check finite A6 return and crossing records. No blank-tape entry assumed here.

Machine and word definitions: google-deepmind/cryptids, artifacts/a6/PROOF.md
at b4d84c3c5a9561a5b5eaac611262014a367e8446. Independent literal simulation.
"""
from bisect import bisect_right

if not __debug__:
    raise RuntimeError("Assertions required")

# (written bit, head displacement, new state), indexed by read bit.
RULE = {
    'A': ((1, 1, 'B'), (0, -1, 'F')),
    'B': ((1, 1, 'C'), (0, 1, 'A')),
    'C': ((1, -1, 'D'), (0, 1, 'B')),
    'D': ((0, -1, 'E'), (0, -1, 'C')),
    'E': ((0, -1, 'A'), (0, -1, 'C')),
    'F': ((0, -1, 'B'), None),
}
X, Y, Z = '10', '01', '00'
P = X*8 + Y*10 + Z
Q = X*36 + Y*17 + Z + X*91 + Y*38 + Z + X*15 + Y*93 + Z


def configuration(n, size):
    u = X + Y + Z + X*8 + Z + X*5 + Y*11 + Z
    tail = Y*9 + Z + X*21 + Y*41 + Z + X*15 + Y*93 + Z
    w = X*14 + Z + X*5 + Z + X
    left = -363 - 102*n
    word = u + P*n + X*size + tail + Q*n + w
    head = 2*size + 103 + 522*n
    assert left + len(word) == head
    ones = {left+i for i, bit in enumerate(word + Y*6) if bit == '1'}
    assert len(ones) == size + 231 + 308*n
    a = left + len(u)
    b = a + len(P)*n
    c = b + 2*size + len(tail)
    return head, ones, (a, b, c)


def verify(n, size):
    head, ones, starts = configuration(n, size)
    final_head, final_ones, ends = configuration(n+1, size)
    blocks = (P, X, Q)
    copies = (n, size, n)
    cuts = []
    for a, b, word, offset, count, shift in zip(
            starts, ends, blocks, (1, 4, 1), copies, (-102, -64, -64)):
        width = len(word)
        lo = a + offset*width
        hi = lo + width
        assert b-a == shift and b <= lo < hi <= b + (count + (word != X))*width
        assert a <= lo < hi <= a + count*width
        cuts.extend((lo, hi))
    assert sorted(set(cuts)) == cuts and min(head, final_head) >= cuts[-1]
    records = [[] for _ in cuts]
    steps = [0]*7
    initial = [0]*7
    for x in ones:
        initial[bisect_right(cuts, x)] += 1
    assert initial[1::2] == [18, 1, 290]
    # Twice the change in local ink, minus crossings at the left boundary
    # counted in either direction, plus crossings on the right boundary.
    residual = [0]*7
    low = [0]*7
    high = [0]*7
    state = 'B'
    segment = 6
    last_entry = [None]*7
    turns = [0]*7
    duration = 384*size + 167034 + 119808*n
    for _ in range(duration):
        before = head in ones
        rule = RULE[state][before]
        assert rule is not None
        bit, move, state = rule
        if bit:
            ones.add(head)
        else:
            ones.discard(head)
        steps[segment] += 1
        residual[segment] += 2*(bit-before)
        head += move
        dest = bisect_right(cuts, head)
        if dest != segment:
            i = min(segment, dest)
            records[i].append((move, state))
            residual[i] += 1
            residual[i+1] -= 1
            if segment % 2:
                assert residual[segment] == 0
                turns[segment] += last_entry[segment] == i
            last_entry[dest] = i
        for j in (segment, dest) if dest != segment else (segment,):
            low[j] = min(low[j], residual[j])
            high[j] = max(high[j], residual[j])
        segment = dest
    assert (state, head, ones) == ('B', final_head, final_ones)
    assert sum(residual) == 616
    for j in (1, 3, 5):
        assert records[j-1] == records[j]
    assert [len(r) for r in records] == [198, 198, 192, 192, 192, 192]
    assert steps[1::2] == [7296, 384, 112512]
    assert turns[1::2] == [70, 0, 64]
    assert low == [-1, -5, -17, -1, -3, -3, 0]
    assert high == [301, 5, 5, 3, 5, 5, 328]
    assert sum(low[::2]) + min(low[1::2]) == -26
    assert sum(high[::2]) + max(high[1::2]) == 644
    print(n, size, duration, low, high)


if __name__ == '__main__':
    assert 384*791761176 + 167034 + 119808*8 == 304037417082
    assert 7296 + 112512 == 2*59904 == 119808
    verify(8, 96)
    verify(11, 117)
