"""全正整数起点的报三重置语言；精确枚举适合短字，不声称多项式时间。"""
from bisect import bisect_right

from scripts.reset_blocks import floors, predecessors
from scripts.winner_windows import advance, thresholds


def entry_cap(k: int) -> int:
    """全程高于此值的 k 个输入只能产生旋转字。"""
    if k < 1:
        raise ValueError('positive length required')
    cap = 0
    for j, f in enumerate(floors(k)[1:], 1):
        n, d = 2**(3*j-f-1), 3**(2*j-f-1)
        cap = max(cap, (k*n-1)//(n-d))
    return cap


def rotation_words(k: int) -> set[int]:
    """从截距 0 起依次穿过切点；最高有效位对应最早的记录。"""
    if k < 1:
        raise ValueError('positive length required')
    f = floors(k)
    word = sum((f[j]-f[j-1]) << (k-j) for j in range(1, k+1))
    result = {word}
    order: list[int] = []
    for i in range(1, k+1):
        rank = sum(f[j]+f[i-j] < f[i] for j in range(1, i))
        order.insert(rank, i)
    for j in order:
        # 第 j 个前缀和加一，若有下一位，它就减一。
        word += 1 << max(0, k-j-1)
        result.add(word)
    return result


def all_words(k: int) -> set[int]:
    """返回所有长度 k 的重置字，含前导零，编码方式同 rotation_words。"""
    cap = entry_cap(k)
    ds = thresholds(cap << (k-1))
    result = rotation_words(k)

    def bit(y: int) -> int:
        while ds[-1] <= 2*y:
            ds.append((3*ds[-1]+1)//2)
        return 1 if 8*y < 3*ds[bisect_right(ds, 2*y)] else 0

    for y in range(1, cap+1):
        tail, v = 0, y
        for _ in range(k):
            v, _ = advance(v)
            tail = 2*tail + bit(v)
        result.add(tail)
        if 2*y <= cap:
            continue
        # 只保留在首次低点 y 之前严格高于 cap 的逆路径。
        stack = [(y, 0, 0)]
        while stack:
            v, h, prefix = stack.pop()
            if h == k-1:
                continue
            longer = prefix + (bit(v) << h)
            for z in predecessors(v):
                if z > cap:
                    result.add((longer << (k-h-1)) + (tail >> (h+1)))
                    stack.append((z, h+1, longer))
    return result


def phase_witness(index: int = 525, terms: int = 620) -> tuple[int, int, int]:
    """Candidate p/q and a strict lower bound on 1/(q*|q*rho-p|)."""
    from fractions import Fraction as F
    from scripts.rational_bounds import log_bounds
    if index < 0:
        raise ValueError('nonnegative convergent index required')
    a, b = log_bounds(F(2), terms)
    c, d = log_bounds(F(3, 2), terms)
    lo, hi = 2-b/c, 2-a/d
    # Only a candidate comes from the midpoint. Verify it on the entire enclosure.
    t = (lo+hi)/2
    u, v, p, q = 0, 1, 1, 0
    for i in range(index+1):
        digit = t.numerator//t.denominator
        u, p = p, digit*p+u
        v, q = q, digit*q+v
        if i < index:
            if t == digit:
                raise ValueError('precision exhausted')
            t = 1/(t-digit)
    err = max(abs(q*lo-p), abs(q*hi-p))*q
    score = (err.denominator-1)//err.numerator
    if score < 3:
        raise ValueError('not certified; increase terms or try a different index')
    return p, q, score


def word_capacity(rounds: int, errors: int) -> int:
    """Maximum m-bit outputs with feedback; count the clipped final prediction."""
    from math import comb
    if min(rounds, errors) < 0:
        raise ValueError('nonnegative round and error budgets required')
    return sum(comb(rounds+1, 2*j) for j in range(min(errors, (rounds+1)//2)+1))


def double_cover_prefix(length: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Rotation and its half-speed lift: (reset bits, numbers of odd rounds)."""
    f = floors(length)
    return (tuple(j-i for i, j in zip(f, f[1:])),
            tuple(2+j//2-i//2 for i, j in zip(f, f[1:])))


def double_cover_start(length: int) -> int:
    """One positive integer realizing the prefix, not necessarily the smallest."""
    if length < 1:
        raise ValueError('positive prefix length required')
    _, odds = double_cover_prefix(length)
    # Along the accelerated parity word, the current affine map is (a*x+c)/step.
    a, c, step = 1, 0, 1
    for count in odds:
        for _ in range(count):
            a, c, step = 3*a, 3*c+step, 2*step
        step *= 2
    residue = (-c*pow(a, -1, step)) % step
    # entry_cap controls the distance to every upper cut, including the last.
    floor = 6*entry_cap(length)*(step+1)
    d = 1
    while d < floor:
        d = (3*d+1)//2
    left = (d+2)//3
    return left+(residue-left) % step


def centre_labels(bits: tuple[int, ...], answers: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Finite prefix of the centre-label construction; rows give centre indices in label order.

    In each row the chosen answers are sorted. After a row, all previously
    unlabelled integers through its largest answer are frozen (default label 0).
    An unfinished row is omitted; this is not an unboundedness test.
    """
    if (len(bits) != len(answers) or any(b not in (0, 1) for b in bits)
            or any(a < 0 for a in answers)):
        raise ValueError('a binary word and equally many nonnegative answers required')
    rows: list[tuple[int, ...]] = []
    bound = end = -1
    while True:
        radius = len(rows)
        pending: dict[tuple[int, ...], dict[int, int]] = {}
        for i in range(end+1+radius, len(bits)-radius):
            if answers[i] <= bound:
                continue
            group = pending.setdefault(bits[i-radius:i+radius+1], {})
            group.setdefault(answers[i], i)
            if len(group) == radius+2:
                rows.append(tuple(group[a] for a in sorted(group)))
                bound = max(group)
                end = i+radius
                break
        else:
            return rows


def first_returns(bits: tuple[int, ...], width: int) -> list[tuple[int, int]]:
    """Consecutive occurrences of equal words, including overlapping windows."""
    if width < 1 or any(bit not in (0, 1) for bit in bits):
        raise ValueError('positive width and binary record required')
    previous: dict[tuple[int, ...], int] = {}
    pairs = []
    for j in range(len(bits)-width+1):
        word = bits[j:j+width]
        if word in previous:
            pairs.append((previous[word], j))
        previous[word] = j
    return pairs


def return_conflicts(start: int, length: int, width: int, offset: int) -> list[tuple[int, int, int, int]]:
    """(left start, first return, left odd count, right odd count); no height filter."""
    if min(start, length) < 1 or not 0 <= offset < width:
        raise ValueError('positive sample parameters and an offset inside the word required')
    inputs, bits = _sample_bits(start, length)
    out = []
    for i, j in first_returns(bits, width):
        a = advance(inputs[i+offset])[1]
        b = advance(inputs[j+offset])[1]
        if a != b:
            out.append((i, j, a, b))
    return out


def _sample_bits(start: int, length: int) -> tuple[list[int], tuple[int, ...]]:
    from scripts.winner_windows import certificate, sample
    states = sample(start, length+1)
    ds = thresholds(max(states))
    inputs = states[:-1]
    return inputs, tuple(certificate(x, ds)[0] for x in inputs)


def visit_loads(start: int, length: int, ceiling: int) -> dict[tuple[int, ...], int]:
    """Group low samples by the next m reset bits, omitting incomplete windows."""
    from collections import Counter
    if min(start, length, ceiling) < 1:
        raise ValueError('positive start, sample count and ceiling required')
    inputs, bits = _sample_bits(start, length)
    if len(set(inputs)) != length:
        raise ValueError('sample inputs must be distinct')
    m = ceiling.bit_length()
    return dict(Counter(bits[i:i+m] for i in range(length-m+1) if inputs[i] <= ceiling))


def low_visit_blocks(start: int, length: int, ceiling: int) -> tuple[int, int, int, int]:
    """Low samples, low round inputs, block width and greedy full blocks.

    Omit the final group of accelerated rounds, not the final sample input.
    Does not require or certify distinctness: check it separately for the bound.
    """
    if min(start, length, ceiling) < 1:
        raise ValueError('positive start, sample count and ceiling required')
    top = 2*ceiling
    width = top.bit_length()
    low = visits = blocks = remaining = 0
    x = start
    for _ in range(length-1):
        low += int(x <= ceiling)
        y, odd = advance(x)
        # Group inputs increase up to and including 2*y. Only the initial
        # run can be low, even if almost all of this group lies above top.
        size = odd+1
        if x > top:
            prefix = 0
        elif 2*y <= top:
            prefix = size
        else:
            prefix, hi = 1, odd
            while prefix < hi:
                mid = (prefix+hi)//2
                if ((x+1) >> mid)*3**mid <= top+1:
                    prefix = mid+1
                else:
                    hi = mid
        visits += prefix
        if prefix > remaining:
            new = (prefix-remaining+width-1)//width
            blocks += new
            remaining += new*width
        remaining = max(0, remaining-size)
        x = y
    return low+int(x <= ceiling), visits, width, blocks-int(remaining > 0)


def feedback_errors(start: int, length: int, width: int) -> int:
    """Offline minimum mistakes; each aligned block starts with the same state.

    Prediction at offset j sees the whole reset block and the true j past
    counts within it. No block identifier or partial last block is allowed.
    """
    from collections import Counter, defaultdict
    from scripts.winner_windows import certificate
    if min(start, length, width) < 1 or length % width:
        raise ValueError('positive inputs and complete blocks required')
    x = start
    ds = thresholds(start)
    rows: dict[tuple[tuple[int, ...], tuple[int, ...]], Counter[int]] = defaultdict(Counter)
    for _ in range(length // width):
        bits, odds = [], []
        for _ in range(width):
            y, count = advance(x)
            if ds[-1] <= 2*y:
                ds = thresholds(y)
            bits.append(certificate(x, ds)[0])
            odds.append(count)
            x = y
        key = tuple(bits)
        for j, a in enumerate(odds):
            rows[key, tuple(odds[:j])][a] += 1
    return length - sum(max(row.values()) for row in rows.values())


if __name__ == '__main__':
    for length in range(1, 15):
        print(length, entry_cap(length), len(all_words(length)))
