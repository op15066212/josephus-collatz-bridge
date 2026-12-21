"""逆取样树的整数下界证书。定义、证明和两种时钟见 docs/InverseCover.md。"""
from fractions import Fraction as F

from scripts.rational_bounds import log_bounds
from scripts.record_pressure import LOG2, LOGB
from scripts.winner_windows import thresholds


def transfer(weights: list[int], *, odd_only: bool = False, factors: tuple[int, ...] = ()) -> list[int]:
    """模 3^b，各个合法分支分别对未知高位取最小值。"""
    size = len(weights)
    if size < 3 or min(weights) < 0:
        raise ValueError('nonnegative weights on a power of three >= 3 required')
    if factors and (3**len(factors) != size or min(factors) < 0):
        raise ValueError('one nonnegative multiplier per ternary digit required')
    base = factors[0] if factors else 1
    multipliers = iter(factors[1:])
    result = [0]*size if odd_only else [base*weights[2*y % size] for y in range(size)]
    width, power, factor = size, 1, 1
    low = weights
    while width != 3:
        if width % 3:
            raise ValueError('modulus must be a power of three')
        width //= 3
        power *= 3
        factor *= 2
        multiplier = next(multipliers, 1)
        low = [min(low[i], low[i+width], low[i+2*width]) for i in range(width)]
        for y in range((power-1)//2, size, power):
            residue = (factor*((2*y+1)//power)-1) % width
            result[y] += multiplier*low[residue]
    return result


def units(digits: int) -> list[int]:
    if digits < 1:
        raise ValueError('positive precision required')
    return [int(y % 3 != 0) for y in range(3**digits)]


def certify() -> tuple[int, int, int]:
    """返回单位类的最小权、最大权和逐类增长不等式的最小整数余量。"""
    odd = transfer(units(4), odd_only=True)
    for _ in range(8):
        odd = transfer(odd)
    if any(v < 1 for i, v in enumerate(odd) if i % 3):
        raise ArithmeticError('missing odd ancestor')
    w = units(11)
    for _ in range(64):
        w = transfer(w)
    image = transfer(w)
    lower = min(v for i, v in enumerate(w) if i % 3)
    upper = max(w)
    margin = min(10000*image[i]-14903*v for i, v in enumerate(w) if i % 3)
    if 11*lower < upper or lower <= 0 or margin <= 0 or any(w[::3]):
        raise ArithmeticError('insufficient expansion')
    return lower, upper, margin


HEIGHT_FACTORS = (561231, 786836, 1103131, 1546570, 2168265, 3039871,
                  4261848, 5975038, 8376901, 11744272, 16465268)


def height_weights() -> list[int]:
    """Deterministic candidate only. Verification uses the last vector, not convergence."""
    w = units(11)
    for _ in range(64):
        image = transfer(w, factors=HEIGHT_FACTORS)
        scale = max(image)
        w = [10**10*v//scale for v in image]
    return w


def check_height_weights(w: list[int]) -> tuple[int, int, int]:
    """Verify the 5/6 first-crossing certificate using integer arithmetic."""
    if len(w) != 3**11 or any(type(v) is not int or v < 0 for v in w) or any(w[::3]):
        raise ValueError('nonnegative integer weights modulo 3^11, zero on multiples of 3')
    for a, c in enumerate(HEIGHT_FACTORS):
        numerator, denominator = 10**36*3**(5*a), 2**(5*(a+1))
        if not c**6*denominator <= numerator < (c+1)**6*denominator:
            raise ArithmeticError('incorrect rounded branch factor')
    low, high = min(v for i, v in enumerate(w) if i % 3), max(w)
    if low <= 0 or high > 114*low:
        raise ArithmeticError('height weight range')
    image = transfer(w, factors=HEIGHT_FACTORS)
    margin = min(image[i]-1000700*v for i, v in enumerate(w) if i % 3)
    if margin < 0:
        raise ArithmeticError('insufficient height expansion')
    return low, high, margin


def critical_density(digits: int) -> list[F]:
    """Exact relative density on Z/(3^digits); only for small levels.

    Sum the geometric tail on the doubling orbit, then solve backwards.
    The orbit has length 2*3^(digits-1); rational denominators grow fast.
    """
    if type(digits) is not int or digits < 0:
        raise ValueError('nonnegative integral precision required')
    values = [F(1)]
    for _ in range(digits):
        m = len(values)
        modulus = 3*m
        orbit, z = [], 1
        half = pow(2, -1, m)
        for _ in range(2*m):
            # Density at z equals half the one at 2*z plus this injection.
            add = F(3, 2)*values[((4*z-1)//3*half) % m] if z % 3 == 1 else F(0)
            orbit.append((z, add))
            z = 2*z % modulus
        first = F(0)
        for _, add in reversed(orbit):
            first = first/2+add
        current = first/(1-F(1, 2**len(orbit)))
        values = [F(0)]*modulus
        for z, add in reversed(orbit):
            current = current/2+add
            values[z] = current
    return values


def stopped_mass(peak: int, steps: int) -> tuple[F, F, F, F, F]:
    """Two-barrier check: upper probability; upper, lower and live mass; E[min(tau,n)].

    State (time, total odd count) suffices. Sum the unbounded final jump
    exactly by geometric series. This computes no Collatz orbit probabilities.
    """
    if type(peak) is not int or type(steps) is not int or peak < 1 or steps < 0:
        raise ValueError('positive integral peak and nonnegative steps required')
    live = {0: F(1)}
    hit = high = low = duration = F(0)
    for n in range(steps):
        nxt = {}
        for j, probability in live.items():
            duration += probability
            a, prob = j, probability/2
            product = F(3**a, 2**(n+1+a))
            while product < 2*peak:
                if product <= F(1, 2):
                    low += prob*product
                else:
                    nxt[a] = nxt.get(a, F(0))+prob
                a += 1
                prob /= 2
                product *= F(3, 2)
            hit += 2*prob
            high += 4*prob*product
        live = nxt
    remaining = sum((p*F(3**j, 2**(j+steps)) for j, p in live.items()), F(0))
    return hit, high, low, remaining, duration


def suffix_gap(x: int, n: int) -> tuple[F, F]:
    """用初始相位核验固定后缀长度 n，不需要实际走 n 次取样。"""
    if x < 1 or not x % 2 or n < 1:
        raise ValueError('odd positive root and positive length required')
    ratio = F(3*x, thresholds(x)[-1])
    lo, hi = log_bounds(ratio, 64) if ratio > 1 else (F(0), F(0))
    # L(θ+nρ)=ln(ratio)+2nL−n ln 2；向外舍入。
    left = (lo+2*n*LOGB[0]-n*LOG2[1])/LOGB[1]
    right = (hi+2*n*LOGB[1]-n*LOG2[0])/LOGB[0]
    a = left//1+1
    if not 0 < a-right <= a-left < 1/((3*x+1)*LOGB[1]):
        raise ArithmeticError('suffix not certified')
    return a-right, a-left


def bridge_odd(y: int, steps: int, digits: int, residue: int) -> int:
    """逆走两次 Syracuse，固定总加速轮数和起点模 3^digits 的余类。"""
    if y < 1 or not y % 2 or y % 3 == 0 or digits < 0:
        raise ValueError('expected a positive odd unit and nonnegative digits')
    period = 2 * 3**(digits+1)
    if steps <= period:
        raise ValueError('need room for both odd predecessors')
    modulus = 3**(digits+2)
    target = (pow(2, steps, modulus)*y-3-9*residue) % modulus
    # 最后一段长度 b 落在 1..period，前一段长 steps-b。
    power = 1
    for b in range(1, period+1):
        power = (power*2) % modulus
        if power == target:
            return ((y << steps)-(1 << b)-3)//9
    raise ArithmeticError('missing unit class')


def prescribe_prefix(y: int, steps: int, word: str, digits: int, residue: int) -> int:
    """先指定加速奇偶词及三进制余类，词末再用两次 Syracuse 接回 y。"""
    if digits < 0 or any(c not in '01' for c in word):
        raise ValueError('invalid residue precision or parity word')
    scale, offset = 1, 0
    for k, bit in enumerate(word):
        if bit == '1':
            scale *= 3
            offset = 3*offset+(1 << k)
    modulus = scale*3**digits
    target = ((scale*residue+offset)*pow(2, -len(word), modulus)) % modulus
    middle = bridge_odd(y, steps, digits+word.count('1'), target)
    return ((middle << len(word))-offset)//scale


def unresolved_triples(k: int, horizon: int) -> int:
    """统计中路尚未与任一外路相遇的 n；允许两条路使用不同轮数。"""
    if k < 0 or horizon < 0:
        raise ValueError('negative layer or horizon')

    def trace(x: int) -> set[int]:
        seen = set()
        for _ in range(horizon+1):
            if x in seen:
                break
            seen.add(x)
            x = (3*x+1)//2 if x % 2 else x//2
        return seen

    count = 0
    left = trace(2 << k)
    for n in range(1 << k, 2 << k):
        middle = trace(2*n+1)
        right = trace(2*n+2)
        if left.isdisjoint(middle) and right.isdisjoint(middle):
            count += 1
        left = right
    return count


def pooled_triples(k: int, horizon: int) -> int:
    """汇总整层轨迹的相等关系，再数未被迫同色的中路。"""
    if k < 0 or horizon < 0:
        raise ValueError('negative layer or horizon')
    start = 2 << k
    parent: dict[int, int] = {}

    def root(x: int) -> int:
        while x in parent:
            y = parent[x]
            parent[x] = parent.get(y, y)
            x = parent[x]
        return x

    # 已展开过的尾段只在本次需要走得更远时才续算。
    depth: dict[int, int] = {}
    for x in range(start, 2*start+1):
        for remaining in range(horizon, 0, -1):
            if depth.get(x, 0) >= remaining:
                break
            depth[x] = remaining
            y = (3*x+1)//2 if x % 2 else x//2
            a, b = root(x), root(y)
            if a != b:
                parent[a] = b
            x = y
    return sum(root(x) not in (root(x-1), root(x+1))
               for x in range(start+1, 2*start, 2))


def peak_pairs(limit: int, *, audit: int | None = None) -> tuple[int, dict[int, int]]:
    """计首通高度不超过 limit、到 audit 仍未接到 1 的异标对，按首通高度拆分。"""
    if audit is None:
        audit = limit
    if audit < limit:
        raise ValueError('audit ceiling below observation ceiling')
    if limit < 1:
        raise ValueError('positive ceiling required')
    parent = list(range(audit+1))
    counts = [[0, 0] for _ in parent]
    charges: dict[int, int] = {}
    ds = thresholds(limit)
    idx = 0

    def root(x: int) -> int:
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for n in range(1, audit+1):
        # 奇数且 3 整除：加入时没有任何旧邻点。
        if n <= limit and n % 6 == 3:
            while ds[idx] <= 2*n:
                idx += 1
            counts[n][int(3*(3*n-ds[idx]) < n)] = 1
        if n % 2 == 0:
            parent[n] = root(n//2)
        if n % 3 == 2:
            a, b = root(n), root((2*n-1)//3)
            if a == b:
                continue
            p, q = counts[a]
            r, s = counts[b]
            if n <= limit and p*s+q*r:
                charges[n] = p*s+q*r
            parent[b] = a
            counts[a] = [p+r, q+s]
    main = root(1)
    live = {n: value for n, value in charges.items() if root(n) != main}
    return sum(live.values()), live


def peak_profile(limit: int, *, audit: int | None = None) -> tuple[int, int, int, int]:
    """依次返回限高检验的 P、J、K 与 H；不重走已经合并的路径。"""
    total, live = peak_pairs(limit, audit=audit)
    recent = {h: q for h, q in live.items() if 2*h > limit}
    sparse = sorted((q for h, q in recent.items() if h % 72 == 68), reverse=True)
    width = sum(q >= i for i, q in enumerate(sparse, 1))
    return total, sum(recent.values()), sum(sparse), width


def band_words(length: int, width: int) -> int:
    """在唯一的最低倍率处分割，统计最大倍率不超过最低倍率 width 倍的词。"""
    if length < 0 or width < 1:
        raise ValueError('invalid band')

    def sides(reverse: bool) -> list[int]:
        totals = [1]
        row = {1: 1}
        for step in range(1, length+1):
            denom = 1 << step
            nxt: dict[int, int] = {}
            for power, count in row.items():
                for x in (power, 3*power):
                    lo, hi = (x, denom) if reverse else (denom, x)
                    if lo <= hi <= width*lo:
                        nxt[x] = nxt.get(x, 0) + count
            row = nxt
            totals.append(sum(row.values()))
        return totals

    return sum(a*b for a, b in zip(sides(True), reversed(sides(False))))


def inverse_ceiling(length: int, digits: int, *, even: int = 2, odd: int = 3) -> int:
    """F 逆词按偶前驱乘 even、奇前驱乘 odd，求模三幂逐支上界。"""
    if length < 0 or digits < 1 or min(even, odd) < 1:
        raise ValueError('invalid depth, precision or branch weight')
    size = 3**digits
    step = size//3
    weights = [int(i % 3 != 0) for i in range(size)]
    for _ in range(length):
        upper = [max(weights[j::step]) for j in range(step)]
        weights = [even*weights[2*i % size] +
                   (odd*upper[((2*i-1)//3) % step] if i % 3 == 2 else 0)
                   for i in range(size)]
    return max(weights)


def high_returns(cut: int) -> dict[int, int]:
    """压掉 (cut, 3*cut]：只返回从低处出发又首次回到低处的跨带边。"""
    if cut < 1:
        raise ValueError('positive cut required')
    returns: dict[int, int] = {}
    for start in range((2*cut+2)//3, cut+1):
        if start % 2 == 0:
            continue
        x = (3*start+1)//2
        # 入口的 2*x 可能是未访问的高前驱；它自身没有别的低入口。
        while cut < x <= 3*cut:
            x = (3*x+1)//2 if x % 2 else x//2
        if x <= cut:
            returns[start] = x
    return returns


def low_windows(target: int, depth: int, ratio: int = 1) -> set[int]:
    """实际最低点的候选集；也覆盖下探不超过 ratio 倍的起点。只枚举窗口，非真实到达集。"""
    if min(target, ratio) < 1 or depth < 0:
        raise ValueError('invalid window')
    values = set(range(1, 2*depth*ratio+2))
    for steps in range(depth+1):
        numerator = target << steps
        power = 1
        for _ in range(steps+1):
            end = numerator//power
            # ceil(numerator/power) - steps*ratio；不把左端再向下取整。
            start = (numerator+power-1)//power - steps*ratio
            values.update(range(max(1, start), end+1))
            power *= 3
    return values


def exit_census(cut: int, depth: int) -> dict[int, tuple[int, int, int]]:
    """每个旧出口对应 (返回后到达的旧终点、短路奇单位数、长路奇单位数)。

    只列出直接接入别处的来源。非循环分量用出口标识，圈用圈上最小值标识。
    深度只数到出口，不包括越界的那一步。计入后来会到 1 的来源。
    """
    if depth < 0:
        raise ValueError('negative depth')
    edges = high_returns(cut)
    sink = [0]*(cut+1)
    dist = [0]*(cut+1)
    for start in range(1, cut+1):
        if sink[start]:
            continue
        path: dict[int, int] = {}
        x = start
        while x <= cut and not sink[x] and x not in path:
            path[x] = len(path)
            x = (3*x+1)//2 if x % 2 else x//2
        if x > cut:
            label, steps = next(reversed(path)), -1
        elif sink[x]:
            label, steps = sink[x], dist[x]
        else:
            # 有圈的分量不会有出口，距离不会进入下方统计。
            label = min(y for y, i in path.items() if i >= path[x])
            steps = -1
        for y in reversed(path):
            steps += 1
            sink[y], dist[y] = label, steps
    counts = {x: [0, 0] for x, y in edges.items() if sink[y] != x}
    for x in range(1, cut+1, 2):
        if x % 3 and sink[x] in counts:
            counts[sink[x]][int(dist[x] > depth)] += 1
    return {x: (sink[edges[x]], near, far) for x, (near, far) in counts.items()}


def _components(cut: int):
    """Partition G(cut) once. Return a frozen snapshot plus its mutable union-find."""
    from collections import Counter

    if cut < 1:
        raise ValueError('positive height required')
    parent = list(range(cut+1))

    def root(x: int) -> int:
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x in range(1, cut+1):
        y = (3*x+1)//2 if x % 2 else x//2
        if y <= cut:
            parent[root(x)] = root(y)
    old = [root(x) for x in range(cut+1)]
    sizes = Counter(old[x] for x in range(1, cut+1, 2) if x % 3)
    return old, sizes, parent, root


def peak_loss(n: int) -> F:
    """E[(1 - 1/Q_n)_+] for a uniform shortcut word. Integer common denominator."""
    if n < 1:
        raise ValueError('positive length required')
    two = 1 << n
    power, scale, multiplicity, total = 3**n, 1, 1, 0
    for j in range(n, -1, -1):
        if power <= two:
            break
        total += multiplicity*(power-two)*scale
        multiplicity = multiplicity*j//(n-j+1)
        power //= 3
        scale *= 3
    return F(total, 6**n)


def peak_capacity(depth: int = 1024) -> tuple[F, F]:
    """Certified interval for the reciprocal peak constant, not for basin density."""
    if depth < 1:
        raise ValueError('positive truncation required')
    partial = sum((peak_loss(n)/n for n in range(1, depth+1)), F(0))
    tail = F(97, 100)**(depth+1)*100/(3*(depth+1))
    # exp(-x) lies between consecutive Taylor polynomials. Use only a
    # rational upper bound for x in the lower polynomial, by monotonicity.
    def polynomial(x: F, degree: int) -> F:
        value = F(1)
        for j in range(degree, 0, -1):
            value = 1-x*value/j
        return value
    return max(F(0), polynomial(partial+tail, 15)), min(F(1), polynomial(partial, 16))


def main_counts(cut: int) -> tuple[int, int, int]:
    """Vertices, odd units and even report-three roots in the component of 1."""
    from scripts.rounding_chains import root_band
    labels, sizes, _, _ = _components(cut)
    main = labels[1]
    return labels.count(main), sizes[main], sum(labels[x] == main for x in root_band(cut))


def peak_crossing(depth: int) -> tuple[F, F]:
    """Probability and reciprocal-multiplier mass of first crossing 8 by depth."""
    if depth < 0:
        raise ValueError('negative depth')
    live = [1]
    weighted = F(0)
    first, power = 2, 9  # least j with 3**j > 8*2**n at n=0
    for n in range(1, depth+1):
        if power < 8 << n:
            first += 1
            power *= 3
        live = [1]+[a+b for a, b in zip(live, live[1:])]+[live[-1]]
        if len(live) > first:
            weighted += F(live.pop(), power)
    return 1-F(sum(live), 1 << depth), weighted


def band_capacity(depth: int = 1024) -> tuple[F, F]:
    """Reciprocal-peak constant conditioned on the high even root band."""
    lo, hi = peak_capacity(depth)
    p, d = peak_crossing(depth)
    tail = 100*F(97, 100)**(depth+1)/3
    lower = F(4, 3)*(lo*(F(4, 3)-2*(d+tail/8))-(1-p)/4)
    upper = F(4, 3)*(hi*(F(4, 3)-2*d)-(1-p-tail)/4)
    return max(F(0), lower), min(F(1), upper)


def early_interval(cut: int, depth: int) -> tuple[int, int]:
    """Count interval for starts not exiting by depth, without walking the graph."""
    from scripts.survival_profile import counts
    from math import ceil, floor
    if cut < 1 or depth < 0:
        raise ValueError('positive cut and nonnegative depth required')
    records = sum(counts(depth)[1][1:])
    means = [F(1)]
    weights = [1-peak_loss(j) for j in range(1, depth+1)]
    for i in range(1, depth+1):
        means.append(sum((weights[j]*means[i-1-j] for j in range(i)), F(0))/i)
    shift = F(3, 2)**depth-1
    return (max(0, ceil(floor(cut-shift)*means[-1]-records)),
            min(cut, floor(cut*means[-1]+records)))


def late_transfer(y: int, cut: int) -> int:
    """Send a low unit (even allowed) to a high root which visits it."""
    from scripts.rounding_chains import lift_root
    if y <= 0 or y % 3 == 0 or 24*y > cut:
        raise ValueError('expected 0 < y <= cut/24, coprime to 3')
    e = next(i for i in range(1, 5) if (y << i) % 9 in (4, 7))
    return lift_root(((y << e)-1)//3, cut)


def transfer_exceptions(cut: int, steps: int) -> int:
    """Upper bound for targets after steps that cannot use late_transfer."""
    from math import comb
    if cut < 1 or steps < 0:
        raise ValueError('positive cut and nonnegative steps required')
    modulus = 1 << steps
    bad = sum(comb(steps, j) for j in range(steps+1)
              if 24*((cut*3**j)+3**steps-modulus) > cut*modulus)
    blocks, rest = divmod(cut, modulus)
    return min(cut, blocks*bad + min(rest, bad) + cut//(3*modulus))


def survivor_components(cut: int, depth: int) -> dict[int, tuple[int, int]]:
    """Minimum vertex -> (all survivors, high-root survivors); omit empty cells."""
    from scripts.rounding_chains import root_band
    if cut < 2 or depth < 0:
        raise ValueError('cut >= 2 and nonnegative depth required')
    labels, _, _, _ = _components(cut)
    band = root_band(cut)
    minima: dict[int, int] = {}
    cells: dict[int, tuple[int, int]] = {}
    for x in range(1, cut+1):
        label = minima.setdefault(labels[x], x)
        y = x
        for _ in range(depth):
            y = (3*y+1)//2 if y % 2 else y//2
            if y > cut:
                break
        else:
            total, roots = cells.get(label, (0, 0))
            cells[label] = (total+1, roots+int(x in band))
    return cells


def late_counts(cut: int, depth: int) -> tuple[int, int]:
    """Non-main starts surviving depth rounds: all and high roots (same clock)."""
    cells = survivor_components(cut, depth)
    cells.pop(1)
    return sum(a for a, _ in cells.values()), sum(b for _, b in cells.values())


def component_law(cut: int, depth: int) -> tuple[F, F, F, F]:
    """Total variation, then independent pair coincidences (all/all, all/root, root/root)."""
    cells = survivor_components(cut, depth)
    n = sum(a for a, _ in cells.values())
    m = sum(b for _, b in cells.values())
    if not m:
        raise ValueError('no surviving root')
    tv = sum(abs(a*m-b*n) for a, b in cells.values())
    aa = sum(a*a for a, _ in cells.values())
    ar = sum(a*b for a, b in cells.values())
    rr = sum(b*b for _, b in cells.values())
    return F(tv, 2*n*m), F(aa, n*n), F(ar, n*m), F(rr, m*m)


def outside_profile(cut: int) -> tuple[int, int, int]:
    """Largest and total odd-unit counts outside 1, then least outside vertex.

    Zero denotes an empty complement. Only F edges with both ends <= cut count.
    """
    labels, sizes, _, _ = _components(cut)
    main = labels[1]
    sizes.pop(main, None)
    least = next((x for x in range(2, cut+1) if labels[x] != main), 0)
    return max(sizes.values(), default=0), sum(sizes.values()), least


def merger_profile(cut: int, minimum: int = 0) -> tuple[int, int, int, int]:
    """旧分量数、合并后仍含旧点的分量数、返回边数、未接到 1 的最大直接入度。"""
    from collections import Counter

    if minimum < 0:
        raise ValueError('negative source size')
    edges = high_returns(cut)
    old, sizes, parent, root = _components(cut)
    # 先冻结旧标签，再合并；每个旧分量至多贡献一条出边。
    incoming: Counter[int] = Counter()
    for x, y in edges.items():
        if old[x] != old[y] and sizes[old[x]] >= minimum:
            incoming[old[y]] += 1
        parent[root(x)] = root(y)
    largest = max((q for v, q in incoming.items() if root(v) != root(1)), default=0)
    classes = set(old[1:])
    return len(classes), len({root(v) for v in classes}), len(edges), largest


def return_density(depth: int) -> tuple[F, F]:
    """高带首次返回密度的有理区间；误差只来自截尾。"""
    if depth < 0:
        raise ValueError('negative depth')
    total = F(0)
    power = 1
    for r in range(1, depth+1):
        # 第 r 个高点在 (1,2]，与初始 x/n 的范围 (2/3,1] 相交。
        while power <= 2**r:
            power *= 3
        lo = max(F(2, 3), F(2**r, power))
        hi = min(F(1), F(2**(r+1), power))
        total += (hi-lo) / 2**(r+1)
    return total, total + F(1, 6*2**depth)


def delayed_root(cut: int) -> tuple[int, int, int, int]:
    """返回 (奇单位起点, 首段奇轮数, 首段顶点, 随后两次 Syracuse 的总轮数)。"""
    if cut < 1:
        raise ValueError('positive cut required')
    steps = (18*cut).bit_length()
    run, q = 0, 1
    while 108*q <= steps:
        run += 1
        q *= 3
    if run < 6:
        raise ValueError('need at least six forced odd steps')
    delta = 1 if run % 2 else 2
    target = ((delta*q-1)*pow(2, -1, 3*q)) % (3*q)
    v = bridge_odd(1, steps, run+1, target)
    x = ((2*v+1)//q << run)-1
    return x, run, 2*v, steps


def donor_root(seed: int, steps: int, run: int) -> tuple[int, int, int]:
    """构造一个旧出口 x，F²(x)=4u；x 后接 seed，前接 run 个奇轮。"""
    if run < 1:
        raise ValueError('positive run required')
    # 选 x+1 使第 run 个奇前驱也不被 3 整除。
    residue = 3**run * (2 if run % 2 == 0 else 1) - 1
    modulus = 3**(run+2)
    target = (3*residue+1)*pow(16, -1, modulus) % modulus
    u = bridge_odd(seed, steps, run+2, target)
    x = (16*u-1)//3
    start = (2**run * (x+1))//3**run-1
    return start, x, u


if __name__ == '__main__':
    print('最小权、最大权、最小余量：', certify())
    for root, length in [(7, 2), (55, 2), (23, 30)]:
        left, right = suffix_gap(root, length)
        print(root, length, '缺口（百万分之一）：', left*10**6//1, right*10**6//1+1)
