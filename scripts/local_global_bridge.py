"""相连首降对：局部奇偶词、压缩计数和报三重置。推导见 docs/PairedAtlas.md。"""
from dataclasses import dataclass
from collections.abc import Iterable


def target(n: int) -> tuple[int, int, int]:
    """返回目标奇轮数、总轮数、q 的模数。"""
    if n < 1:
        raise ValueError('N must be positive')
    s = n + 4
    h = (3**s).bit_length()
    return s, h, 1 << (h - 4)


def count_classes(n: int) -> int:
    """首个倍率下穿在目标时刻的类数，不把小初值修正默认为零。"""
    s, h, _ = target(n)
    # 固定前缀 111100；同一层只合并奇轮数相同的计数，不合并余类。
    live = {4: 1}
    power = 3**4
    minimum = 4
    for i in range(7, h):
        if power < 1 << i:
            power *= 3
            minimum += 1
        live = {j: live.get(j, 0) + live.get(j - 1, 0)
                for j in range(minimum, min(s, i - 2) + 1)}
    # 下穿只能发生在偶轮。
    return live.get(s, 0)


def terras_bound(s: int) -> int:
    """首个倍率下穿时有至多 s 个奇轮，若仍未下降，起点的上界。"""
    if s < 0:
        raise ValueError('negative odd count')
    bound = 0
    power = 3
    for j in range(1, s + 1):
        gap = (1 << power.bit_length()) - power
        bound = max(bound, j * (power // 3) // gap)
        power *= 3
    return bound


def offset_envelopes(s: int, *, paired: bool = False) -> Iterable[tuple[int, int, int]]:
    """逐层产生 (3^j, 最小加法项, 最大加法项)，paired 从 j=4 开始。"""
    if s < 0:
        raise ValueError('negative odd count')
    power, least, greatest = 1, 0, 0
    for k in range(s):
        first = k + 2 if paired and k >= 4 else k
        last = k if paired and k < 4 else power.bit_length()-1
        least = 3*least + (1 << first)
        greatest = 3*greatest + (1 << last)
        power *= 3
        if not paired or k >= 3:
            yield power, least, greatest


def sharp_bound(s: int, *, paired: bool = False) -> int:
    """首次倍率下穿的最大加法项所给上界；paired 固定前六轮为 111100。"""
    bound = 0
    for power, _, offset in offset_envelopes(s, paired=paired):
        gap = (1 << power.bit_length()) - power
        bound = max(bound, offset//gap)
    return bound


def check_terras(s: int, *, sharp: bool = False) -> tuple[int, int]:
    """查完整个例外区间。若有起点到轮数上限仍未下穿，也拒绝出证。"""
    bound = sharp_bound(s) if sharp else terras_bound(s)
    limit = (3**s).bit_length()
    longest = 0
    for x in range(2, bound + 1):
        value, power = x, 1
        for i in range(1, limit + 1):
            if value % 2:
                power *= 3
                value = 3*value + 1
            value //= 2
            if power < 1 << i:
                if value >= x:
                    raise ArithmeticError((x, i, value))
                longest = max(longest, i)
                break
        else:
            raise ArithmeticError(('unresolved', x, limit))
    return bound, longest


def correction_bound(n: int) -> int:
    """实际首降对与倍率预测若不一致，则 q 不超过此界。"""
    s, _, _ = target(n)
    return (sharp_bound(s, paired=True) + 1) // 16


@dataclass(frozen=True)
class Chart:
    """q = residue + modulus*t 上当前值为 slope*t + base。"""
    residue: int
    modulus: int
    slope: int
    base: int
    odds: int

    def child(self, digit: int) -> 'Chart':
        if digit not in (0, 1):
            raise ValueError('expected a binary digit')
        base = self.base + digit*self.slope
        odd = base % 2
        return Chart(self.residue + digit*self.modulus, self.modulus*2,
                     self.slope * (3 if odd else 1),
                     (3*base + 1)//2 if odd else base//2, self.odds + odd)


def endpoint_charts(n: int) -> list[Chart]:
    """显式展开倍率类，适合小 N；只计数请用 count_classes。"""
    s, h, _ = target(n)
    live = [Chart(1, 4, 81, 20, 4)]  # (81q-1)/4, q=1+4t
    for i in range(7, h + 1):
        following = []
        for chart in live:
            for digit in (0, 1):
                child = chart.child(digit)
                # 剩下的最后一轮必须是偶轮。
                if not child.odds <= s <= child.odds + max(0, h-i-1):
                    continue
                if (child.slope < 1 << i) == (i == h):
                    following.append(child)
        live = following
    return live


def residues(n: int) -> set[int]:
    return {chart.residue for chart in endpoint_charts(n)}


def glue(modulus: int, domain: set[int], patches: Iterable[dict[int, bool]]) -> dict[int, bool]:
    """有限余类域上粘合判定表。拒绝缺口、域外点和交叠冲突。"""
    if modulus < 1 or any(not 0 <= q < modulus for q in domain):
        raise ValueError('invalid domain')
    result: dict[int, bool] = {}
    for patch in patches:
        for q, label in patch.items():
            if q not in domain or type(label) is not bool:
                raise ValueError('invalid entry')
            if q in result and result[q] != label:
                raise ValueError(f'conflict at {q}')
            result[q] = label
    if result.keys() != domain:
        raise ValueError('incomplete cover')
    return result


def predecessor(x: int, depth: int) -> int | None:
    """倒退 depth 步的唯一正前驱；不存在时返回 None。"""
    if x < 1 or depth < 0:
        raise ValueError('invalid endpoint or depth')
    for _ in range(depth):
        if x % 3 == 1:
            return None
        x = 2*x//3
    return x


def has_history(x: int, depth: int) -> bool:
    return predecessor(x, depth) is not None


def endpoint_hits(n: int, limit: int) -> list[tuple[int, int]]:
    """返回 D_0…D_limit 命中倍率类奇终点 (>1) 的 (下标, q)。"""
    if limit < 0:
        raise ValueError('negative search limit')
    s, _, period = target(n)
    charts = endpoint_charts(n)
    hits = []
    d = 1
    # D_s 之前的项不满足反查深度，必须单列。
    for i in range(min(s, limit+1)):
        if d > 1 and d % 2:
            for chart in charts:
                t, rem = divmod(d-chart.base, chart.slope)
                if not rem and t >= 0:
                    hits.append((i, chart.residue + period*t))
        d = (3*d+1)//2
    by_root: dict[int, list[tuple[int, Chart]]] = {}
    for chart in charts:
        a = predecessor(chart.base, s)
        if a is not None:
            by_root.setdefault(a % (1 << s), []).append((a, chart))
    if not by_root:
        return hits
    d = 1
    mask = (1 << s) - 1
    for i in range(limit-s+1):
        for a, chart in by_root.get(d & mask, []):
            t = (d-a) >> s
            if t >= 0 and (chart.base+t) % 2 and chart.base+chart.slope*t > 1:
                hits.append((i+s, chart.residue + period*t))
        d = (3*d+1)//2
    return hits


def resets(limit: int, classes: set[int], modulus: int) -> list[tuple[int, int]]:
    """在 D_0..D_limit 中筛出指定 q 类的 (下标, q)，不截断大整数。"""
    if limit < 0 or modulus < 1 or any(not 0 <= r < modulus for r in classes):
        raise ValueError('invalid search interval or classes')
    d = 1
    hits = []
    for i in range(limit + 1):
        q, rem = divmod(d + 1, 16)
        if not rem and q % modulus in classes:
            hits.append((i, q))
        d = (3*d + 1)//2
    return hits


if __name__ == '__main__':
    print('Terras (bound, longest):', check_terras(1004))
    print('Sharp (bound, longest):', check_terras(1004, sharp=True))
    print('Sharp s=2000 (bound, longest):', check_terras(2000, sharp=True))
    print('Endpoint hits (index, q mod 524288):',
          [(i, q % 524288) for i, q in endpoint_hits(10, 62653)])
    for n in (1, 2, 3, 4, 8, 20, 100, 1000):
        s, h, period = target(n)
        print(f'N={n} pair=({s+h},8) P={period} count={count_classes(n)} '
              f'q_bound={correction_bound(n)}')
    print('D hits (index, q mod 65536):',
          [(i, q % 65536) for i, q in resets(4171, residues(8), 65536)])
