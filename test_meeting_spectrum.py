"""相遇时钟与首达奇轮纪录：两种独立的有限反查。"""
import unittest
from collections import Counter

from scripts.meeting_cost import roots
from scripts.meeting_minima import minima


def inverse_layers(limit: int) -> list[dict[int, int]]:
    """第 k 层记录正奇数 v 在 k 次 Syracuse 后到 1 的轮数，允许绕圈。

    只保留能在某个 k≤limit 打平或胜过 2k 的路径。
    """
    if limit < 0:
        raise ValueError('层数非负')
    layers = [{1: 0}]
    for k in range(1, limit + 1):
        layer: dict[int, int] = {}
        # 还要补 l-k 个奇输入，至少花 l-k 轮；n+(l-k)≤2l 要求 n≤limit+k。
        for y, n in layers[-1].items():
            if y % 3 == 0:
                continue
            for b in range(1 if y % 3 == 2 else 2, limit + k - n + 1, 2):
                v = ((y << b) - 1) // 3
                layer[v] = n + b
        layers.append(layer)
    return layers


class SpectrumTests(unittest.TestCase):
    def test_syracuse_layers(self) -> None:
        with self.assertRaises(ValueError):
            inverse_layers(-1)
        layers = inverse_layers(24)
        h = [min(layer.values()) for layer in layers]
        self.assertEqual(h[:22], list(range(0, 43, 2)))
        self.assertEqual(h[22:], [43, 44, 45])
        self.assertEqual(layers[18][159], 36)
        self.assertEqual(layers[17][239], 35)  # 不是该层的最优后缀
        previous = None
        for k in range(2, 25):
            e = k - 1
            seeds = {v for v, n in layers[k].items() if n == h[k]}
            rounds, steps = minima(e, 1)
            for choices in (rounds, steps):
                self.assertEqual({r.seed for r in choices}, seeds)
                self.assertEqual({r.length for r in choices}, {h[k]})
            t, u = rounds[0].rounds, steps[0].steps(e)
            if previous is not None:
                dt, du = t - previous[0], u - previous[1]
                self.assertIn((h[k] - h[k-1], dt, du), {(1, 0, 0), (2, 2, 3), (2, 3, 5)})
            previous = t, u
            if e >= 20:
                self.assertEqual((t, u), (61, 100))
            if k >= 22:
                self.assertEqual(seeds, {251} if k == 22 else {167} if k == 23 else {111})
        self.assertEqual(minima(20, 2)[0][0].rounds, 57)

    def test_root_losses(self) -> None:
        # 从负数 -1 第一次回程逆推，按重数比较正向末路径证书。
        layer = [(-2, 1)]
        paths = checked = longest = 0
        best = (0, 0, 0, 0, 0, 0)
        for j in range(1, 41):
            self.assertEqual(Counter(a + 3**d for a, d in layer), Counter(roots(j)))
            following = []
            for z, d in layer:
                paths += 1
                if j < 40:
                    following.append((2*z, d+1))
                    if z % 3 == 2:
                        following.append(((2*z-1)//3, d))
                a = z + 3**d
                if a % 3 == 0:
                    continue
                checked += 1
                # 一次去掉全部 2 因子，独立于逐轮版。超过预算不可跳过。
                y, p, q = a, 0, 0
                while y > 1 and p < 600:
                    if y % 2:
                        y = 3*y + 1
                        q += 1
                    b = (y & -y).bit_length() - 1
                    y >>= b
                    p += b
                if y != 1 or p > 600:
                    self.fail((j, d, a, p, q))
                longest = max(longest, p)
                best = max(best, (p-q-d+1, j, d, a, p, q))
            layer = following
        self.assertEqual((paths, checked, longest), (230875, 153928, 593))
        self.assertEqual(best, (220, 37, 32, 1853019617136257, 593, 342))
        self.assertLess(3**376, 2**(220+376))
        self.assertGreater(3**377, 2**(220+377))
