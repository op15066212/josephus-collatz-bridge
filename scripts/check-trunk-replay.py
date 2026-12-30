"""Cross-check the Lean template inputs by running concrete Collatz walks.

The concrete walks do not use affine replay. A finite test does not
attempt to settle any of the still-uncovered residue classes.
"""

from pathlib import Path
import re


def step(n: int) -> int:
    return 3 * n + 1 if n % 2 else n // 2


def walk(n: int, bits: str) -> int:
    for bit in bits:
        assert n % 2 == int(bit), (n, bits)
        n = step(n)
    return n


def concrete_predecessor(n: int, bits: str) -> int:
    for bit in reversed(bits):
        if bit == "1":
            assert n % 6 == 4
            n = (n - 1) // 3
        else:
            n *= 2
    return n


def old_residual(n: int) -> bool:
    return (
        (n % 12 == 7 or n % 36 == 23)
        and n % 16 != 3
        and n % 108 not in (67, 103)
        and n % 64 not in (43, 15)
        and n % 32 != 23
    )


def main() -> None:
    source = Path(__file__).resolve().parents[1] / "JosephusTrunkReplay.lean"
    table = source.read_text(encoding="utf-8").split("def templates :", 1)[1]
    table = table.split("private def proposesPredecessor", 1)[0]
    rows = re.findall(r'⟨(\d+),word "([01]+)",(?:word "([01]+)"|\[\])⟩', table)
    templates = {int(base): (left, right) for base, left, right in rows}
    assert len(rows) == len(templates) == 12

    old = screened = walks = 0
    for r in range(6912):
        if not old_residual(r):
            continue
        old += 1
        if r % 256 not in templates:
            continue
        screened += 1
        left, right = templates[r % 256]
        assert len(left) != len(right)
        for q in (0, 1, 7):
            x = 6912 * q + r
            common = walk(x, left)
            w = concrete_predecessor(common, right)
            assert 0 < w < x and w % 2 and w % 3 and x % 3
            assert walk(w, right) == common
            walks += 1

    assert (old, screened, old - screened, walks) == (320, 120, 200, 360)
    assert old_residual(7) and old_residual(1735)
    assert 7 % 1728 == 1735 % 1728 and 1735 % 256 not in templates
    assert walk(7, templates[7][0]) == 5
    fail = 1735
    for _ in range(11):
        fail = step(fail)
    assert fail == 6592 and fail > 1735
    print(f"{screened} screened classes, {walks} concrete checks, {old-screened} residual classes")

    previous = removed = checks = 0
    for r in range(62208):
        if not old_residual(r) or r % 256 in templates:
            continue
        previous += 1
        if r % 162 != 91:
            continue
        removed += r % 486 in (91, 253)
        for q in (0, 1, 7):
            x = r + 62208 * q
            m = (x - 91) // 162
            w = 128 * m + 71
            y = w
            for _ in range(10):
                y = step(y)
            assert 0 < w < x and w % 2 and y == x
            assert (w % 3 != 0) == (x % 486 in (91, 253))
            checks += 1
    assert (previous, removed, previous - removed) == (1800, 40, 1760)
    print(f"{removed} new classes, {checks} triadic walks including rejected sources")

    families = ((1139, 799), (2597, 1823), (1333, 935),
                (4249, 2983), (1891, 1327), (3349, 2351))

    def was_pending(x: int) -> bool:
        return bool(old_residual(x) and x % 256 not in templates and x % 486 not in (91, 253))

    period = 559872
    before = sum(was_pending(x) for x in range(period))
    counts = []
    for x0, w0 in families:
        checked = 0
        for i in range(128):
            if not was_pending(x0 + 4374 * i):
                continue
            for m in (i, i + 128, i + 7 * 128):
                x, w = 4374 * m + x0, 3072 * m + w0
                assert 0 < w < x and w % 2 and w % 3
                y = w
                for _ in range(15):
                    y = step(y)
                assert y == x
            checked += 1
        counts.append(checked)
    assert (before, counts, before - sum(counts)) == (15840, [20] * 6, 15720)
    for w, x in ((2847, 4055), (1959, 2791), (303, 433)):
        # These use the same words but the source label was pruned.
        assert 0 < w < x and w % 3 == 0
        y = w
        for _ in range(15):
            y = step(y)
        assert y == x
    print("120 six-odd classes, 360 concrete checks and 3 pruned-source contrasts")


if __name__ == "__main__":
    main()
