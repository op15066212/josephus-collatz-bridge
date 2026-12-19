"""按相邻报三纪录核验条件谷数下界；不假设完整的考拉兹计算验证范围。"""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

from scripts.rotation_envelope import envelope
from scripts.valley_density import lower_ratio, penalized


def certify() -> list[tuple[F, int, int, int, int]]:
    base = run_path(str(Path(__file__).with_name('check-record-lattice.py')))
    records, floors = base['records'], base['floor']
    cap = envelope(31)*F(200002, 200001)**30
    k = 389
    drift = 1-F(k-1, 400004)
    results = []
    for height, density_fee, price in [(F(3, 2), 59, 23), (F(7, 4), 50, 50),
                                       (F(19, 10), 23, 23), (F(2), 23, 23)]:
        fee = F(price, 100)
        for u, s in zip(records, records[1:]):
            odd = 2*u-floors[u]-1
            top, bottom = 2**(u+odd), 3**odd
            mean = max(200001, height*u*s)*F(2*(top-bottom), u*(top+bottom))
            if mean >= cap:
                continue
            score, _ = penalized(k, fee)
            first = (k*drift*mean-score-fee)/((k-1)*fee)
            later = lower_ratio(k, F(density_fee, 100), height)
            results.append((height, u, s, int(u*first)+1, int(s*later)+1))
            break
        else:
            raise ArithmeticError('record range exhausted')
    return results


if __name__ == '__main__':
    for h, u, s, first, later in certify():
        print(f'H >= {h}, {u=}, {s=}, {first=}, {later=}, valleys >= {min(first, later)}')
