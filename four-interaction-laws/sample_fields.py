"""Sample two walks of changes of line, with no data files. Requires Python 3.10+ and NumPy.

Run: python sample_fields.py [--steps 40000000] [--seed-a 1] [--seed-b 2]
The origin is the actual return point. Its five neighbours have four marked
coordinates and its ten two-line positions have two. The coordinates are relative.
One stored step initializes each record. Counts use the subsequent steps, including
every complete first return. Blocks affect memory use and uncertainty estimates only.
"""

import argparse
from fractions import Fraction
from math import comb, sqrt

import numpy as np


D = 5
POINTS = [x for x in range(1 << D) if x.bit_count() % 2 == 0]
SHIFT = np.array([((1 << D) - 1) ^ (1 << j) for j in range(D)], dtype=np.int8)
TEN = np.array([x.bit_count() == 2 for x in range(1 << D)])


def edge_phases():
    """Exponent of i for left multiplication in the Hermitian, ordered word basis."""
    phase = np.zeros((D, 1 << D), dtype=np.int8)
    for x in POINTS:
        for j in range(D):
            odd = x ^ (1 << j)
            y = x ^ int(SHIFT[j])
            swaps = (x & ((1 << j) - 1)).bit_count()  # Sort the incoming letter.
            swaps += sum(k for k in range(D) if odd >> k & 1)  # Multiply by volume +1.
            phase[j, x] = (2 * swaps + int(TEN[x]) - int(TEN[y])) % 4
    return phase


class Walk:
    def __init__(self, seed):
        self.rng = np.random.default_rng(seed)
        self.line = int(self.rng.integers(D))
        self.point = POINTS[self.rng.integers(len(POINTS))]

    def advance(self, n):
        jumps = self.rng.integers(1, D, size=n)
        line = ((self.line + np.cumsum(jumps)) % D).astype(np.int8)
        end = np.bitwise_xor.accumulate(SHIFT[line]) ^ self.point
        start = np.empty_like(end)
        start[0], start[1:] = self.point, end[:-1]
        self.line, self.point = int(line[-1]), int(end[-1])
        return start, end, line


def sample(steps, block, seed_a, seed_b):
    first, second = Walk(seed_a), Walk(seed_b)
    first.advance(1)
    second.advance(1)
    phase = edge_phases()
    last_return = np.array([0, 0, 0]) if first.point == 0 else None
    phase_sum, ten_edges = 0, 0
    total, blocks = np.zeros(8, dtype=np.int64), []
    for t in range(0, steps - 1, block):
        n = min(block, steps - 1 - t)
        start, end, direction = first.advance(n)
        second_start, second_end, _ = second.advance(n)
        both = TEN[start] & TEN[second_start]
        both_stay = both & TEN[end] & TEN[second_end]
        same = both_stay & (end == second_end)
        phases = phase_sum + np.cumsum(phase[direction, start])
        crossings = ten_edges + np.cumsum(TEN[start] & TEN[end])
        phase_sum, ten_edges = int(phases[-1]) % 4, int(crossings[-1])
        hits = np.flatnonzero(end == 0)
        ends = np.column_stack((t + hits + 1, phases[hits], crossings[hits]))
        if last_return is not None:
            ends = np.vstack((last_return, ends))
        if len(ends):
            last_return = ends[-1].copy()
        length, power, inside = np.diff(ends, axis=0).T
        assert np.all(power % 2 == 0)
        signs = 1 - power % 4
        row = np.array(
            [
                len(length),
                length.sum(),
                length @ length,
                signs.sum(),
                (inside == 0).sum(),
                both.sum(),
                both_stay.sum(),
                same.sum(),
            ],
            dtype=np.int64,
        )
        total += row
        if n == block:
            blocks.append(row)
    return total, np.array(blocks, dtype=np.int64).reshape(-1, len(total))


def avoidance():
    """Solve the two encounter conditions using the permitted next directions."""
    leave, close = set(), set()
    for x in POINTS:
        for j in range(D):
            prev = x ^ int(SHIFT[j])
            next_points = [x ^ int(SHIFT[k]) for k in range(D) if k != j]
            if TEN[x] and prev.bit_count() == D - 1:
                leave.add(Fraction(sum(y.bit_count() == D - 1 for y in next_points), D - 1))
            if x.bit_count() == D - 1 and TEN[prev]:
                close.add(Fraction(next_points.count(0), D - 1))
    (p,) = leave
    (q,) = close
    return p * q / (1 - p * (1 - q))  # s=p[q+(1-q)s], conditional on reaching the first face.


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--steps', type=int, default=40_000_000)
    parser.add_argument('--block-size', type=int, help='default 100000, or smaller for short runs')
    parser.add_argument('--seed-a', type=int, default=1)
    parser.add_argument('--seed-b', type=int, default=2)
    args = parser.parse_args()
    if args.steps < 2 or (args.block_size is not None and args.block_size < 1):
        parser.error('steps must be at least 2 and block size must be positive')
    block = args.block_size or min(100_000, max(1, (args.steps - 1) // 20))
    total, blocks = sample(args.steps, block, args.seed_a, args.seed_b)
    returns, length_sum, length_sq, sign_sum, avoiding, starts, kept, matched = map(int, total)
    print(f'Steps per walk {args.steps}; seeds {args.seed_a}, {args.seed_b}.')
    print(
        f'Complete returns {returns}; positive {(returns + sign_sum) // 2}, '
        f'negative {(returns - sign_sum) // 2}, without a ten-to-ten edge {avoiding}.'
    )
    print(f'Both start on the ten {starts}; both stay {kept}; same endpoint {matched}.')
    print(f'Block SE uses full blocks of {block} successive opportunities ({len(blocks)} blocks).')

    def report(label, numerator, denominator, i, j):
        if not denominator:
            print(f'{label}: no observations')
            return float('nan'), float('nan')
        valid = blocks[:, j] > 0
        ratios = blocks[valid, i] / blocks[valid, j]
        se = ratios.std(ddof=1) / sqrt(len(ratios)) if len(ratios) > 1 else float('nan')
        mean = numerator / denominator
        print(f'{label} = {mean:.10g}  block SE {se:.5g} ({len(ratios)} nonempty blocks)')
        return mean, se

    report("F'(1)", length_sum, returns, 1, 0)
    report('Phi(1)', sign_sum, returns, 3, 0)
    report('f', matched, starts, 7, 5)
    s, se = report('s', avoiding, returns, 4, 0)
    exact = avoidance()
    faces = comb(D - 1, 2)
    print(f'Exact avoidance probability {exact}.')
    if returns > 1:
        length_error = sqrt((length_sq - length_sum**2 / returns) / (returns * (returns - 1)))
        sign_error = sqrt((1 - (sign_sum / returns) ** 2) / (returns - 1))
        avoidance_error = sqrt(s * (1 - s) / (returns - 1))
        print(
            f'Per-return SE: length {length_error:.5g}, sign {sign_error:.5g}, s {avoidance_error:.5g}.'
        )
    if s < 1:
        value = s / (faces * (1 - s))
        err = se / (faces * (1 - s) ** 2)
        theory = exact / (faces * (1 - exact))
        print(f's/[{faces}(1-s)] = {value:.10g}  block delta-method SE {err:.5g}; exact {theory}.')


if __name__ == '__main__':
    main()
