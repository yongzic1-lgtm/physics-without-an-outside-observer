"""Sample the charged turn and its normalized endpoint comparisons.

Run with Python 3 and NumPy. The walk and the subsequent projection shots
use separate PCG64 streams. Examples and defaults are given by --help.
"""

import argparse
from itertools import combinations, permutations, product

import numpy as np


# Four independent relative translations. Their sum is the fifth translation.
FLIP = np.array([1, 2, 4, 8, 15], dtype=np.uint8)
LINES = range(len(FLIP))
POINTS = range(16)
FACES = list(combinations(LINES, 2))


def own_flags(origin, held):
    return {(origin, line) for line in LINES} | {(origin ^ int(FLIP[held]), held)}


def sample_rounds(rng, origin, previous, held, n):
    """Start just after the actual turn. Stop on its nth subsequent occurrence."""
    own = own_flags(origin, held)
    after = origin ^ int(FLIP[held])
    vertex, incoming = after, held
    elapsed = reward = prev_end = prev_reward = completed = 0
    result = np.empty((n, 2), dtype=np.int64)
    while completed < n:
        # Chunk length controls storage only. Steps beyond the final return are discarded.
        size = min(131072, max(2048, 256 * (n - completed)))
        jumps = rng.integers(1, len(FLIP), size, dtype=np.uint8)
        leave = ((incoming + jumps.cumsum(dtype=np.uint32)) % len(FLIP)).astype(np.uint8)
        arrive = np.empty_like(leave)
        arrive[0], arrive[1:] = incoming, leave[:-1]
        ends = vertex ^ np.bitwise_xor.accumulate(FLIP[leave])
        starts = np.empty_like(ends)
        starts[0], starts[1:] = vertex, ends[:-1]

        # Each other flag compares with the own flags. A departure along h
        # also registers the pair of distinct own flags at that relative point.
        other = (starts != origin) & ((starts != after) | (arrive != held))
        sums = np.cumsum(other * (len(own) + (leave == held)), dtype=np.int64)
        hits = np.flatnonzero((starts == origin) & (arrive == previous) & (leave == held))
        hits = hits[: n - completed]
        if len(hits):
            times, rewards = elapsed + hits + 1, reward + sums[hits]
            rows = result[completed : completed + len(hits)]
            rows[:, 0] = np.diff(times, prepend=prev_end)
            rows[:, 1] = np.diff(rewards, prepend=prev_reward)
            prev_end, prev_reward = times[-1], rewards[-1]
            completed += len(hits)
        vertex, incoming = int(ends[-1]), int(leave[-1])
        elapsed, reward = elapsed + size, reward + sums[-1]
    return result


def sample_projections(rng, n):
    """Sample each local projection on its normalized incident state."""
    basis = np.eye(len(FACES))
    contrast = basis - basis.mean(axis=0)
    column_survival = (contrast**2).sum(axis=0)
    all_shots = []
    for h in LINES:
        keep = np.array([h not in face for face in FACES])
        for face in np.flatnonzero(keep):
            state = contrast[:, face]
            p1 = state @ state
            retained = keep * state / np.sqrt(p1)
            p2 = retained @ retained
            retained /= np.sqrt(p2)
            out = contrast @ retained

            passed1 = rng.random(n) < p1
            passed2 = passed1 & (rng.random(n) < p2)
            coherent = passed2 & (rng.random(n) < out @ out)
            # Same first two results in both protocols. In the second
            # protocol a surviving middle face is also recorded internally.
            middle = rng.choice(len(FACES), size=n, p=retained**2)
            recorded = passed2 & (rng.random(n) < column_survival[middle])
            all_shots.append(np.column_stack((passed1, passed2, coherent, recorded)))
    return np.concatenate(all_shots)


def material_moments(origin):
    """Multiply the positive transmission obtained from the three contractions."""
    exchange = np.ones(len(POINTS))
    exchange[[origin, *(origin ^ FLIP)]] = -1
    e = np.eye(len(POINTS))[:, origin]
    columns = np.column_stack((np.ones_like(e), -exchange, -4 * e)) / 4
    gram = 4 * columns.T @ columns / len(FLIP)
    common = np.ones(gram.shape[0])
    t = (common @ gram @ common) / (common @ common)
    direction = columns @ common
    direction /= np.linalg.norm(direction)
    transmission = np.eye(len(POINTS)) - (1 - t) * np.outer(direction, direction)
    return [e @ np.linalg.matrix_power(transmission, m) @ e for m in (1, 2, 3)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=20261201)
    parser.add_argument(
        '--rounds-per-turn',
        type=int,
        default=2048,
        help='complete returns sampled at each of the actual turns',
    )
    parser.add_argument(
        '--shots-per-face',
        type=int,
        default=32768,
        help='trials at each held line and each preserving face',
    )
    args = parser.parse_args()
    if args.rounds_per_turn < 1 or args.shots_per_face < 1:
        parser.error('Both sample sizes must be positive.')
    a, b = np.random.SeedSequence(args.seed).spawn(2)
    walk_rng, face_rng = (np.random.Generator(np.random.PCG64(s)) for s in (a, b))
    print(f'NumPy {np.__version__}, PCG64, seed {args.seed}, child streams (0,) and (1,).')

    turns = [(o, k, h) for o in POINTS for k, h in permutations(LINES, 2)]
    samples = np.concatenate(
        [sample_rounds(walk_rng, *turn, args.rounds_per_turn) for turn in turns]
    )
    duration, count = samples.T
    n = len(samples)
    print(
        f'{n:,} complete independent rounds on {len(turns)} turns; {int(duration.sum()):,} steps.'
    )
    for name, values in [('Duration', duration), ('Local comparisons', count)]:
        print(f'{name}: {values.mean():.7f} +/- {values.std(ddof=1)/np.sqrt(n):.7f} (one SE)')
    print(f'Round-level correlation of count and duration: {np.corrcoef(samples.T)[0,1]:.8f}')
    # A more precise separate estimate uses the known stationary return time.
    rate = count.sum() / duration.sum()
    rate_se = (count - rate * duration).std(ddof=1) / (duration.mean() * np.sqrt(n))
    print(
        f'Using E[duration]={len(turns)}: {len(turns)*rate:.7f} +/- {len(turns)*rate_se:.7f} (delta-method SE)'
    )
    totals = set()
    for origin, held in product(POINTS, LINES):
        own = own_flags(origin, held)
        comparisons = sum(
            len(own) + (departure == held)
            for point, arrival, departure in turns
            if (point, arrival) not in own
        )
        totals.add(comparisons)
    (target,) = totals
    print(f'Analytic comparisons per round at every marked location and held line: {target}.')

    shots = sample_projections(face_rng, args.shots_per_face)
    total = len(shots)
    means = shots.mean(axis=0)
    cov = np.cov(shots.T, ddof=1) / total
    moments = material_moments(0)
    assert all(np.allclose(material_moments(o), moments) for o in POINTS)
    print(f'{total:,} paired normalized-endpoint trials over all preserving faces.')
    for i, label in enumerate(('first', 'both', 'coherent third', 'middle face recorded, third')):
        print(
            f'{label}: {int(shots[:,i].sum())}/{total}, {means[i]:.7f} +/- {np.sqrt(cov[i,i]):.7f} (one SE)'
        )
    gap_se = np.sqrt(cov[2, 2] + cov[3, 3] - 2 * cov[2, 3])
    print(f'Paired third-probability difference: {means[2]-means[3]:.7f} +/- {gap_se:.7f}')
    if cov[2, 2] * cov[3, 3] > 0:
        print(
            f'Correlation of third outcomes across protocols: {cov[2,3]/np.sqrt(cov[2,2]*cov[3,3]):.7f}'
        )
    print('Independent material-side matrix products:', ', '.join(f'{p:.9f}' for p in moments))
    # Infer t and its logarithmic share only in the two-point positive
    # spectrum {1,t}. Propagate the joint sampling covariance of C1,C2.
    u, v = means[:2]
    if u < 1 and 0 < u - v < 1 - u:
        t = (u - v) / (1 - u)
        dt = np.array([(1 - v) / (1 - u) ** 2, -1 / (1 - u)])
        w = (1 - u) / (1 - t)
        dw = np.array([-1 / (1 - t), 0]) + (1 - u) * dt / (1 - t) ** 2
        slope = -w * np.log(t)
        ds = -np.log(t) * dw - (w / t) * dt
        print(
            f'From first two frequencies in the two-point spectrum: t={t:.7f} +/- {np.sqrt(dt@cov[:2,:2]@dt):.7f}, '
            f'logarithmic share={slope:.7f} +/- {np.sqrt(ds@cov[:2,:2]@ds):.7f} (delta-method SE).'
        )
    print(
        'Standard errors refer to the sampled finite-graph returns and normalized projection sequences.'
    )


if __name__ == '__main__':
    main()
