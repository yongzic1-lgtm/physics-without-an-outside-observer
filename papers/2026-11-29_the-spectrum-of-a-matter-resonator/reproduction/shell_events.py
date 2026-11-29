"""Classify all binary point sources matching one native colour occupancy.

Run with Python 3 and NumPy. The exact enumeration uses integers. A second
calculation on the 80 directed states checks the response coefficients, the
sign convention, the half-step lift and conditional two-source examples.

The pressure is log(4/rho(B exp(-g))) with entrywise arc weights. Its slope
is the mean reward and its negative Hessian is the integrated covariance.
For an adjacency character of eigenvalue l, its stationary nonbacktracking
correlation obeys c(0)=1, c(1)=l/5, 4c(n+2)=l c(n+1)-c(n). Thus the
integrated covariance is 2 sum_{n>=0} c(n)-1 = 3(5+l)/(5(5-l)).
"""

from fractions import Fraction
from itertools import combinations, product

import numpy as np


LINES = "hkabc"
POINTS = np.array([x for x in range(32) if x.bit_count() % 2 == 0])


def mask_of(binary):
    return sum(int(v) << j for j, v in enumerate(binary))


def classify_point_sources():
    """Exhaust the 65,536 subsets; the curvature comparison is exact."""
    bits = (POINTS[:, None] >> np.arange(5)) & 1
    characters = 1 - 2 * bits
    # Pair products have adjacency eigenvalue +1; single bits have -3.
    pairs = np.column_stack(
        [characters[:, i] * characters[:, j] for i, j in combinations(range(5), 2)]
    )
    basis = np.column_stack([np.ones(16, dtype=int), pairs, characters])
    assert np.array_equal(basis.T @ basis, 16 * np.eye(16, dtype=int))
    gains = {l: Fraction(3 * (5 + l), 5 * (5 - l)) for l in (1, -3)}
    assert gains == {1: Fraction(9, 10), -3: Fraction(3, 20)}
    masks = np.arange(1 << 16)
    indicators = ((masks[:, None] >> np.arange(16)) & 1).astype(np.int16)
    balanced = indicators.sum(axis=1) == 8
    fourier = indicators[balanced] @ basis.astype(np.int16)
    # For mean 1/2, Parseval gives sum(nonconstant coefficients**2)=64
    # before the 1/16 Fourier normalization. Relative to the minimal
    # curvature 3/80, excess is (9/10-3/20) times the +1 Fourier energy.
    assert np.all(np.sum(fourier[:, 1:]**2, axis=1) == 64)
    weights_one = np.sum(fourier[:, 1:11]**2, axis=1)
    passing = set(masks[balanced][weights_one == 0].tolist())
    native = {mask_of(b) for b in bits.T} | {mask_of(1 - b) for b in bits.T}
    assert passing == native and len(passing) == 10
    # If a balanced indicator passes, 1-2g is a sum of five single
    # characters. In its square all ten pair characters are orthogonal.
    # Therefore all pairwise coefficient products vanish and just one
    # single character has coefficient +1 or -1.
    return int(balanced.sum()), len(passing)


def directed_walk():
    states = [(x, previous) for x in POINTS for previous in range(5)]
    index = {state: i for i, state in enumerate(states)}
    steps = [(i, index[(x ^ (31 ^ (1 << s)), s)], s)
             for i, (x, previous) in enumerate(states)
             for s in range(5) if s != previous]
    start, finish, direction = np.asarray(steps).T
    transition = np.zeros((80, 80))
    transition[start, finish] = 0.25
    assert np.all(transition.sum(axis=0) == 1)
    assert np.all(transition.sum(axis=1) == 1)
    return np.asarray([x for x, _ in states]), start, finish, direction, transition


def equivalent_binary_arc_marks(x, start, finish, direction, line=2):
    """Count arc marks equal to the point occupancy on every closed history.

    A difference with zero sum on every reduced circuit is the gradient of
    a state potential. For marks depending only on the point and next line,
    its value at (x,t) is the same for all previous lines t: any two share
    a legitimate next line. Thus the potential lives on points. On an edge
    of the named line its endpoints have the same occupancy, which makes its
    potential equal at the endpoints. Contract these edges. All four lower
    vertices join all four upper vertices, and 0 <= f(high)-f(low) <= 1.
    Binary integrality fixes the potential to two consecutive integers, up
    to a common shift. Constant lower or constant upper values give 30 lifts.
    """
    representatives = np.minimum(x, x ^ (31 ^ (1 << line)))
    classes = sorted(set(representatives), key=lambda r: ((r >> line) & 1, r))
    state_class = np.array([classes.index(r) for r in representatives])
    native = (x[start] >> line) & 1
    assert len(classes) == 8
    transverse = {(state_class[i], state_class[j])
                  for i, j in zip(start, finish) if state_class[i] < 4 <= state_class[j]}
    assert transverse == set(product(range(4), range(4, 8)))
    count = 0
    for levels in product(range(2), repeat=8):
        if min(levels) != 0:
            continue
        potential = np.asarray(levels)[state_class]
        arc = native + potential[finish] - potential[start]
        if np.all((arc == 0) | (arc == 1)):
            assert np.all([arc[direction == j].sum() == 32 for j in range(5) if j != line])
            count += 1
    assert count == 30
    return count


def covariance(left, right, start, finish, fundamental):
    """Integrated covariance via the full Markov chain at zero source."""
    left = left - np.mean(left)
    right = right - np.mean(right)
    outgoing_left = np.bincount(start, weights=left, minlength=80) / 4
    outgoing_right = np.bincount(start, weights=right, minlength=80) / 4
    return (
        np.mean(left * right)
        + np.mean(left * (fundamental @ outgoing_right)[finish])
        + np.mean(right * (fundamental @ outgoing_left)[finish])
    )


def occupancy_curvature_with_turn(turn_strength, coincident_lines):
    """Compute -4 d^2 P/dA^2 at A=0 in the tilted turn walk."""
    r = np.exp(-turn_strength)
    lam = (3 + np.sqrt(9 + 16*r)) / 2
    sizes = np.array([1, 4] if coincident_lines else [1, 1, 3])
    signs = np.array([1, -1] if coincident_lines else [-1, 1, -1])
    weights = np.ones(len(sizes))
    weights[0] = r
    perron = np.ones(len(sizes))
    perron[0] = 4/lam
    tilted = ((sizes - np.eye(len(sizes))) * (weights*perron)[None, :]
              / (lam*perron[:, None]))
    stationary = sizes*weights*perron**2
    stationary /= np.sum(stationary)
    np.testing.assert_allclose(stationary @ tilted, stationary, atol=2e-14)
    integrated = 2*stationary @ np.linalg.solve(np.eye(len(sizes)) - tilted*signs,
                                                np.ones(len(sizes))) - 1
    if coincident_lines:
        formula = 3*(lam-3)/(lam*(2*lam-3))
    else:
        formula = 3*lam*(lam-1)/((2*lam-3)*(lam**2+5*lam+12))
    np.testing.assert_allclose(integrated, formula, atol=2e-14)
    return formula


def directed_checks():
    x, start, finish, direction, transition = directed_walk()
    print(f"{equivalent_binary_arc_marks(x, start, finish, direction)} binary arc "
          "representations agree on every closed history; all hit 32 of the 64 h turns.")
    fundamental = np.linalg.inv(np.eye(80) - transition + np.ones((80, 80)) / 80)
    holds = [((x[start] >> j) & 1).astype(float) for j in range(5)]
    h, _, a, b, c = range(5)
    turn = (direction == h).astype(float)
    middle = holds[a]
    destination = ((x[finish] >> a) & 1).astype(float)
    midpoint = (middle + destination) / 2
    np.testing.assert_array_equal(midpoint[direction != a], 0.5)
    np.testing.assert_array_equal(midpoint[direction == a], middle[direction == a])

    def cov(left, right):
        return covariance(left, right, start, finish, fundamental)

    def matrix(weight):
        out = np.zeros((80, 80))
        out[start, finish] = np.exp(-weight)
        return out

    def pressure(weight):
        return np.log(4 / np.max(np.linalg.eigvals(matrix(weight)).real))

    cross = [cov(middle, e) for e in (middle, 1 - middle, holds[b])]
    np.testing.assert_allclose(cross, [3/80, -3/80, 0], atol=3e-14)
    np.testing.assert_allclose(cov(turn, middle), 0, atol=3e-14)
    np.testing.assert_allclose(cov((holds[b]+holds[c])/2, (holds[b]+holds[c])/2),
                               3/160, atol=3e-14)
    np.testing.assert_allclose(cov(1-2*middle, 1-2*middle), 3/20, atol=3e-14)
    pair = (1-2*middle) * (1-2*holds[b])
    np.testing.assert_allclose(cov(pair, pair), 9/10, atol=3e-14)
    assert (int(turn.sum()), int(middle.sum()), int((turn*middle).sum())) == (64, 160, 32)
    for u in (0, 0.1, 0.6, 2):
        for coincident in (False, True):
            occupancy_curvature_with_turn(u, coincident)

    # Strengths printed by the existing one-system equations (s,c,b).
    strange, charm, bottom = 0.23666168483805453, 2.7867962776374564, 12.761055269512758
    sources = {
        "turn": turn,
        "positive_same": middle,
        "positive_other": holds[b],
        "same_plus_turn": middle + turn,
        "other_plus_turn": holds[b] + turn,
        "opposite_plus_turn": 1 - middle + turn,
        "union_same": np.maximum(middle, turn),
        "halfstep_union": (1 - turn)*midpoint + turn,
    }
    print("source               bare_slope   unary_s       delta_cc      delta_bb")
    for name, mark in sources.items():
        values = [pressure(2*heavy*middle + strange*mark)
                  - pressure(2*heavy*middle + strange*turn) for heavy in (charm, bottom)]
        print(f"{name:20s} {mark.mean():10.6f} {pressure(strange*mark):12.9f} "
              f"{values[0]:13.9f} {values[1]:13.9f}")
    # Vertex sources on departure, arrival, or a convex endpoint split have
    # the same weight around every closed path. Verify the diagonal conjugacy
    # itself at nonzero held and turning strengths.
    background = 2*charm*middle + strange*turn
    vertex = (x >> a) & 1
    original = matrix(background + strange*middle)
    for theta in (0.5, 1.0):
        diagonal = np.exp(-theta*strange*vertex)
        lifted = matrix(background + strange*((1-theta)*middle + theta*destination))
        np.testing.assert_allclose(lifted, original * diagonal[None, :] / diagonal[:, None],
                                   atol=5e-15)
    # Every h turn crosses the colour bit. A rule that keeps the TOTAL
    # weight of the h turn equal to one while using colour occupancy on
    # the other arcs is the endpoint-symmetric union, cohomologous to
    # a point source plus a half turn. Two separately counted rewards
    # instead give one and a half on an h arc. These are different rules.
    np.testing.assert_array_equal((1 - turn)*midpoint + turn, midpoint + 0.5*turn)


if __name__ == "__main__":
    balanced_count, passing_count = classify_point_sources()
    print(f"65536 subsets, {balanced_count} with first derivative 1/2, "
          f"{passing_count} with negative second derivative 3/80.")
    print("Negative mixed derivatives for same, opposite, transverse = 3/80, -3/80, 0.")
    directed_checks()
