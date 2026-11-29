"""Recover one charged stationary pole from a complete comparison of point pairs.

Run python charged_pole_from_counts.py with NumPy, mpmath, and SymPy.
The forward calculation diagonalizes the graph and the native single-source
block. Its inverse sees only recorded probabilities and the two point bands.
"""
from fractions import Fraction
from itertools import combinations
import math

import mpmath as mp
import numpy as np
import sympy as sp


POINTS = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
INDEX = {x: i for i, x in enumerate(POINTS)}
PAIRS = tuple(combinations(POINTS, 2))
FACES = tuple(x for x in POINTS if x.bit_count() == 2)
HOLD = Fraction(5, 38)


def contrast(x, y):
    result = np.zeros(16, dtype=np.int64)
    result[INDEX[y]], result[INDEX[x]] = 1, -1
    return result


def compare_geometry():
    by_distance = {2: np.zeros((16, 16), dtype=np.int64),
                   4: np.zeros((16, 16), dtype=np.int64)}
    for x, y in PAIRS:
        diff = contrast(x, y)
        by_distance[(x ^ y).bit_count()] += np.outer(diff, diff)
    lap = by_distance[4]
    all_pairs = 16 * np.eye(16, dtype=np.int64) - np.ones((16, 16), dtype=np.int64)
    assert np.array_equal(by_distance[2] + lap, all_pairs)
    assert np.array_equal(np.diag(lap), np.full(16, 5))
    assert np.count_nonzero(np.triu(lap, k=1)) == 40
    assert len(PAIRS) == 120
    # Each homogeneous pair weight is uniquely fixed by the two eigenspaces.
    p_edge, p_face = sp.symbols("p_edge p_face")
    w = sp.solve([n*p_edge+(16-n)*p_face-1 for n in (4, 8)], [p_edge, p_face])
    assert w == {p_edge: sp.Rational(1, 16), p_face: sp.Rational(1, 16)}
    return lap


def record(lap, origin, own_face):
    b = contrast(origin, origin ^ own_face)
    a = float(HOLD)
    block = np.zeros((17, 17))
    block[0, 0] = -a**5
    block[1:, 0] = block[0, 1:] = a**3 * b
    block[1:, 1:] = lap
    eig, state = np.linalg.eigh(block)
    assert np.count_nonzero(eig < -1e-11) == 1
    pole = eig[0]
    e, points = state[0, 0], state[1:, 0]
    assert abs(np.sum(points)) < 1e-11  # the uniform component is dark
    pair_probs = {(x, y): (points[INDEX[x]]-points[INDEX[y]])**2 / 16
                  for x, y in PAIRS}
    assert abs(sum(pair_probs.values()) + e**2 - 1) < 4e-14
    groups = [[], [], []]
    for face in FACES:
        pair = tuple(sorted((origin, origin ^ face)))
        groups[(face & own_face).bit_count()].append(pair_probs[pair])
    assert [len(g) for g in groups] == [3, 6, 1]
    assert all(max(g) - min(g) < 2e-18 for g in groups)
    # The 16 orthogonal original facts give a second experiment with no
    # coherent pair preparations. The six small and eight dark entries are
    # grouped relative to the charged turn and its mate only.
    own_two = {origin, origin ^ own_face}
    disjoint = [origin ^ face for face in FACES if face & own_face == 0]
    small = [*disjoint, *(site ^ own_face for site in disjoint)]
    dark = set(POINTS) - own_two - set(small)
    signal = np.square(points)
    own_signal = sum(signal[INDEX[x]] for x in own_two)
    small_signal = sum(signal[INDEX[x]] for x in small)
    assert len(small) == 6 and len(dark) == 8
    assert max(signal[INDEX[x]] for x in dark) < 1e-27
    assert math.isclose(own_signal+small_signal, np.sum(signal), rel_tol=1e-13)
    # A single carried comparison along any of the three remaining lines.
    splits = [sum(signal[INDEX[x]] for x in POINTS if (origin ^ x) & (1 << j))
              for j in range(5) if not own_face & (1 << j)]
    held = [sum(signal[INDEX[x]] for x in POINTS if (origin ^ x) & (1 << j))
            for j in range(5) if own_face & (1 << j)]
    assert max(splits) - min(splits) < 2e-18
    assert math.isclose(sum(splits)/3, 2*small_signal/3, rel_tol=1e-10)
    for h_read in held:
        assert math.isclose(2*h_read, own_signal+small_signal, rel_tol=1e-10)
        s_line = 7 - math.sqrt(4*h_read/splits[0]-3)
        c_line = ((4-s_line)*(8-s_line))**2*splits[0]/(4*(1-2*h_read))
        assert abs(s_line-pole) < 2e-10 and abs(c_line-a**6) < 3e-15
    return pole, e**2, tuple(map(sum, groups)), (own_signal, small_signal, splits[0])


def invert(e, disjoint, intersects):
    x = mp.sqrt(intersects / (2 * disjoint))
    s = 8 - 1 / (1-x)
    strength = 16 * (4-s)**2 * disjoint / (3 * e)
    h = (14-2*s) / ((4-s)*(8-s))
    return s, strength, s + strength*h


def signed_green_check(lap):
    # Compare the physical reciprocal Green entries in the full and open blocks.
    a = sp.Rational(HOLD.numerator, HOLD.denominator)
    sources = sp.Matrix.hstack(*[sp.Matrix(contrast(0, face)) for face in FACES])
    fold = sources[:, 0]
    matrix = sp.Matrix(lap)
    block = sp.Matrix([[-a**5]]).row_join(a**3*fold.T)
    block = block.col_join((a**3*fold).row_join(matrix))
    eye = sp.eye(16)
    for s in (-1, 1, 9):
        green = (matrix-s*eye).inv()
        h = (fold.T*green*fold)[0]
        received = sources.T*(block-s*sp.eye(17)).inv()[1:, 1:]*sources
        bare = sources.T*green*sources
        left = sources.T*green*fold
        shift = a**6 * left*left.T / (-a**5-s-a**6*h)
        assert received-bare == shift and shift.rank() == 1


def main():
    mp.mp.dps = 65
    lap = compare_geometry()
    signed_green_check(lap)
    a = mp.mpf(HOLD.numerator)/HOLD.denominator
    h = lambda s: (14-2*s) / ((4-s)*(8-s))
    true_s = mp.findroot(lambda s: s+a**5+a**6*h(s), -a**5)
    p_e = 1 / (1+a**6*mp.diff(h, true_s))
    denominator = (4-true_s)*(8-true_s)
    own_fraction = (7-true_s)**2 / ((7-true_s)**2+3)
    small_fraction = 6*p_e*a**6 / denominator**2
    binary = 2 / ((7-true_s)**2+3)
    o_zero = 3 * p_e * a**6 / (16*(4-true_s)**2)
    o_one = 6 * p_e * a**6 * ((7-true_s)/((4-true_s)*(8-true_s)))**2 / 16
    observed = invert(p_e, o_zero, o_one)
    for value, exact in zip(observed, (true_s, a**6, -a**5)):
        assert abs(value-exact) < mp.mpf("1e-58")
    for origin in POINTS:
        for face in FACES:
            pole, e, (disjoint, intersects, same), (own, small, split) = record(lap, origin, face)
            recovered = invert(e, disjoint, intersects)
            # Use separately tallied intensities to retain precision near f=1.
            f = own / (own+small)
            from_f = 7 - math.sqrt(3*own/small)
            from_leak = (4-from_f)**2*(8-from_f)**2*small/(6*e)
            assert math.isclose(f, float(own_fraction), abs_tol=2e-12)
            assert abs(from_f-true_s) < mp.mpf("2e-10")
            assert abs(from_leak-a**6) < mp.mpf("3e-15")
            from_binary = 7-math.sqrt(2*(own+small)/split-3)
            assert abs(from_binary-true_s) < mp.mpf("2e-10")
            assert math.isclose(pole, float(true_s), abs_tol=2e-13, rel_tol=0)
            assert abs(e-float(p_e)) < 4e-14
            for got, want in zip((disjoint, intersects, *recovered),
                                 (o_zero, o_one, *observed)):
                assert abs(got-want) < max(9e-10*abs(want), mp.mpf("2e-11"))
            assert math.isclose(same, 2*intersects/3, rel_tol=1e-9)
    for name, value in (("probability of a point return", 1-p_e),
                        ("one opposite answer given a point return", binary),
                        ("own two given a point return", own_fraction),
                        ("excess over s=0", own_fraction-mp.mpf(49)/52),
                        ("six small point facts", small_fraction),
                        ("return to own endpoint", p_e),
                        ("three disjoint faces", o_zero), ("six overlapping faces", o_one),
                        ("adjacent/distinct per-face intensity ratio", o_one/(2*o_zero)),
                        ("inferred spectral displacement", observed[0]),
                        ("inferred squared source amplitude", observed[1]),
                        ("inferred diagonal source energy", observed[2])):
        print(name, mp.nstr(value, 27))
    print("Checked all 16 origins and their 10 own faces; full resolvents at -1, 1, 9.")


if __name__ == "__main__":
    main()
