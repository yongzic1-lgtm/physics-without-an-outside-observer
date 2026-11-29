"""All ordered native arrival pairs for the relative sign-reversal measurement.

Run with Python 3 and NumPy. Calculations through the two-component source and
its zero are integer or rational. The single-walk first-return experiment is
evaluated separately by solving its absorbing signed system using SymPy.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations

import numpy as np
import sympy as sp


POINTS = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
FLAGS = tuple((x, j) for x in POINTS for j in range(5))
INDEX = {f: i for i, f in enumerate(FLAGS)}
FLIPS = [31 ^ (1 << j) for j in range(5)]
DEN = 2048 * 5**18


def line_sign(x, j):
    """Clifford blade sign in one ordered coordinate system."""
    return (-1)**((x & ((1 << j)-1)).bit_count() + j + (x & 10).bit_count())


def signed_step():
    step = np.zeros((80, 80), dtype=np.int64)
    generators = np.zeros((5, 16, 16), dtype=np.int64)
    for col, (x, incoming) in enumerate(FLAGS):
        for j, flip in enumerate(FLIPS):
            y = x ^ flip
            sign = line_sign(x, j)
            generators[j, POINTS.index(y), POINTS.index(x)] = sign
            step[INDEX[y, j], col] = sign * (2 - 5*int(incoming == j))
    eye = np.eye(16, dtype=np.int64)
    for j in range(5):
        for t in range(5):
            anticommutator = generators[j] @ generators[t] + generators[t] @ generators[j]
            assert np.array_equal(anticommutator, 2*int(j == t)*eye)
    assert np.array_equal(step.T @ step, 25*np.eye(80, dtype=np.int64))
    return step, abs(generators).sum(axis=0)


def projector_coefficients():
    # p(X)=(1-X)(5X^4+6X^2+5)(25X^4+14X^2+25)/2048.
    # The other nine roots of the relative walk annul it and p(-1)=1.
    return np.convolve([1, -1], np.convolve([5, 0, 6, 0, 5], [25, 0, 14, 0, 25]))


def point_columns(step, adjacency):
    powers = [np.eye(80, dtype=np.int64)]
    for _ in range(9):
        powers.append(powers[-1] @ step)
    weights = [int(c)*25**(9-n) for n, c in enumerate(projector_coefficients())]
    incidence = np.repeat(np.eye(16, dtype=np.int64), 5, axis=0)
    waves = [incidence.T @ u for u in powers]
    point_gram = sum(c*(v @ incidence)**2 for c, v in zip(weights, waves))
    laplacian = 5*np.eye(16, dtype=np.int64) - adjacency
    assert np.array_equal(point_gram, (DEN*25//20)*laplacian)
    # Each column is 80 times the matrix element from one ordered flag pair to x.
    cross = sum(c*v[:, :, None]*v[:, None, :] for c, v in zip(weights, waves))
    unit = DEN*5//80
    assert np.all(cross % unit == 0)
    return powers, weights, cross//unit


def all_dipoles(powers, weights, cross):
    support_sizes = np.count_nonzero(cross, axis=0)
    counts = Counter(map(int, support_sizes.flat))
    assert counts == {0: 1360, 2: 3840, 4: 480, 5: 640, 10: 80}
    assert set(np.unique(cross)) == {-4, -1, 0, 1, 4}
    faces = 0
    for lo, hi in combinations(range(16), 2):
        x, y = POINTS[lo], POINTS[hi]
        selected = (support_sizes == 2) & (cross[lo] != 0) & (cross[hi] != 0)
        i, j = np.where(selected)
        if (x ^ y).bit_count() != 2:
            assert len(i) == 0
            continue
        faces += 1
        assert len(i) == 48 and np.array_equal(cross[lo, i, j], -cross[hi, i, j])
        assert all(FLAGS[u][0] != FLAGS[v][0] for u, v in zip(i, j))
        sign = cross[hi, i, j]
        assert np.all(abs(sign) == 1)
        # E is the span of all the selected ordered pairs. Work in unnormalized
        # coordinates sign=sqrt(48)*v, dark=40*sqrt(48)*w, block=80*M.
        entries = sum(c*u[i[:, None], i]*u[j[:, None], j] for c, u in zip(weights, powers))
        unit = DEN//1600
        assert np.all(entries % unit == 0)
        block = entries // unit
        assert np.array_equal(block, block.T)
        dark = block @ sign - 720*sign
        assert set(np.unique(dark*sign)) == {-40, 40}
        assert dark @ sign == 0 and dark @ dark == 48*40**2
        assert np.array_equal(block @ dark, 1600*sign + 608*dark)
        assert np.count_nonzero(cross[:, i, j]) == 48*2
        # A different determination from the first three moments of the bright state.
        first = block @ sign
        m1 = Fraction(int(sign @ first), 48*80)
        m2 = Fraction(int(first @ first), 48*80**2)
        second = block @ first
        m3 = Fraction(int(first @ second), 48*80**3)
        m4 = Fraction(int(second @ second), 48*80**4)
        assert m4/20**4 == Fraction(2668181, 64000000)
        variance = m2-m1**2
        zero = (m3 - 2*m1*m2 + m1**3) / variance
        assert (m1, m2, m3, variance) == (9, Fraction(325,4), Fraction(3677,5), Fraction(1,4))
        assert zero == Fraction(38,5)
        # On the six ordered distinct complementary directions at the two
        # neighbouring points of the reference turn the sum of couplings squared is 3/8.
        if x == 0 and y == 3:
            ids = [(INDEX[FLIPS[0], h], INDEX[FLIPS[1], k])
                   for h in (2,3,4) for k in (2,3,4) if h != k]
            assert sum(Fraction(int(cross[hi, u, v]),4)**2 for u, v in ids) == Fraction(3,8)
            assert not np.any(cross[:, INDEX[FLIPS[0], 0], INDEX[0, 1]])
    assert faces == 80
    return counts, faces, zero


def single_point_return():
    """Signed expected first return at the actual agreement with fixed first direction."""
    interior = [(x, j) for x, j in FLAGS if x != 0]
    row = {f: i for i, f in enumerate(interior)}
    lhs = 4 * sp.eye(len(interior))
    rhs = sp.zeros(len(interior), 1)
    for i, (x, incoming) in enumerate(interior):
        for j, flip in enumerate(FLIPS):
            if j == incoming:
                continue
            y, sg = x ^ flip, line_sign(x, j)
            if y == 0:
                rhs[i] += sg
            else:
                lhs[i, row[y, j]] -= sg
    answers = sp.linsolve((lhs, rhs))
    values = next(iter(answers))
    signed_returns = {line_sign(0, j)*values[row[FLIPS[j], j]] for j in range(5)}
    assert len(signed_returns) == 1
    phi = Fraction(signed_returns.pop())
    # A specified one of four continuations, followed by a negative completed return.
    a = (1-phi)/8
    assert a == -phi / Fraction(2,5)
    return phi, a


if __name__ == "__main__":
    step, adjacency = signed_step()
    powers, weights, cross = point_columns(step, adjacency)
    counts, faces, zero = all_dipoles(powers, weights, cross)
    phi, a = single_point_return()
    assert zero*a == 1
    bare_at_zero = Fraction(3,2)/(4-zero) + Fraction(1,2)/(8-zero)
    source_slope = Fraction(3,1)/Fraction(1,2)**2
    assert bare_at_zero == Fraction(5,6) and source_slope*bare_at_zero**2 == Fraction(25,3)
    print("6,400 point supports by size:", sorted(counts.items()))
    print("Distance-two pairs checked:", faces, "with 48 ordered comparisons on each.")
    print("All visible source blocks: (9, 1/2; 1/2, 38/5). Coupling squared = 3.")
    print("Signed first return:", phi, "negative continuation:", a)
    print("Antiresonance:", zero, "product with independently solved continuation:", zero*a)
