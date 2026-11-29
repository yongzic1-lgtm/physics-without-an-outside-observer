"""All 80 native dipoles on the signed 16-point graph, in a single comparison.

Usage: python all_native_dipoles_1129.py
Requires NumPy and SymPy. No project files, data, fitted numbers or spectrum
files are read. The comparisons, symmetries and polynomial returns are
constructed from the 80 by 80 signed step. All certificates use integers or
rational numbers. Numerical roots are printed as a convenience.
"""

from collections import Counter
from itertools import product
from math import comb

import numpy as np
import sympy as sp


POINTS = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
INDEX = {x: n for n, x in enumerate(POINTS)}
G = tuple(31 ^ (1 << j) for j in range(5))
SYMBOL = sp.Symbol("s")


def sign(a, b):
    return (-1) ** ((a & b).bit_count() % 2)


def gauge(z):
    """The translation sign on edge label j is (-1)^gauge(z)_j."""
    mask = 0
    for j in range(5):
        parity = ((z & ((1 << j) - 1)).bit_count() + (z & 10).bit_count()) % 2
        mask |= parity << j
    assert mask.bit_count() % 2 == 0
    return mask


def native_step():
    """S=5U. A flag index is 5*INDEX[x]+j."""
    step = np.zeros((80, 80), dtype=np.int64)
    for x in POINTS:
        for j, k in product(range(5), repeat=2):
            native_sign = (-1) ** j * sign(gauge(x), 1 << j)
            step[5 * INDEX[x ^ G[j]] + j, 5 * INDEX[x] + k] = (
                native_sign * (2 - 5 * (j == k))
            )
    assert np.array_equal(step.T @ step, 25 * np.eye(80, dtype=np.int64))
    return step


def raw_projector(step):
    """Coefficients for P_- of U x conjugate(U), and the whole point coupling."""
    powers = [np.eye(80, dtype=np.int64)]
    for _ in range(9):
        powers.append(powers[-1] @ step)
    # The three factors have zeros at the nine undesired relative phases.
    coefficients = np.convolve([1, -1], np.convolve([5, 0, 6, 0, 5], [25, 0, 14, 0, 25]))
    assert sum(int(a) * (-1) ** n for n, a in enumerate(coefficients)) == 2048
    denominator = 2048 * 5 ** 18
    numerators = [int(a) * 25 ** (9 - n) for n, a in enumerate(coefficients)]
    incidence = np.repeat(np.eye(16, dtype=np.int64), 5, axis=0)
    waves = [incidence.T @ power for power in powers]

    # Bound the absolute sum before fixed-width integer multiplication.
    for collection in (powers, waves):
        bound = sum(abs(a) * int(np.max(np.abs(v))) ** 2 for a, v in zip(numerators, collection))
        assert bound < np.iinfo(np.int64).max
    entries = sum(a * v[:, :, None] * v[:, None, :] for a, v in zip(numerators, waves))
    scale = denominator * 5 // 80
    assert np.all(entries % scale == 0)
    # cross[x,i,j]=80*<Dx|P|i,bar(j)>.
    cross = entries // scale
    adjacency = np.abs(incidence.T @ step @ incidence) // 5
    assert np.all(adjacency.sum(axis=0) == 5)
    return powers, numerators, denominator, cross, adjacency


def certify_receivers(cross, adjacency):
    counts = np.count_nonzero(cross, axis=0)
    dipoles = counts == 2
    multiplicity = Counter()
    for i, j in zip(*np.where(dipoles)):
        column = cross[:, i, j]
        r, t = np.flatnonzero(column)
        assert i // 5 != j // 5 and (POINTS[r] ^ POINTS[t]).bit_count() == 2
        assert abs(column[r]) == 1 and column[r] == -column[t]
        multiplicity[(r, t)] += 1
    assert len(multiplicity) == 80 and set(multiplicity.values()) == {48}
    assert int(dipoles.sum()) == 3840

    # Each all-flags outcome E_k has point weight D^dagger P E_k P D.
    r = sp.Rational
    classes = {
        0: (1360, 0, 0, 0),
        2: (3840, r(9, 100), r(3, 50), r(3, 40)),
        4: (480, r(3, 200), r(3, 100), r(3, 160)),
        5: (640, r(9, 100), r(11, 50), r(1, 8)),
        10: (80, r(1, 200), r(9, 100), r(1, 32)),
    }
    assert set(np.unique(counts)) == set(classes)
    for k, (number, grade_two, grade_four, diagonal) in classes.items():
        columns = cross[:, counts == k]
        gram = columns @ columns.T
        assert columns.shape[1] == number and np.all(np.diag(gram) == 6400 * diagonal)
        for key in POINTS:
            character = np.array([sign(key, x) for x in POINTS], dtype=np.int64)
            target = {0: 0, 2: grade_two, 4: grade_four}[key.bit_count()]
            assert np.array_equal(gram @ character, int(6400 * target) * character)

    laplacian = 5 * np.eye(16, dtype=np.int64) - adjacency
    distance_two = 16 * np.eye(16, dtype=np.int64) - laplacian - np.ones((16, 16), dtype=np.int64)
    columns = cross[:, dipoles]
    assert np.array_equal(columns @ columns.T, 48 * distance_two)
    assert np.all(np.diag(laplacian @ laplacian) == 30)
    assert np.all(np.diag(3 * distance_two) == 30)
    return dipoles


def character_blocks(powers, numerators, denominator, cross, dipoles):
    # First flag based at zero marks exactly one representative of each free
    # simultaneous translation orbit. Different endpoints correspond to nested
    # alternatives of one comparison and remain coherent in its passing outcome.
    representatives = [
        (j, 5 * INDEX[delta] + k)
        for delta in POINTS
        for j, k in product(range(5), repeat=2)
        if dipoles[j, 5 * INDEX[delta] + k]
    ]
    assert len(representatives) == 240
    left, right = np.array(representatives).T
    blocks = {key: np.zeros((241, 241), dtype=np.int64) for key in POINTS}
    for key, block in blocks.items():
        character = np.array([sign(key, x) for x in POINTS], dtype=np.int64)
        block[0, 0] = 160 * key.bit_count()  # 1600 times D^dagger P D
        block[0, 1:] = 20 * character @ cross[:, left, right]
        block[1:, 0] = block[0, 1:]

    for z in POINTS:
        translated_left = 5 * INDEX[z] + left
        translated_right = np.array([5 * INDEX[z ^ POINTS[f // 5]] + f % 5 for f in right])
        native_phase = np.array([sign(gauge(z), POINTS[f // 5]) for f in right])
        assert np.all(dipoles[translated_left, translated_right])
        # Matrix elements from a representative to each translated representative.
        relative = sum(
            a * power[left[:, None], translated_left] * power[right[:, None], translated_right]
            for a, power in zip(numerators, powers)
        )
        assert np.all(relative % (denominator // 1600) == 0)
        relative = relative // (denominator // 1600) * native_phase
        for key, block in blocks.items():
            block[1:, 1:] += sign(key, z) * relative
    assert all(np.array_equal(block, block.T) for block in blocks.values())
    # A closed state at eigenvalue zero, from only the two directions of each
    # actual receiver. Its norm exhausts the grade-two residue found below.
    for key, block in blocks.items():
        if key.bit_count() != 2:
            continue
        directions_outside = np.array([
            2 - (key & ((1 << j) | (1 << (k % 5)))).bit_count() for j, k in representatives
        ], dtype=np.int64)
        assert np.all(block[0, 1:] % 40 == 0)
        carrier = np.zeros(241, dtype=np.int64)
        carrier[0] = 24
        carrier[1:] = -(block[0, 1:] // 40) * directions_outside
        assert not np.any(block @ carrier)
        assert Counter(abs(int(x)) for x in carrier[1:]) == {0: 96, 1: 96, 2: 48}
        assert carrier @ carrier == 36 * carrier[0] == 864
    return blocks


def point_resolvent(block):
    """Find the first point-vector polynomial relation, rather than imposing its order."""
    point = np.zeros(len(block), dtype=object)
    point[0] = 1
    columns = [point]
    # The integer column inner products have a singular Gram matrix precisely
    # when the columns are linearly dependent over the rationals.
    gram = [[1]]
    while True:
        vector = block @ columns[-1]
        products = [int(u @ vector) for u in columns]
        for row, value in zip(gram, products):
            row.append(value)
        gram.append(products + [int(vector @ vector)])
        columns.append(vector)
        nullspace = sp.Matrix(gram).nullspace()
        if nullspace:
            break
        assert len(columns) <= len(block)

    assert len(nullspace) == 1 and nullspace[0][-1] != 0
    degree = len(columns) - 1
    relation = nullspace[0] / nullspace[0][-1]
    # Verify the polynomial relation on the original 241 coordinates, not only
    # as a rational moment relation.
    common_denominator = sp.ilcm(*(x.q for x in relation))
    coeff_integers = [int(common_denominator * x) for x in relation]
    residual = sum(a * col for a, col in zip(coeff_integers, columns))
    assert not any(residual)
    coefficients = [relation[n] / 80 ** (degree - n) for n in range(degree + 1)]
    denominator = sp.Poly(sum(c * SYMBOL**n for n, c in enumerate(coefficients)), SYMBOL)
    moments = [sp.Rational(columns[n][0], 80**n) for n in range(degree)]
    numerator = sp.Poly(sum(
        SYMBOL**(k - n - 1) * coefficients[k] * moments[n]
        for k in range(1, degree + 1) for n in range(k)
    ), SYMBOL)
    assert sp.gcd(numerator, denominator) == 1
    return numerator, denominator


def certify_spectrum(blocks):
    s = SYMBOL
    by_grade = {}
    for key, block in blocks.items():
        result = point_resolvent(block)
        previous = by_grade.setdefault(key.bit_count(), result)
        assert result == previous
    degrees = {grade: q.degree() for grade, (_, q) in by_grade.items()}
    assert degrees == {0: 1, 2: 6, 4: 4}
    assert sum(comb(5, grade) * d for grade, d in degrees.items()) == 81
    p0, q0 = by_grade[0]
    p2, q2 = by_grade[2]
    p4, q4 = by_grade[4]
    assert p0.as_expr() == 1 and q0.as_expr() == s
    assert sp.gcd(q2, q4) == 1 and q2.as_expr().subs(s, 0) == 0
    assert sp.gcd(q2, q2.diff()) == 1 and sp.gcd(q4, q4.diff()) == 1
    assert sp.factor(5 * p2.as_expr()) == (s-8) * (5*s**4-195*s**3+2518*s**2-12240*s+19200)
    assert sp.factor(5 * q2.as_expr()) == s * (5*s**5-255*s**4+4838*s**3-42048*s**2+164480*s-230400)
    assert sp.expand(5 * p4.as_expr()) == 5*s**3-141*s**2+1176*s-2560
    assert sp.expand(5 * q4.as_expr()) == 5*s**4-181*s**3+2184*s**2-9760*s+12800
    intervals = ((q2, ((3, 4), (5, 6), (10, 11), (13, 14), (17, 18))),
                 (q4, ((2, 3), (5, 6), (13, 14), (14, 15))))
    for polynomial, ranges in intervals:
        for lo, hi in ranges:
            assert polynomial.eval(lo) * polynomial.eval(hi) < 0
    diagonal = (1/s + 10*p2.as_expr()/q2.as_expr() + 5*p4.as_expr()/q4.as_expr()) / 16
    num_point, den_point = sp.cancel(diagonal).as_numer_denom()
    assert sp.Poly(den_point, s).degree() == 10
    assert sp.limit(s * diagonal, s, 0) == sp.Rational(23, 48)
    assert sp.limit(s**2 * (diagonal - 1/s), s, sp.oo) == 5
    assert sp.limit(s**3 * (diagonal - 1/s - 5/s**2), s, sp.oo) == 60
    correction_two = (s-4) * p2.as_expr() - q2.as_expr()
    correction_four = (s-8) * p4.as_expr() - q4.as_expr()
    assert sp.gcd(correction_two, correction_four) == 1
    return by_grade


def main():
    step = native_step()
    powers, coefficients, scale, cross, adjacency = raw_projector(step)
    dipoles = certify_receivers(cross, adjacency)
    blocks = character_blocks(powers, coefficients, scale, cross, dipoles)
    by_grade = certify_spectrum(blocks)
    print("80 endpoint pairs, 48 native dipoles each; 3,840 distinct accepted flag pairs.")
    print("A point followed by P and point agreement: 3/40; by P and any native dipole: 3/40.")
    for grade, (p, q) in by_grade.items():
        print(f"Character grade {grade}. G =", sp.factor(p.as_expr() / q.as_expr()))
        print(" poles =", sp.nroots(q, maxsteps=100))
    print("The 16 agreement points reach 81 dimensions. One point sees 10 distinct poles.")
    print("Zero-pole weight 23/48. The first two joint return probabilities are 1/4 and 3/20.")


if __name__ == "__main__":
    main()

