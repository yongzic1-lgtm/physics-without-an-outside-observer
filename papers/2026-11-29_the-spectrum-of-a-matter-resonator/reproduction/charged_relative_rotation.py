"""The charged return as a relative rotation, checked with four Clifford amplitudes.

Run python -I -B charged_relative_rotation.py with SymPy and mpmath.
The signed Bell convention is |S>=(gamma_S tensor I) Omega, with ordered
products. The actual turn e, the point o, and the flip along h are distinct.
"""

from itertools import combinations, permutations

import mpmath as mp
import sympy as sp


def generators():
    x = sp.Matrix([[0, 1], [1, 0]])
    y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    z = sp.diag(1, -1)
    tensor = sp.kronecker_product
    return (tensor(x, sp.eye(2)), tensor(y, sp.eye(2)), tensor(z, x),
            tensor(z, y), -tensor(z, z))


def ordered_product(mask, order, gamma):
    product = sp.eye(4)
    for line in order:
        if mask & (1 << line):
            product = product * gamma[line]
    return product


def canonical_coefficients(points, face, color, b):
    coefficients = {x: 0 for x in points}
    coefficients[0], coefficients[face] = b, -b
    for c, d in combinations(color, 2):
        point = (1 << c) | (1 << d)
        coefficients[point], coefficients[point ^ face] = -1, 1
    return sp.Matrix([coefficients[x] for x in points])


def correlations(operator, gamma, norm):
    return sp.Matrix(5, 5, lambda i, j: sp.cancel(sp.expand(
        sp.trace(operator.H * gamma[i] * operator * gamma[j])) / (4 * norm)))


def check_rotation():
    b = sp.symbols("B", real=True, positive=True)
    h, k = 0, 1
    color = (2, 3, 4)
    directions = range(5)
    points = [x for x in range(32) if x.bit_count() % 2 == 0]
    face = (1 << h) | (1 << k)
    flips = [31 ^ (1 << t) for t in directions]
    agreement, source_turn = 0, (0, k, h)
    assert flips[h] != agreement and source_turn[0] == agreement
    eye = sp.eye(16)
    source = eye[:, points.index(face)] - eye[:, points.index(agreement)]
    adjacency = sp.Matrix(16, 16, lambda i, j: int((points[i] ^ points[j]) in flips))
    laplacian = 5 * eye - adjacency
    coeffs = canonical_coefficients(points, face, color, b)
    # B=7-s. The point column of the standing equation is -(a^3)e b_F.
    s = 7 - b
    den = (4 - s) * (8 - s)
    assert ((laplacian - s * eye) * coeffs + den * source).applyfunc(sp.expand) == sp.zeros(16, 1)
    norm = 2 * (b**2 + 3)
    assert coeffs.dot(coeffs) == norm and sum(coeffs) == 0

    gamma = generators()
    pairing = gamma[1] * gamma[3]
    assert pairing.T == -pairing and pairing * pairing.H == sp.eye(4)
    omega = sp.Matrix([pairing[i, j] / 2 for i in range(4) for j in range(4)])
    basis = []
    for p in points:
        product = ordered_product(p, directions, gamma)
        state = sp.kronecker_product(product, sp.eye(4)) * omega
        for t in directions:
            sign = -1 if p & (1 << t) else 1
            assert sp.kronecker_product(gamma[t], gamma[t]) * state == sign * state
        basis.append(state)
    bell = sp.Matrix.hstack(*basis)
    assert bell.H * bell == eye

    j = gamma[h] * gamma[k]
    color_bivector = sum((gamma[i] * gamma[l] for i, l in combinations(color, 2)), sp.zeros(4))
    assert j**2 == -sp.eye(4) and color_bivector**2 == -3 * sp.eye(4)
    assert j * color_bivector == color_bivector * j
    operator = (sp.eye(4) - j) * (b * sp.eye(4) - color_bivector)
    wave = bell * coeffs
    assert (wave - sp.kronecker_product(operator, sp.eye(4)) * omega).applyfunc(sp.expand) == sp.zeros(16, 1)
    assert (operator.H * operator - norm * sp.eye(4)).applyfunc(sp.expand) == sp.zeros(4)
    amplitudes = wave.reshape(4, 4)
    for reduced in (amplitudes * amplitudes.H, amplitudes.H * amplitudes):
        assert (reduced - (norm / 4) * sp.eye(4)).applyfunc(sp.expand) == sp.zeros(4)

    r = correlations(operator, gamma, norm)
    assert r[:2, :2] == sp.Matrix([[0, -1], [1, 0]])
    assert r[:2, 2:] == sp.zeros(2, 3) and r[2:, :2] == sp.zeros(3, 2)
    assert (r.T * r - sp.eye(5)).applyfunc(sp.factor) == sp.zeros(5)
    for t in color:
        assert sp.factor((1 - r[t, t]) / 2) == 2 / (b**2 + 3)
    for i, l in combinations(color, 2):
        assert sp.factor(r[l, i] - r[i, l]) == 4 * b / (b**2 + 3)
    assert sp.factor((sp.trace(r[2:, 2:]) - 1) / 2) == (b**2 - 3) / (b**2 + 3)
    # For a common question n, the mismatch is n.T M n. Its eigenspaces
    # are an invariant line, a doublet rotating in C, and the h,k plane.
    mismatch = (sp.eye(5) - (r + r.T) / 2) / 2
    axis = sp.Matrix([1, -1, 1])
    expected = sp.diag(sp.eye(2) / 2, (3 * sp.eye(3) - axis * axis.T) / (b**2 + 3))
    assert (mismatch - expected).applyfunc(sp.factor) == sp.zeros(5)

    # A passive reordering signs both the Clifford monomial and its coefficient.
    symbolic_operator = sp.zeros(4)
    for p, coefficient in zip(points, coeffs):
        symbolic_operator += coefficient * ordered_product(p, directions, gamma)
    for ordered_color in permutations(color):
        new_order = (h, k, *ordered_color)
        reconstructed = sp.zeros(4)
        for p, coefficient in zip(points, coeffs):
            old = ordered_product(p, directions, gamma)
            new = ordered_product(p, new_order, gamma)
            basis_sign = sp.trace(old.H * new) / 4
            reconstructed += coefficient * basis_sign * new
        assert reconstructed == symbolic_operator

    # Rational motion of the complete carried frame mixing h with one color.
    rotor = (3 * sp.eye(4) + 4 * gamma[h] * gamma[color[0]]) / 5
    assert rotor.H * rotor == sp.eye(4)
    rotated_gamma = [rotor * g * rotor.H for g in gamma]
    assert correlations(rotor * operator * rotor.H, rotated_gamma, norm) == r
    return r


def root_values():
    mp.mp.dps = 55
    a = mp.mpf(5) / 38

    def green(s):
        return mp.mpf(3) / (2 * (4 - s)) + mp.mpf(1) / (2 * (8 - s))

    s = mp.findroot(lambda z: z + a**5 + a**6 * green(z), 0)
    source_probability = 1 / (1 + a**6 * mp.diff(green, s))
    b = 7 - s
    point_mismatch = 2 / (b*b + 3)
    h_mismatch = (1 - source_probability) / 2
    c_mismatch = (1 - source_probability) * point_mismatch
    restored_s = 7 - mp.sqrt(4 * h_mismatch / c_mismatch - 3)
    restored_a6 = ((4 - restored_s) * (8 - restored_s))**2 * c_mismatch / (4 * (1 - 2 * h_mismatch))
    assert mp.almosteq(s, restored_s) and mp.almosteq(a**6, restored_a6)
    print("pole displacement:", mp.nstr(s, 25))
    print("source-end pole weight:", mp.nstr(source_probability, 24))
    print("opposite answers, point branch:", mp.nstr(point_mismatch, 24))
    print("opposite answers, full h and c:", mp.nstr(h_mismatch, 20), mp.nstr(c_mismatch, 20))
    print("relative color angle (radians):", mp.nstr(2 * mp.atan(mp.sqrt(3) / b), 22))


if __name__ == "__main__":
    check_rotation()
    root_values()
