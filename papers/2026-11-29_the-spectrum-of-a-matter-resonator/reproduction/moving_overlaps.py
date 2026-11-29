"""Exact checks for a pair of massive, unpolarized long-wave Dirac returns.

Run with Python and SymPy. The outputs distinguish each actual two-state
overlap from its normalization by the two returns to the same state.
"""

from itertools import combinations

import sympy as sp


def dirac_generators():
    unit = sp.eye(2)
    x = sp.Matrix([[0, 1], [1, 0]])
    y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    z = sp.diag(1, -1)
    tensor = sp.kronecker_product
    h = tensor(x, unit)
    space = (tensor(z, x), tensor(z, y), -tensor(z, z))
    for first, second in combinations((h,) + space, 2):
        assert first * second + second * first == sp.zeros(4)
    assert all(g == g.H and g * g == sp.eye(4) for g in (h,) + space)
    return h, space


def minkowski(u, v):
    return u[0] * v[0] - u[1:, :].dot(v[1:, :])


def to_rest_chart(chart_velocity, u):
    """Passive Lorentz boost taking chart_velocity to (1, 0, 0, 0)."""
    assert minkowski(chart_velocity, chart_velocity) == 1
    t, b = chart_velocity[0], chart_velocity[1:, :]
    x = u[1:, :]
    spatial = x + b * (b.dot(x) / (1 + t) - u[0])
    return sp.Matrix([t * u[0] - b.dot(x), *spatial])


def density(u, h, space):
    assert u[0] > 0 and minkowski(u, u) == 1
    spatial = sum((g * x for g, x in zip(space, u[1:])), sp.zeros(4))
    projector = (sp.eye(4) + (h + spatial) / u[0]) / 2
    assert projector.H == projector and projector**2 == projector
    assert sp.trace(projector) == 2
    return projector / 2


def dirac_slash(u, gamma):
    return gamma[0] * u[0] - sum((g * x for g, x in zip(gamma[1:], u[1:])), sp.zeros(4))


def check_motion():
    r = sp.Rational
    h, space = dirac_generators()
    gamma = (h, *(h * g for g in space))
    rest = sp.Matrix([1, 0, 0, 0])
    first = sp.Matrix([r(5, 4), r(3, 4), 0, 0])
    second = sp.Matrix([r(13, 12), r(1, 4), r(1, 3), 0])
    oblique = sp.Matrix([r(5, 4), r(9, 20), r(3, 5), 0])
    transfer = sp.Matrix([r(1, 6), r(2, 5), -r(1, 7), r(3, 8)])
    assert dirac_slash(first + transfer, gamma) - dirac_slash(first, gamma) == dirac_slash(transfer, gamma)
    truth = minkowski(first, second)
    assert truth == r(7, 6)
    rho0 = density(rest, h, space)
    for label, chart in (("initial chart", rest), ("oblique common boost", oblique),
                         ("first at rest", first), ("second at rest", second)):
        u, v = (to_rest_chart(chart, w) for w in (first, second))
        a, b = (density(w, h, space) for w in (u, v))
        boost_space = sum((g * x for g, x in zip(space, chart[1:])), sp.zeros(4))
        boost_spinor = sp.eye(4) - boost_space / (1 + chart[0])
        for before, after in ((first, a), (second, b)):
            transported = (boost_spinor * density(before, h, space) * boost_spinor.H).applyfunc(sp.expand)
            assert transported / sp.trace(transported) == after
        raw = sp.expand(sp.trace(a * b))
        self_a, self_b = sp.trace(a**2), sp.trace(b**2)
        assert self_a == self_b == r(1, 2)
        p = raw / sp.sqrt(self_a * self_b)
        mu_a = 4 * sp.trace(a * rho0) - 1
        mu_b = 4 * sp.trace(b * rho0) - 1
        assert mu_a == 1 / u[0] and mu_b == 1 / v[0]
        assert 1 + 2 * (1 - p) / (mu_a * mu_b) == minkowski(u, v) == truth
        # The scalar and four vector components of each positive-energy return.
        for rho, w, mu in ((a, u, mu_a), (b, v, mu_b)):
            assert sp.trace(rho * h) == mu
            current = sp.Matrix([sp.trace(rho), *(sp.expand(sp.trace(rho * g)) for g in space)])
            assert current / mu == w
            residue = rho * h / mu
            rest_equation = (dirac_slash(w, gamma) - sp.eye(4)) * residue
            assert rest_equation.applyfunc(sp.expand) == sp.zeros(4)
            assert sp.Matrix([sp.expand(sp.trace(g * residue)) for g in gamma]) == w
        dirac_a, dirac_b = a * h / mu_a, b * h / mu_b
        assert 4 * sp.expand(sp.trace(dirac_a * dirac_b)) - 1 == truth
        if chart in (first, second):
            assert 1 / (2 * p - 1) == truth
        print(f"{label}: raw={raw}, self-normalized={p}, mu=({mu_a},{mu_b}), relative={truth}")


def check_neutral_step():
    """Gram matrix of the conjugate-oriented charge change for five step maps."""
    charges = (0, 1, *([-sp.Rational(1, 3)] * 3))
    points = [x for x in range(32) if x.bit_count() % 2 == 0]
    index = {x: i for i, x in enumerate(points)}
    charge = sp.diag(*(sum(q for j, q in enumerate(charges) if x & (1 << j)) for x in points))
    changes = []
    for t in range(5):
        step = sp.zeros(16)
        for x in points:
            y = x ^ (31 ^ (1 << t))
            step[index[y], index[x]] = 1
        changes.append(-charge * step - step * charge)
    gram = sp.Matrix(5, 5, lambda i, j: sp.trace(changes[i].H * changes[j]) / 16)
    assert gram == sp.diag(*(q**2 for q in charges))
    assert gram.nullspace() == [sp.eye(5)[:, 0]]
    print(f"neutral-step Gram diagonal: {tuple(gram.diagonal())}")


def check_complete_rate():
    """The internal third amplitude contributes to both norms of a rest doublet."""
    energy, rate = sp.symbols("E N", positive=True)
    axis = sp.Matrix([1, 2, 1])
    ham = 2 * sp.eye(3) + axis * axis.T / 2
    kernel = (energy / rate) * sp.eye(3) - ham
    retained = kernel[:2, :2] - kernel[:2, 2:] * kernel[2:, 2:].inv() * kernel[2:, :2]
    at_pole = {energy: 2, rate: 1}
    norm = retained.diff(energy).subs(at_pole)
    perturbation = retained.diff(rate).subs(at_pole)
    assert retained.subs(at_pole) == sp.zeros(2)
    assert norm == sp.Matrix([[2, 2], [2, 5]]) and norm.is_positive_definite
    assert -norm.inv() * perturbation == 2 * sp.eye(2)
    print(f"rest doublet: whole-state norm={norm.tolist()}, common-rate shifts=(2, 2)")


if __name__ == "__main__":
    check_motion()
    check_neutral_step()
    check_complete_rate()
