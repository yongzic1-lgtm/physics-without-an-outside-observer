"""Direct checks on finite native colour comparisons, independently of energy data."""
from itertools import permutations, product

import sympy as sp


eye = sp.eye(3)
c = 2 * sp.ones(3) / 3 - eye
q12 = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
q23 = sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
phase = sp.diag(sp.I, -sp.I, 1)
rot = sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5), 0],
                 [sp.Rational(4, 5), sp.Rational(3, 5), 0], [0, 0, 1]])
choices = [eye, c, q12 * q23, q12 * phase * rot, rot * phase * c]


def parity(p):
    return (-1) ** sum(p[a] > p[b] for a in range(3) for b in range(a+1, 3))


perms = [(p, parity(p)) for p in permutations(range(3))]


def epsilon_amplitude(u, v, w):
    # Direct normalized bra/ket contraction in the 27-dimensional space.
    return sp.simplify(sum(i * j * u[p[0], r[0]] * v[p[1], r[1]] * w[p[2], r[2]]
                           for p, i in perms for r, j in perms) / 6)


def three_formula(u, v, w):
    a, b = w.H * u, w.H * v
    return sp.simplify((a.trace() * b.trace() - (a*b).trace()) / 6)


def adjoint_character(u):
    # Hilbert-Schmidt trace on six normalized matrix units and two traceless diagonals.
    e = []
    for i in range(3):
        for j in range(3):
            if i != j:
                a = sp.zeros(3)
                a[i, j] = 1
                e.append(a)
    e.extend([sp.diag(1, -1, 0) / sp.sqrt(2), sp.diag(1, 1, -2) / sp.sqrt(6)])
    return sp.simplify(sum((a.H*u*a*u.H).trace() for a in e))


def meson_amplitude(u, v):
    # Direct dual-colour singlet contraction on two individually carried rotations.
    return sp.simplify(sum(u[i, j]*sp.conjugate(v[i, j]) for i in range(3) for j in range(3))/3)


for u in choices:
    assert u.H * u == eye and sp.simplify(u.det()) == 1
for u, v, w in product(choices, repeat=3):
    assert sp.simplify(epsilon_amplitude(u, v, w) - three_formula(u, v, w)) == 0
    assert sp.simplify(epsilon_amplitude(u, v, v) - meson_amplitude(u, v)) == 0
for u, v in product(choices, repeat=2):
    matter_p = sp.simplify(abs(meson_amplitude(u, v))**2)
    char = adjoint_character(v.H * u)
    assert sp.simplify(char - (9*matter_p - 1)) == 0
    assert sp.simplify(char/576 / sp.Rational(1, 72) - (9*matter_p-1)/8) == 0

for u in choices:
    matter_p = sp.simplify(abs(epsilon_amplitude(u, eye, eye))**2)
    print('trace', u.trace(), 'matter return', matter_p, 'colour-field return', sp.simplify((adjoint_character(u)/8)**2))
print('125 three-body comparisons and 25 independent adjoint contractions verified.')
