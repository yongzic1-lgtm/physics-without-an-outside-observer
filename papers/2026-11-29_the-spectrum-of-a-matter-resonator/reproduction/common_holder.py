"""Exact common-direction identities and three ordered Clifford projections.

Run with Python 3 and NumPy. No fitted constants or experimental inputs.
The walk comparisons below keep the signed reflection, including its return
on the incoming direction. A passive detector factor acts by the identity.
"""

from fractions import Fraction
from itertools import combinations, permutations

import numpy as np


def generators():
    eye = np.eye(2)
    x = np.array([[0, 1], [1, 0]], dtype=complex)
    y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    z = np.diag([1, -1])
    return np.array([np.kron(x, eye), np.kron(y, eye), np.kron(z, x),
                     np.kron(z, y), -np.kron(z, z)])


def alternating_isometry(gamma):
    # The entries of twice the unit symplectic singlet and of sqrt(6)*V
    # are integers. The checks of both defining identities are exact.
    twice_omega = np.zeros(16, dtype=int)
    twice_omega[[3, 6, 9, 12]] = [1, -1, 1, -1]
    for g in gamma:
        np.testing.assert_array_equal(np.kron(g, g) @ twice_omega, twice_omega)
    raw = np.kron(np.eye(4, dtype=int), twice_omega[:, None]).reshape(4, 4, 4, 4)
    alternating = np.zeros_like(raw)
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i] > p[j] for i, j in combinations(range(3), 2))
        alternating += sign * raw.transpose((*p, 3))
    assert np.all(alternating % 2 == 0)
    numerator = alternating.reshape(64, 4) // 2
    np.testing.assert_array_equal(numerator.T @ numerator, 6*np.eye(4))
    return numerator


def check_common_step(gamma, numerator):
    coin5 = 2*np.ones((5, 5), dtype=int) - 5*np.eye(5, dtype=int)
    lifted = [np.kron(np.kron(g, g), g) for g in gamma]
    for g, large in zip(gamma, lifted):
        np.testing.assert_array_equal(large @ numerator, numerator @ g)
    # The block (s,t) is 5*Xi[s,t] times the operator of the ONE question s.
    step5 = np.block([[coin5[s, t]*gamma[s] for t in range(5)] for s in range(5)])
    large_step5 = np.block([[coin5[s, t]*lifted[s] for t in range(5)] for s in range(5)])
    embedding = np.kron(np.eye(5, dtype=int), numerator)
    np.testing.assert_array_equal(large_step5 @ embedding, embedding @ step5)
    # An independent three-way choice is a different physical operation.
    probabilities = [Fraction(9, 25)] + [Fraction(4, 25)]*4
    same = sum(p**3 for p in probabilities)
    assert same == Fraction(197, 3125)
    print("Alternating isometry and common-step intertwiner: exact.")
    print("All three independently chosen directions agree with probability", same)


def check_triangle(gamma, normals):
    projectors = [(np.eye(4) + np.einsum("s,sij->ij", a, gamma))/2 for a in normals]
    p, q, r = [(1 + float(normals[i] @ normals[j]))/2 for i, j in ((0, 1), (1, 2), (2, 0))]
    pa, pb, pc = projectors
    _, vectors = np.linalg.eigh(pa)
    basis = vectors[:, 2:]
    closed = basis.conj().T @ pa @ pc @ pb @ pa @ basis
    np.testing.assert_allclose(closed @ closed - (p+q+r-1)*closed + p*q*r*np.eye(2),
                               0, atol=4e-14)
    np.testing.assert_allclose(np.trace(closed), p+q+r-1, atol=4e-14)
    np.testing.assert_allclose(np.linalg.det(closed), p*q*r, atol=4e-14)
    gram = normals @ normals.T
    np.testing.assert_allclose(np.linalg.det(gram), 4*(4*p*q*r-(p+q+r-1)**2), atol=4e-14)
    return closed


def main():
    gamma = generators()
    numerator = alternating_isometry(gamma)
    check_common_step(gamma, numerator)
    axes = np.eye(5)
    for i, j, k in permutations(range(5), 3):
        closed = check_triangle(gamma, axes[[i, j, k]])
        np.testing.assert_allclose(np.trace(closed), 0.5)
        np.testing.assert_allclose(np.linalg.det(closed), 0.125)
    for signs in ((1, 1, 1), (1, -1, 1)):
        check_triangle(gamma, np.array([s*axes[i] for s, i in zip(signs, (0, 0, 2))]))
    rng = np.random.default_rng(17)
    for _ in range(30):
        normals = rng.normal(size=(3, 5))
        normals /= np.linalg.norm(normals, axis=1)[:, None]
        check_triangle(gamma, normals)
    print("All 60 ordered triples of distinct native axes have roots (1+i)/4 and (1-i)/4.")
    print("Trace, determinant and compatibility hold also for repeated, opposite and oblique questions.")


if __name__ == "__main__":
    main()
