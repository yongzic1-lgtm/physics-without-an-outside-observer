"""Recover the sixteen-point Laplacian from the relative phase of two Grover walks.

Python 3 and NumPy. A pair vector is an 80-by-80 matrix; X acts as M -> U M U^T.
No 6400-by-6400 matrix, continuum kernel, or assumed point Hamiltonian is used.
"""
from collections import Counter

import numpy as np
from numpy.testing import assert_allclose


def original_steps():
    points = [x for x in range(32) if x.bit_count() % 2 == 0]
    idx = {x: i for i, x in enumerate(points)}
    line = np.zeros((5, 16, 16), dtype=int)
    for j in range(5):
        for x in points:
            y = x ^ (1 << j)
            neighbour = 31 ^ y
            k = neighbour.bit_count()
            swaps = sum((y >> a & 1)*(neighbour >> b & 1)
                        for a in range(5) for b in range(a))
            exponent = (x & ((1 << j)-1)).bit_count() + k*(k-1)//2 + swaps
            line[j, idx[neighbour], idx[x]] = (-1)**exponent
    V = np.kron(np.eye(16), np.ones((5, 1))/np.sqrt(5))
    R = np.zeros((80, 80))
    for j in range(5):
        R[j::5, j::5] = line[j]
    U = R @ (2*V @ V.T - np.eye(80))
    signed = np.sum(line, axis=0)
    assert_allclose(V.T @ R @ V, signed/5, atol=1e-14)
    assert_allclose(signed @ signed, 5*np.eye(16))
    assert_allclose(U.T @ U, np.eye(80), atol=1e-14)
    return U, V, np.sum(abs(line), axis=0), idx


def check_phases(U, p):
    roots = [sign*p**k for k in (0, -1, 1) for sign in (-1, 1)]
    original = np.linalg.eigvals(U)
    nearest = lambda z, table: min(range(len(table)), key=lambda i: abs(z-table[i]))
    assert_allclose([roots[nearest(v, roots)] for v in original], original, atol=2e-14)
    assert [sum(nearest(v, roots) == i for v in original)
            for i in range(6)] == [24, 24, 8, 8, 8, 8]
    table = [sign*p**k for k in (0, -1, 1, -2, 2) for sign in (-1, 1)]
    actual = np.outer(original, original.conj()).ravel()
    counts = Counter(nearest(v, table) for v in actual)
    assert [counts[i] for i in range(10)] == [1408]*2+[768]*4+[128]*4
    print("Pair phases eta exp(i k theta), eta = +/-1, cos(theta) = 1/sqrt(5).")
    print("Multiplicity of each phase: |k|=0: 1408; |k|=1: 768; |k|=2: 128.")


def main():
    U, V, A, idx = original_steps()
    eye = np.eye(16)
    d = np.einsum("ix,jx->xij", V, V)
    theta = np.arccos(1/np.sqrt(5))
    check_phases(U, np.exp(1j*theta))
    X = lambda m: U @ m @ U.T
    Y = lambda m: (X(m) + U.T @ m @ U)/2
    def quadratic(m, shift):
        return Y(Y(m))-shift*m
    def pminus(m, from_points=False):
        v = quadratic(m, 9/25)
        if from_points:
            return (25/32)*(v-Y(v))
        v = quadratic(v, 1/5)
        return (125/128)*(v-Y(v))
    rng = np.random.default_rng(72153)
    general = rng.normal(size=(80, 80))
    filtered = pminus(general)
    assert_allclose(X(filtered), -filtered, atol=1e-13)
    assert_allclose(pminus(filtered), filtered, atol=1e-13)
    returned = pminus(d)
    assert_allclose(returned, pminus(d, from_points=True), atol=3e-15)
    assert_allclose(X(returned), -returned, atol=3e-15)
    compress = lambda m: np.einsum("xij,yij->xy", d, m)
    gram = compress(returned)
    L = 5*eye-A
    assert_allclose(20*gram, L, atol=2e-14)
    assert_allclose(gram, eye/4-5*compress(X(d))/4, atol=2e-15)
    qplus = (25/32)*(quadratic(d, 9/25)+Y(quadratic(d, 9/25)))
    assert_allclose(compress(qplus), (eye+A/5)/4, atol=3e-15)
    m = d
    for n in range(12):
        vector = eye if n % 2 == 0 else A/5
        assert_allclose(compress(m), np.cos(n*theta)**2*vector, atol=3e-14)
        m = X(m)
    dipole = eye[:, idx[3]]-eye[:, idx[0]]
    assert_allclose(np.diag(gram), .25, atol=3e-15)
    assert_allclose(dipole @ gram @ dipole/2, .25, atol=3e-15)
    for s in (-1, -.000042, .21, 6, 9):
        exact = 1.5/(4-s)+.5/(8-s)
        got = dipole @ np.linalg.solve(20*gram-s*eye, dipole)
        assert_allclose(got, exact, rtol=2e-13)
    assert_allclose(np.linalg.eigvalsh(gram), [0]+[.2]*10+[.4]*5, atol=1e-14)
    print("D^* P_pi D = L/20; native Gram eigenvalues 0 x1, 1/5 x10, 2/5 x5.")
    print("Every point and every normalized difference of non-neighbours has"
          " relative pi probability 1/4.")
    print("H(s) = (3/2)/(4-s) + (1/2)/(8-s); no source block used.")


if __name__ == "__main__":
    main()

