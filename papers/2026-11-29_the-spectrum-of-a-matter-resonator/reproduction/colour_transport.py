"""Finite SU(3) transport on the eight exchanges of a three-mode system.

Run with Python 3 and NumPy. Angles parameterize actual relative transport;
probabilities and coherent exchange amplitudes are checked separately.
"""
from itertools import permutations

import numpy as np
from numpy.testing import assert_allclose


def generators():
    """Gell-Mann generators t_a with tr(t_a t_b) = delta_ab/2."""
    units = np.eye(9).reshape(3, 3, 3, 3)
    def xy(i, j):
        return ((units[i, j] + units[j, i]) / 2,
                (units[i, j] - units[j, i]) / (2j))
    x12, y12 = xy(0, 1)
    x13, y13 = xy(0, 2)
    x23, y23 = xy(1, 2)
    return np.array((x12, y12, np.diag([1, -1, 0])/2, x13, y13, x23,
                     y23, np.diag([1, 1, -2])/(2*np.sqrt(3))))


def rotation(t, angle):
    eig, vec = np.linalg.eigh(t)
    return (vec * np.exp(1j * angle * eig)) @ vec.conj().T


def adjoint(u, t):
    """Columns are the coordinates of U t_b U^dagger in the same basis."""
    rotated = u @ t @ u.conj().T
    return np.real_if_close(2*np.einsum("aij,bji->ab", t, rotated))


def response(u):
    return (abs(np.trace(u))**2 - 1) / 576


def bracket_data(t):
    f = np.empty((8, 8, 8))
    for a in range(8):
        for b in range(8):
            comm = t[a] @ t[b] - t[b] @ t[a]
            f[a, b] = np.real_if_close(-2j*np.einsum("ij,cji->c", comm, t))
    return f


def check_sixteen_points(t):
    points = [v for v in range(32) if v.bit_count() % 2 == 0]
    location = {v: i for i, v in enumerate(points)}
    generators16 = np.zeros((8, 16, 16), dtype=complex)
    for source, v in enumerate(points):
        for j in range(3):
            cj = j + 2
            if not v & (1 << cj):
                continue
            removed = v ^ (1 << cj)
            remove_sign = (-1)**((v & ((1 << cj) - 1)).bit_count())
            for i in range(3):
                ci = i + 2
                if removed & (1 << ci):
                    continue
                add_sign = (-1)**((removed & ((1 << ci) - 1)).bit_count())
                target = location[removed | (1 << ci)]
                generators16[:, target, source] += remove_sign*add_sign*t[:, i, j]
    # On an even exterior subset S, L has eigenvalue 1 + 5 - 2|S|.
    coherent = np.diag([abs(6-2*v.bit_count())/6 for v in points])
    assert_allclose(coherent @ generators16, generators16/3, atol=1e-14)
    gram = np.einsum("aij,bji->ab", generators16, generators16)
    gram_d = np.einsum("aij,bji->ab", generators16, coherent @ generators16)
    assert_allclose(gram, 2*np.eye(8), atol=1e-14)
    assert_allclose(np.linalg.solve(gram, gram_d)/8, np.eye(8)/24, atol=1e-14)
    assert_allclose(np.linalg.eigvalsh(generators16[2]),
                    [-.5]*4 + [0]*8 + [.5]*4, atol=1e-14)
    word = ((0, .34), (5, -.51), (4, .21))
    u = np.eye(3, dtype=complex)
    carried = np.eye(16, dtype=complex)
    for a, angle in word:
        u = u @ rotation(t[a], angle)
        carried = carried @ rotation(generators16[a], angle)
    moved = carried @ generators16 @ carried.conj().T
    actual = np.linalg.solve(gram, np.einsum("aij,bji->ab", generators16, moved))
    assert_allclose(actual, adjoint(u, t), atol=1e-14)
    print("Sixteen relative points: |L|/6 acts by 1/3 on all eight colour turns;"
          " equal shares give T = I_8/24.")


def check_exchange(t, f):
    eye = np.eye(8)
    assert_allclose(2*np.einsum("aij,bji->ab", t, t), eye, atol=1e-14)
    F = -1j * f
    metric = np.einsum("aij,bji->ab", F, F)
    assert_allclose(metric, 3*eye, atol=1e-14)
    # iF_a is the derivative of Ad_exp(i x t_a).
    for a in range(8):
        for b in range(8):
            comm = F[a] @ F[b] - F[b] @ F[a]
            triple = -1j*np.einsum("ij,cji->c", comm, F) / 576
            assert_allclose(triple, f[a, b]/192, atol=1e-14)
    split = f.reshape(64, 8)/np.sqrt(3)
    assert_allclose(split.T @ split, eye, atol=1e-14)
    record = np.eye(8).reshape(-1)/24
    assert_allclose(record @ record, 1/72)
    assert_allclose(np.linalg.norm((split/24).reshape(-1))**2, 1/72)
    rng = np.random.default_rng(7412)
    for angles in ([np.pi]*3, [np.pi/2]*3, rng.normal(size=3)):
        co = np.cos(np.array(angles)/2)
        si = np.prod(np.sin(np.array(angles)/2))
        for triangle in ((0, 1, 2), (0, 5, 4), (1, 4, 6)):
            x, y, z = [rotation(t[a], v) for a, v in zip(triangle, angles)]
            plus, minus = x @ y @ z, y @ x @ z
            gauge = rotation(t[7], 0.4) @ rotation(t[5], 0.6)
            for u in (plus, minus):
                r = adjoint(u, t)
                assert_allclose(r.T @ r, eye, atol=2e-14)
                assert_allclose(record @ np.kron(r, eye) @ record, response(u),
                                atol=2e-15)
                assert_allclose(response(gauge @ u @ gauge.conj().T),
                                response(u), atol=2e-15)
            if triangle == (0, 1, 2):
                base = 1 + 2*np.prod(co)
                target = [base + 2*si, base - 2*si]
            else:
                base = co[0]*co[1] + co[1]*co[2] + co[2]*co[0]
                target = [base + si, base - si]
            assert_allclose([np.trace(plus), np.trace(minus)], target, atol=2e-14)
    rotations = [rotation(g, np.pi) for g in t[:3]]
    x, y, z = rotations
    assert_allclose(x @ y @ z, np.eye(3), atol=2e-15)
    assert_allclose(y @ x @ z, np.diag([-1, -1, 1]), atol=2e-15)
    assert_allclose([response(x @ y @ z), response(y @ x @ z)], [1/72, 0],
                    atol=1e-15)
    assert_allclose(np.linalg.eigvalsh(F[2]),
                    [-1, -0.5, -0.5, 0, 0, 0.5, 0.5, 1], atol=1e-14)
    print("Pair norm 1/72. Coherent pair Hessian delta_ab/192;"
          " ordered difference f_abc/192.")
    print("f_123 = 1, f_165 = 1/2. Three pi rotations for 123 give 1/72 and 0."
          " Unit-norm conditional return uses the squared normalized response.")


def check_original_planes(t, f):
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    eye2 = np.eye(2)
    gamma = np.array([np.kron(x, eye2), np.kron(y, eye2), np.kron(z, x),
                      np.kron(z, y), np.kron(z, z)])
    def original_turn(i, j, angle):
        v = np.cos(angle/4)*np.eye(4) + np.sin(angle/4)*gamma[i] @ gamma[j]
        return np.real_if_close(np.einsum("aij,bji->ab", gamma,
                                          v @ gamma @ v.conj().T)/4)
    for i, j, a in ((2, 3, 1), (2, 4, 4), (3, 4, 6)):
        block = np.eye(5, dtype=complex)
        block[2:, 2:] = rotation(t[a], .61)
        assert_allclose(original_turn(i, j, .61), block, atol=1e-14)
    A = original_turn(2, 3, np.pi)[2:, 2:]
    B = original_turn(3, 4, np.pi)[2:, 2:]
    C = (A @ B).T
    assert_allclose(A @ B @ C, np.eye(3), atol=1e-14)
    assert_allclose(np.trace(B @ A @ C), 0, atol=1e-14)
    assert_allclose((72*response(B @ A @ C))**2, 1/64)
    x, y, z = (rotation(t[a], np.pi/2) for a in (1, 4, 6))
    assert_allclose(f[1, 4, 6], .5)
    assert_allclose(response(x @ y @ z)-response(y @ x @ z), 1/(192*np.sqrt(2)))
    print("Three original Clifford planes give f_257 = 1/2."
          " Signed-axis exchanges give conditional returns 1 and 1/64.")


def check_independent_legs(t, f):
    eps = np.zeros((3, 3, 3))
    for p in permutations(range(3)):
        inversions = sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        eps[p] = (-1)**inversions / np.sqrt(6)
    joint = np.einsum("ijk,ail,bjm,ckn,lmn->abc", eps, t, t, t, eps,
                      optimize=True)
    traces = np.einsum("aij,bjk,cki->abc", t, t, t)
    assert_allclose(joint, (traces + traces.swapaxes(1, 2))/6, atol=1e-14)
    assert_allclose(np.sum(f*joint), 0, atol=1e-14)
    # An ordered pair commutator can act on general three-triplet states.
    pair = sum(np.kron(g, g) for g in t)
    left, right = np.kron(pair, np.eye(3)), np.kron(np.eye(3), pair)
    odd = 1j*(left @ right - right @ left)
    direct = np.einsum("abc,aij,bkl,cmn->ikmjln", f, t, t, t,
                       optimize=True).reshape(27, 27)
    assert_allclose(odd, direct, atol=1e-14)
    assert_allclose(odd @ eps.reshape(-1), 0, atol=1e-14)
    assert_allclose(np.linalg.eigvalsh(odd),
                    [-np.sqrt(3)/4]*8 + [0]*11 + [np.sqrt(3)/4]*8, atol=1e-14)
    print("Three separate triplet legs in the colour singlet:"
          " antisymmetric simultaneous response = 0.")


def spin_adjacency():
    """Signed adjacency of the five original directions.

    The signed 16-by-16 adjacency acts on even exterior subsets of five
    directions by Clifford multiplication followed by volume identification.
    Its five summands anticommute and its square is 5I.
    """
    points = [v for v in range(32) if v.bit_count() % 2 == 0]
    index = {v: i for i, v in enumerate(points)}
    adjacency = np.zeros((16, 16), dtype=int)
    for v in points:
        for s in range(5):
            y = v ^ (1 << s)
            neighbour = y ^ 31
            swaps = sum((y >> i & 1) * (neighbour >> j & 1)
                        for i in range(5) for j in range(i))
            k = neighbour.bit_count()
            parity = (v & ((1 << s) - 1)).bit_count() + k*(k-1)//2 + swaps
            adjacency[index[neighbour], index[v]] = (-1)**parity
    assert_allclose(adjacency.T, adjacency)
    assert_allclose(adjacency @ adjacency, 5*np.eye(16))
    return adjacency


def check_one_relative_link(t):
    signed = spin_adjacency()
    base = np.kron(signed, np.eye(3))
    i = 0
    j = np.flatnonzero(signed[:, i])[0]
    h1, h2 = slice(3*i, 3*i+3), slice(3*j, 3*j+3)
    u = rotation(t[0], .53) @ rotation(t[5], .73) @ rotation(t[4], -.24)
    carried = base.astype(complex)
    carried[h2, h1] = signed[j, i]*u
    carried[h1, h2] = signed[i, j]*u.conj().T
    for z, beta in [(0.25j, 1/49), (0.25, 1/100)]:
        c = 1/z + 4*z
        assert_allclose(4/(c*c-5)**2, beta)
        k0 = c*np.eye(48) - base
        k = c*np.eye(48) - carried
        brute = np.linalg.det(k) / np.linalg.det(k0)
        finite = np.linalg.det(np.eye(3) - beta*(2*np.eye(3)-u-u.conj().T))
        assert_allclose(brute, finite, rtol=1e-12)
    print("Signed graph determinant for one carried link checked directly:"
          " beta = 1/49 at i/4 and 1/100 at 1/4.")


if __name__ == "__main__":
    basis = generators()
    constants = bracket_data(basis)
    check_sixteen_points(basis)
    check_exchange(basis, constants)
    check_original_planes(basis, constants)
    check_independent_legs(basis, constants)
    check_one_relative_link(basis)

