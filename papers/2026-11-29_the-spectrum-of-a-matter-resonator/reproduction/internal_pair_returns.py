"""Exact charge, spin and vertical half-return spectra; no measured inputs.

Uses unnormalised symmetric monomials. Transposed adjoints are evaluated as
separate lifted one-particle operators in this nonorthonormal basis.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement

import numpy as np
from scipy import sparse as sp


def zero(matrix):
    matrix = matrix.tocsr()
    matrix.eliminate_zeros()
    assert matrix.nnz == 0


def restrict(matrix, subset):
    return matrix.tocsr()[subset, :][:, subset]


def signed_image(matrix):
    # Clifford bivectors are either purely imaginary or purely real.
    if np.all(matrix.imag == 0):
        return 1, matrix.real.astype(np.int64)
    assert np.all(matrix.real == 0)
    return -1, matrix.imag.astype(np.int64)


def enumerate_states(families, symmetric):
    from itertools import product
    values = range(4 * families)
    return tuple(combinations_with_replacement(values, 3) if symmetric else product(values, repeat=3))


def lift(matrix, states, symmetric=True):
    lookup = {word: i for i, word in enumerate(states)}
    rows, cols, data = [], [], []
    for k, word in enumerate(states):
        for slot, value in enumerate(word):
            for out in np.flatnonzero(matrix[:, value]):
                w = list(word)
                w[slot] = int(out)
                candidate = tuple(sorted(w)) if symmetric else tuple(w)
                rows.append(lookup[candidate]); cols.append(k); data.append(matrix[out, value])
    shape = len(states), len(states)
    return sp.csr_matrix((np.array(data, dtype=np.int64), (rows, cols)), shape=shape)


def trace(matrix):
    return int(matrix.diagonal().sum())


def four_times_pair_sum(pair_form, states, symmetric):
    # For a normalized two-end state vec(W)/2 each summand is four times its projector.
    lookup = {word:i for i,word in enumerate(states)}
    outs = np.argwhere(pair_form != 0)
    rows, cols, data = [], [], []
    for k, word in enumerate(states):
        for p, q in combinations(range(3), 2):
            family_p, a = divmod(word[p], 4)
            family_q, b = divmod(word[q], 4)
            if pair_form[a,b] == 0:
                continue
            for c,d in outs:
                w = list(word)
                w[p], w[q] = 4*family_p + int(c), 4*family_q + int(d)
                result = tuple(sorted(w)) if symmetric else tuple(w)
                rows.append(lookup[result]); cols.append(k)
                data.append(pair_form[a,b]*pair_form[c,d])
    return sp.csr_matrix((np.array(data,dtype=np.int64),(rows,cols)),shape=(len(states),len(states)))


def positive_multiplicities(matrix, first, second, eye):
    zero(matrix @ (matrix-first*eye) @ (matrix-second*eye))
    n2 = (trace(matrix @ matrix)-first*trace(matrix))//(second*(second-first))
    n1 = (trace(matrix)-second*n2)//first
    return n1,n2


def spectra(families, symmetric):
    eye2 = np.eye(2, dtype=int)
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    gamma = [np.kron(z, eye2), np.kron(x, eye2), np.kron(y, x), np.kron(y, y), -np.kron(y, z)]
    assert np.array_equal(np.linalg.multi_dot(gamma), np.eye(4))
    states = enumerate_states(families, symmetric)
    eye = sp.eye(len(states), dtype=np.int64, format='csr')
    eight_defects = {}
    for a, b in combinations(range(5), 2):
        sign, unit = signed_image(gamma[a] @ gamma[b])
        total = lift(np.kron(np.eye(families, dtype=int), unit), states, symmetric)
        defect = -eye - sign * (total @ total)
        zero(defect @ (defect - 8 * eye))
        eight_defects[a,b] = defect
    full = sum(eight_defects.values())
    zero(full @ (full - 20*eye) @ (full - 32*eye))
    tr1, tr2 = trace(full), trace(full @ full)
    n32 = (tr2 - 20*tr1) // (32*(32-20))
    n20 = (tr1 - 32*n32) // 20
    n0 = len(states) - n20 - n32
    print('families', families, 'symmetric', symmetric, 'all ten 2*sum(P):', {0:n0,5:n20,8:n32})
    eps = np.array([[0,1],[-1,0]], dtype=int)
    symplectic = np.kron(eye2, eps)
    double_singlet = np.kron(eps,eps)
    for g in gamma:
        assert np.array_equal(g @ symplectic @ g.T, symplectic)
    omega = four_times_pair_sum(symplectic, states, symmetric)
    rr = four_times_pair_sum(double_singlet, states, symmetric)
    om_counts = positive_multiplicities(omega, 2, 5, eye)
    rr_counts = positive_multiplicities(rr, 3, 6, eye)
    zero(64*(7*omega - omega@omega) - (full-20*eye)@(full-32*eye))
    print('mean of all relative pairs, E_Omega multiplicities (1/6,5/12)',om_counts,
          'role & spin singlet (1/4,1/2)',rr_counts)
    if symmetric and families==3:
        assert om_counts==(4,32) and rr_counts==(32,40)
    if not symmetric:
        assert (n0,n20,n32) == (12,32,20)
        return

    complement = sum(eight_defects[a,b] for a,b in combinations((2,3,4),2))
    zero(complement @ (complement - 12*eye))
    plane = eight_defects[0,1]
    zero(complement @ plane - plane @ complement)
    one_family_eye = np.eye(families,dtype=np.int64)
    bare = np.kron(one_family_eye, np.kron(np.array([[0,0],[1,0]], dtype=int), eye2))
    lower = lift(bare, states)
    raise_ = lift(bare.T, states)
    intensity = raise_ @ lower
    zero(rr @ plane - plane @ rr)
    zero(rr @ complement - complement @ rr)
    zero(rr @ intensity - intensity @ rr)
    charges = np.array([sum(v % 4 < 2 for v in w)-1 for w in states])
    dims = []
    all_intensities = Counter()
    for q in (-1,0,1,2):
        ids = np.flatnonzero(charges == q)
        block_eye = sp.eye(len(ids), dtype=np.int64, format='csr')
        bad = restrict(plane, ids)
        spin = restrict(complement, ids)
        response = restrict(intensity, ids)
        c = 2 if q in (-1,2) else 6
        zero(bad @ (bad - c*block_eye))
        # c times the fixed-charge closing projector, 12 times spin-3/2.
        closed = c*block_eye - bad
        n_closed = trace(closed)//c
        spin32 = trace(closed @ spin)//(c*12)
        spin12 = n_closed-spin32
        dims.append(n_closed)
        expected_closed = 1 if q==1 else 0
        response_large = (q+1)*(3-q)
        zero(response @ bad - response_large * bad)
        zero(response @ closed - expected_closed * closed)
        all_intensities[response_large] += len(ids)-n_closed
        all_intensities[expected_closed] += n_closed
        print('charge', q, 'charge-space dimension',len(ids),'closed',n_closed,
              'spin 1/2,3/2 multiplets', (spin12//2, spin32//4))
    print('transition eigenvalue multiplicities', sorted(all_intensities.items()))
    if families == 1:
        assert (n0,n20,n32) == (0,0,20) and dims == [0,2,2,0]
    else:
        assert (n0,n20,n32) == (36,128,200) and dims == [0,70,70,0]
        assert dict(all_intensities) == {0:126,1:70,3:112,4:56}


def native_reflection():
    points = [x for x in range(32) if x.bit_count()%2 == 0]
    pos = {x: i for i,x in enumerate(points)}
    laplacian = 5 * np.eye(16, dtype=np.int64)
    for i, x in enumerate(points):
        for j in range(5):
            laplacian[i, pos[x^(31^(1<<j))]] = -1
    eye = np.eye(16, dtype=np.int64)
    # Eight times the involution 2 * stationary projector - I.
    f8 = (laplacian-4*eye) @ (laplacian-8*eye) - 16*eye
    assert np.all(f8 % 2 == 0)
    f8 = f8 // 2
    assert np.array_equal(f8, np.ones_like(eye) - 8*eye)
    assert np.array_equal(f8 @ f8, 64*eye)
    count = Counter(x.bit_count() for x in points)
    pair_probability = Fraction(4 * count[0] * count[2], len(points)**2)
    print('own relative point, ten-shell transition, triple copies', pair_probability, pair_probability**3)
    assert pair_probability == Fraction(5,32)


def pair_spectrum():
    eye = sp.eye(12, dtype=np.int64, format='csr')
    step = sp.csr_matrix(np.kron(np.eye(3, dtype=int),
                  np.kron(np.array([[0,0],[1,0]],dtype=int),np.eye(2,dtype=int))))
    lower = sp.kron(step,eye)-sp.kron(eye,step.T)
    power = lower.T @ lower
    whole = sp.eye(144, dtype=np.int64, format='csr')
    zero(power @ (power - 2*whole))
    assert trace(power)//2 == 72
    print('end plus conjugate: T-adjoint T multiplicities {0:72,2:72}')


def one_triple_swap():
    ep = np.array([[0,1],[-1,0]],dtype=np.int64)
    for form in (np.kron(ep,ep),np.kron(np.eye(2,dtype=int),ep)):
        mat = np.outer(form.ravel(), form.ravel())
        effect4 = np.kron(mat,np.eye(4, dtype=int))
        rho = np.kron(mat,np.diag([1,1,0,0]))
        transformed = rho.reshape(4,4,4,4,4,4).transpose((0,2,1,3,5,4)).reshape(64,64)
        p = Fraction(int(np.trace(effect4@rho)),4*int(np.trace(rho)))
        r = Fraction(int(np.trace(effect4@transformed)),4*int(np.trace(rho)))
        assert (p,r)==(1,Fraction(1,16))
    print('original pair found after triple return without, with internal swap',p,r)


if __name__ == '__main__':
    spectra(1, False)
    spectra(1, True)
    spectra(3, True)
    pair_spectrum()
    one_triple_swap()
    native_reflection()
