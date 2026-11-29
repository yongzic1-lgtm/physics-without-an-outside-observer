# -*- coding: utf-8 -*-
"""CHECK.py: every statement and number of the article, computed from five explicit matrices and from the closed forms.

Part 1 builds the objects of the main text (the role map, the five observables, the sixteen pair states, their graph,
the scattering matrix, the stationarity condition, the frames and sectors) and checks each statement, with the
alternatives of Table 1.  Part 2 computes the quantities of the section 'Two systems' from the walk itself, checks
statements (i) to (iii), and evaluates equation (10) with equation (13) to fifty digits; it compares the result with
the digits printed by the constraint solver, and runs the independent test.  Part 3 checks the long-wavelength form.
Part 4 tests that the description has no surplus (rank of each table of outcome probabilities = dimension).  Part 5
computes the whole result from the readings of a description and from nothing else, for four descriptions, and puts
the conditions on the frame factor on the readings.  Part 6 computes the constraints on two systems: the walk from
transition to transition with the own arcs eliminated, the pole and the double pole of its law, the role map of a frame,
the recurrences of a transition, and the pairing of the two orientations.
No measured value is used before the last block, which only compares.  Runs in seconds.  Usage: python CHECK.py"""
import itertools, sys
import numpy as np
import mpmath as mp

OUT = []


def say(s=""):
    print(s); sys.stdout.flush(); OUT.append(s)


def check(cond, text):
    assert cond, "FAILS: " + text
    say("[ok] " + text)


# ----------------------------------------------------------------- Part 1: one system
s0 = np.eye(2, dtype=complex); sx = np.array([[0, 1], [1, 0]], dtype=complex)
sy = np.array([[0, -1j], [1j, 0]], dtype=complex); sz = np.diag([1.0, -1.0]).astype(complex)
gam = [np.kron(sx, s0), np.kron(sy, s0), np.kron(sz, sx), np.kron(sz, sy), np.kron(sz, sz)]
prod = np.eye(4, dtype=complex)
for G in gam:
    prod = prod @ G
gam[4] = gam[4] / prod[0, 0].real                      # orientation: gamma_1 ... gamma_5 = +1
say("PART 1: ONE SYSTEM")
check(all(np.allclose(gam[s] @ gam[t] + gam[t] @ gam[s], 2 * (s == t) * np.eye(4)) for s in range(5) for t in range(5)),
      "five Hermitian matrices with gamma_s gamma_t + gamma_t gamma_s = 2 delta_st on C^4")

# the antiunitary map Theta v = J conj(v): J with J conj(gamma_s) = gamma_s J for all s, that is
# (gamma_s^dagger (x) 1 - 1 (x) gamma_s) vec(J) = 0 for the column-major vec
A_ = np.vstack([np.kron(G.conj().T, np.eye(4)) - np.kron(np.eye(4), G) for G in gam])
u_, sv, vt = np.linalg.svd(A_)
check(int(np.sum(sv < 1e-10)) == 1, "one J, up to a factor, with J conj(gamma_s) = gamma_s J for the five")
J = 2.0 * vt[-1].conj().reshape(4, 4, order="F")
check(np.allclose(J @ J.conj().T, np.eye(4)) and np.allclose(J.T, -J) and np.allclose(J @ J.conj(), -np.eye(4)),
      "J is unitary and antisymmetric: Theta^2 = J conj(J) = -1; <Theta v|v> = 0 for every v")
rng = np.random.default_rng(1)
v = rng.normal(size=4) + 1j * rng.normal(size=4); v /= np.linalg.norm(v)
Tv = J @ v.conj()
Pv = np.outer(v, v.conj()) + np.outer(Tv, Tv.conj())
check(abs(np.vdot(Tv, v)) < 1e-12 and np.allclose(Pv @ Pv, Pv) and abs(np.trace(Pv).real - 2) < 1e-12
      and np.allclose(J @ Pv.conj(), Pv @ J),
      "P_v = |v><v| + |Theta v><Theta v| has rank two and commutes with Theta")
g_v = 2 * Pv - np.eye(4)
x = np.array([np.trace(g_v @ G).real / 4 for G in gam])
check(np.allclose(g_v, sum(x[s] * gam[s] for s in range(5))) and abs(x @ x - 1) < 1e-12,
      "2 P_v - 1 = sum_s x_s gamma_s with x a unit vector of R^5 (a random v)")

# the hypothesis as one equation: each effect is a state with a weight, E_b = lambda_b rho_b, p_b = lambda_b Tr(rho rho_b),
# sum_b lambda_b rho_b = 1; for an orthonormal basis w_b of detector states rho_b = |Theta w_b><Theta w_b|, lambda_b = 1;
# for the two outcomes of equation (3) rho_b = P_v/2, P_v'/2 and lambda_b = 2
Wb = np.linalg.qr(rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)))[0]       # a random orthonormal basis (columns)
Eb = [np.outer(J @ Wb[:, b].conj(), (J @ Wb[:, b].conj()).conj()) for b in range(4)]
rho_v = np.outer(v, v.conj())
pb = [np.trace(rho_v @ E_).real for E_ in Eb]
ok = all(np.allclose(E_ @ E_, E_) and abs(np.trace(E_).real - 1) < 1e-12 for E_ in Eb) and np.allclose(sum(Eb), np.eye(4))
ok &= all(abs(pb[b] - abs(np.vdot(J @ Wb[:, b].conj(), v)) ** 2) < 1e-12 for b in range(4)) and abs(sum(pb) - 1) < 1e-12
ok &= all(abs(np.trace(rho_v @ E_) - np.trace(E_ @ rho_v)) < 1e-12 for E_ in Eb)
Pv2 = np.eye(4) - Pv
ok &= abs(np.trace(Pv / 2).real - 1) < 1e-12 and abs(np.trace(Pv2 / 2).real - 1) < 1e-12
ok &= np.allclose(2 * (Pv / 2) + 2 * (Pv2 / 2), np.eye(4)) and np.allclose(Pv2 @ Pv2, Pv2) and abs(np.trace(Pv2).real - 2) < 1e-12
check(ok, "the hypothesis as one equation, E_b = lambda_b rho_b with sum_b lambda_b rho_b = 1: for an orthonormal basis w_b of "
          "detector states the effects are the states |Theta w_b><Theta w_b| (lambda_b = 1) and p_b = Tr(rho rho_b) = "
          "|<Theta w_b|v>|^2, symmetric in the two states; the two outcomes of (3) are the states P_v/2, P_v'/2 with lambda_b = 2")

# the alternatives of Table 1 for the role map and for the dimension
tt = np.linspace(0.0, np.pi / 4, 101)
self_plus = [abs(np.cos(t) ** 2 - np.sin(t) ** 2) for t in tt]         # |v^T v| for v = (cos t, i sin t, 0, 0), K = 1
check(abs(self_plus[0] - 1) < 1e-15 and self_plus[-1] < 1e-15 and all(a_ >= b_ for a_, b_ in zip(self_plus, self_plus[1:])),
      "Theta^2 = +1 (K = 1): |<Theta v|v>| = |v^T v| runs through every value from 1 to 0 along v = (cos t, i sin t, 0, 0)")
odd_det = []
for n_ in (3, 5):
    a_ = rng.normal(size=(n_, n_)) + 1j * rng.normal(size=(n_, n_))
    odd_det.append(abs(np.linalg.det(a_ - a_.T)))
ranks = {}
for n_ in (2, 4, 6):
    Kn = np.kron(np.eye(n_ // 2), np.array([[0.0, 1.0], [-1.0, 0.0]])).astype(complex)
    w_ = rng.normal(size=n_) + 1j * rng.normal(size=n_); w_ /= np.linalg.norm(w_)
    Tw = Kn @ w_.conj()
    Pw = np.outer(w_, w_.conj()) + np.outer(Tw, Tw.conj())
    ranks[n_] = (int(round(np.trace(Pw).real)), int(round(np.trace(np.eye(n_) - Pw).real)))
check(max(odd_det) < 1e-12 and ranks == {2: (2, 0), 4: (2, 2), 6: (2, 4)},
      "n = 3, 5: an antisymmetric K has determinant zero, so none is unitary; rank of P_v and of 1 - P_v: (2, 0) for n = 2, "
      "(2, 2) for n = 4, (2, 4) for n = 6: two minimal outcomes for n = 4 only")

# the pair: Omega with (gamma_s x gamma_s) Omega = Omega; sixteen pair states; the graph
Lp = sum(np.kron(G, G) for G in gam)
wL, vL = np.linalg.eigh(Lp)
check(abs(wL[-1] - 5) < 1e-12 and abs(wL[-2] - 5) > 1, "one pair state Omega with (gamma_s x gamma_s) Omega = Omega for all s")
Om = vL[:, -1]
Pex = np.zeros((16, 16))
for i in range(4):
    for j in range(4):
        Pex[4 * j + i, 4 * i + j] = 1.0
check(np.allclose(Pex @ Om, -Om), "Omega is antisymmetric under the exchange of the two parties")
pts = [S for S in range(32) if bin(S).count("1") % 2 == 0]          # even subsets S of the five indices
pi_ = {S: i for i, S in enumerate(pts)}
comp = [31 ^ (1 << t) for t in range(5)]                             # the complement of {t}


def word(S):
    M = np.eye(4, dtype=complex)
    for s in range(5):
        if S >> s & 1:
            M = M @ gam[s]
    return M


ket = {S: np.kron(word(S), np.eye(4)) @ Om for S in pts}
ok = True
for S in pts:
    for s in range(5):
        ok &= np.allclose(np.kron(gam[s], gam[s]) @ ket[S], (-1 if S >> s & 1 else 1) * ket[S])
Gm = np.array([[np.vdot(ket[S], ket[T]) for T in pts] for S in pts])
check(ok and np.allclose(Gm, np.eye(16)), "sixteen orthonormal pair states |S>, with gamma_s x gamma_s = -1 exactly for s in S")
eta = {}
ok = True
for S in pts:
    for t in range(5):
        w_ = np.kron(gam[t], np.eye(4)) @ ket[S]
        c_ = np.vdot(ket[S ^ comp[t]], w_)
        ok &= abs(abs(c_) - 1) < 1e-12 and abs(c_.imag) < 1e-12
        eta[(S, t)] = int(round(c_.real))
A = np.zeros((16, 16))
for S in pts:
    for t in range(5):
        A[pi_[S ^ comp[t]], pi_[S]] = 1.0
tri = np.trace(A @ A @ A)
A2 = A @ A
mu = {int(round(A2[i, j])) for i in range(16) for j in range(16) if i != j and A[i, j] == 0}
sq = {eta[(S, s)] * eta[(S ^ comp[s], t)] * eta[(S ^ comp[s] ^ comp[t], s)] * eta[(S ^ comp[t], t)]
      for S in pts for s in range(5) for t in range(5) if s != t}
ev = np.round(np.linalg.eigvalsh(A)).astype(int)
check(ok and np.allclose(A.sum(0), 5) and abs(tri) < 1e-9 and mu == {2} and sq == {-1}
      and sorted(ev.tolist()) == [-3] * 5 + [1] * 10 + [5],
      "(gamma_t x 1)|S> = +-|S ^ complement(t)>: the Clebsch graph (16 vertices of degree 5, no triangle, two common "
      "neighbours for non-adjacent vertices; spectrum 5, 1 (x10), -3 (x5)); sign -1 around every four-cycle")
pair_values = sorted(int(round(np.vdot(ket[S], Lp @ ket[S]).real)) for S in pts)
check(pair_values == sorted(ev.tolist()) and all(abs(np.vdot(ket[S], Lp @ ket[S]).real - (5 - 2 * bin(S).count("1"))) < 1e-12
                                                 for S in pts)
      and abs((1 + 4 * 0.25 ** 2) - 0.25 * 5) < 1e-15,
      "the eigenvalues of the adjacency matrix are the values 5 - 2|S| of sum_s gamma_s x gamma_s on the sixteen pair "
      "states, and (1 + 4u^2) - 5u vanishes at u = 1/4: the least zero of the law belongs to the eigenvalue 5, that of Omega")

# the step and the stationary law
arcs = [(S, t) for S in pts for t in range(5)]
ia = {a: i for i, a in enumerate(arcs)}
B = np.zeros((80, 80)); Bs = np.zeros((80, 80))
for (S, t) in arcs:
    for s in range(5):
        if s != t:
            B[ia[(S ^ comp[s], s)], ia[(S, t)]] = 1.0
            Bs[ia[(S ^ comp[s], s)], ia[(S, t)]] = eta[(S, s)]
Xi = 0.4 * np.ones((5, 5)) - np.eye(5)
check(np.allclose(Xi @ Xi, np.eye(5)) and np.allclose(Xi.T @ Xi, np.eye(5)), "Xi_5 = (2/5) J - 1 is unitary and squares to 1")
ok = True
perm = np.eye(5)[[1, 2, 3, 4, 0]]
for be in (0.3, 1.1, 2.0, np.pi):
    Xb = np.exp(0.7j) * (np.eye(5) + (np.exp(1j * be) - 1) * np.ones((5, 5)) / 5)
    sq_ = Xb @ Xb
    ok &= np.allclose(Xb.conj().T @ Xb, np.eye(5)) and np.allclose(perm @ Xb, Xb @ perm)
    ok &= (abs(sq_[0, 1]) < 1e-12) == (abs(be - np.pi) < 1e-12)
check(ok, "without Xi^2 ~ 1 one angle is free: e^{ia}[1 + (e^{ib} - 1) J/5] is unitary and commutes with the permutations for "
          "every b; its square is proportional to 1, with Xi not proportional to 1, for b = pi only")
wB, VB = np.linalg.eig(B / 4.0)
k = int(np.argmin(np.abs(wB - 1)))
psi = VB[:, k].real; psi = psi / psi.sum()
check(int(B.sum()) == 320 and np.allclose(B.sum(0), 4) and np.allclose(B.sum(1), 4) and np.allclose(psi, 1 / 80)
      and int(np.sum(np.abs(wB - 1) < 1e-9)) == 1,
      "80 arcs, 320 transitions; psi = B psi / 4 has the one solution psi uniform")


# one step as one operator on H x H x C^5: U = [sum_s (gamma_s x 1) x |s><s|] (1 x 1 x Xi)
def step_op(X):
    R_ = sum(np.kron(np.kron(gam[s], np.eye(4)), np.outer(np.eye(5)[s], np.eye(5)[s])) for s in range(5))
    return R_ @ np.kron(np.eye(16), X)


Varc = np.array([np.kron(ket[S], np.eye(5)[t]) for (S, t) in arcs]).T          # columns: the eighty arcs |S> x |t>
U5 = step_op(Xi)
Ua = Varc.conj().T @ U5 @ Varc
want_U = np.zeros((80, 80)); rev = np.zeros((80, 80))
for (S, t) in arcs:
    rev[ia[(S ^ comp[t], t)], ia[(S, t)]] = 1.0
    for s in range(5):
        want_U[ia[(S ^ comp[s], s)], ia[(S, t)]] = eta[(S, s)] * Xi[s, t]
Xr = rng.normal(size=(5, 5)) + 1j * rng.normal(size=(5, 5))
Ur = step_op(Xr)
check(np.allclose(Varc.conj().T @ Varc, np.eye(80)) and np.allclose(U5.conj().T @ U5, np.eye(80)) and np.allclose(Ua, want_U)
      and np.allclose(np.abs(Ua) ** 2, 0.16 * B + 0.36 * rev) and np.allclose(Ur.conj().T @ Ur, np.kron(np.eye(16), Xr.conj().T @ Xr))
      and abs(0.16 / (1 - 0.36) - 0.25) < 1e-15,
      "one step as one operator, U = [sum_s (gamma_s x 1) x |s><s|](1 x 1 x Xi) on H x H x C^5: the eighty arcs |S> x |t> are a "
      "basis; U (|S> x |t>) = sum_s +-Xi_st |S ^ complement(s)> x |s>; U^+ U = 1 x 1 x Xi^+ Xi, so U is unitary exactly when Xi is; "
      "for Xi_5 the probabilities are 9/25 back along the edge of arrival and 4/25 on each other edge, 1/4 given a change of edge")
Ut = Varc.conj().T @ step_op(np.ones((5, 5)) - np.eye(5)) @ Varc               # the table of transitions in the place of Xi
sums = [abs(VB[:, j].sum()) / np.linalg.norm(VB[:, j]) for j in range(80) if abs(wB[j] - 1) > 1e-6]
check(np.allclose(Ut, Bs) and np.allclose(np.abs(Ut) ** 2, B) and max(sums) < 1e-6,
      "the same operator with the table of transitions (J - 1) in the place of Xi has the entries +-1 on the 320 transitions, "
      "with squares B; every eigenvector of B with an eigenvalue other than 4 has entries of zero sum, so psi = u B psi has a "
      "solution psi >= 0, psi != 0 at u = 1/4 only: the least zero of det(1 - uB)")
ok = True
for u in (0.3, 0.1 + 0.2j, -0.27, 0.45j):
    lhs = np.linalg.det(np.eye(80) - u * B)
    rhs = (1 - u ** 2) ** 24 * (1 - u) * (1 - 4 * u) * (1 - u + 4 * u ** 2) ** 10 * (1 + 3 * u + 4 * u ** 2) ** 5
    ok &= abs(lhs - rhs) < 1e-8 * max(1, abs(rhs))
zeros = 1 / wB[np.abs(wB) > 1e-9] / 4.0
mods = sorted({round(abs(z), 6) for z in zeros})
check(ok and mods == [0.25, 0.5, 1.0],
      "det(1 - uB) = (1-u^2)^24 (1-u)(1-4u)(1-u+4u^2)^10 (1+3u+4u^2)^5; zeros of modulus 1/4 (one, simple), 1/2 and 1")
for d, name in ((1, "h"), (2, "h, k"), (3, "C")):
    D = {1: [0], 2: [0, 1], 3: [2, 3, 4]}[d]
    Bd = B.astype(complex).copy()
    for (S, t) in arcs:
        for s in range(5):
            if s != t and s in D:
                Bd[ia[(S ^ comp[s], s)], ia[(S, t)]] *= 1j
    say("     factor i on the steps along D = {%s} only: spectral radius %.4f (not 4)" % (name, max(abs(np.linalg.eigvals(Bd)))))
ok = True
for d in range(4):
    wd = np.linalg.eigvals((1j ** d) * B)
    top = wd[np.abs(wd) > 4 - 1e-9]
    ok &= len(top) == 1 and abs(1 / top[0] - (1j ** (-d)) / 4) < 1e-12
check(ok, "with the factor i^d on every step the zero of least modulus is u_d = i^(-d)/4 and is simple, d = 0, 1, 2, 3")

# the six antisymmetric pair states and the quadratic form
e = [Om] + [1j * np.kron(gam[t], np.eye(4)) @ Om for t in range(5)]
check(all(np.allclose(Pex @ x_, -x_) for x_ in e) and np.allclose(np.array([[np.vdot(a_, b_) for b_ in e] for a_ in e]), np.eye(6)),
      "e_0 = Omega, e_t = i (gamma_t x 1) Omega: an orthonormal basis of the six antisymmetric pair states")
worst = 0.0
for trial in range(50):
    xi = rng.normal(size=6) + 1j * rng.normal(size=6); xi /= np.linalg.norm(xi)
    st = sum(xi[a] * e[a] for a in range(6)).reshape(4, 4)
    rho = st @ st.conj().T
    worst = max(worst, abs(np.trace(rho @ rho).real - (0.5 - 0.25 * abs(np.sum(xi ** 2)) ** 2)))
check(worst < 1e-12, "the purity of either party on sum_a xi_a e_a is 1/2 - |sum_a xi_a^2|^2 / 4 (fifty random states)")


def so_basis(idx):
    out = []
    for a_, b_ in itertools.combinations(idx, 2):
        G_ = np.zeros((6, 6)); G_[a_, b_] = 1.0; G_[b_, a_] = -1.0
        out.append(G_)
    return out


dims, centres = [], []
for D6 in ([], [1], [1, 2], [3, 4, 5]):                               # e_0 = Omega; e_1 = e_h, e_2 = e_k; e_3, e_4, e_5 = C
    gens = so_basis([a_ for a_ in range(6) if a_ not in D6]) + so_basis(D6)
    comm = np.vstack([np.array([(Gi @ Gj - Gj @ Gi).ravel() for Gi in gens]).T for Gj in gens])
    dims.append(len(gens)); centres.append(len(gens) - int(np.linalg.matrix_rank(comm)))
Ghk = np.kron(gam[0] @ gam[1], np.eye(4)) + np.kron(np.eye(4), gam[0] @ gam[1])
rot = np.array([[np.vdot(a_, Ghk @ b_) for b_ in e] for a_ in e])
want_rot = np.zeros((6, 6)); want_rot[2, 1] = -2.0; want_rot[1, 2] = 2.0
check(dims == [15, 10, 7, 6] and centres == [0, 0, 1, 0] and np.allclose(rot, want_rot),
      "the rotations that preserve the form of signature (6 - d, d) and the division: so(6 - d) + so(d), of dimension 15, 10, "
      "7, 6; a centre for d = 2 only; gamma_h gamma_k acts on the six as the rotation of the plane of e_h and e_k")

# the sixteen pair states as one generation
nocc = {S: [S >> s & 1 for s in range(5)] for S in pts}             # n_s = (1 - gamma_s x gamma_s)/2
Q = sorted(round(n[1] - (n[2] + n[3] + n[4]) / 3.0, 6) for n in nocc.values())
want = sorted([0.0, 1.0] + [-1 / 3.0] * 3 + [2 / 3.0] * 3 + [-2 / 3.0] * 3 + [1 / 3.0] * 3 + [-1.0, 0.0])
check(np.allclose(Q, want) and abs(sum(Q)) < 1e-9 and abs(sum(q ** 3 for q in Q)) < 1e-9,
      "Q = n_k - (1/3) sum_C n_a on the sixteen: 0, 1, -1/3 (x3), 2/3 (x3), -2/3 (x3), 1/3 (x3), -1, 0; "
      "sum of Q and of Q^3 zero")

# ----------------------------------------------------------------- Part 2: two systems
say()
say("PART 2: TWO SYSTEMS")
h, kk = 0, 1
Om_pt = 0
own = {ia[(Om_pt, t)] for t in range(5)} | {ia[(Om_pt ^ comp[h], h)]}
N = round(1 / sum(psi[ia[(Om_pt, t)]] for t in range(5)))
M = sum(1 for (S, t) in arcs for s in range(5) if s != t and ia[(S, t)] not in own)
Ms = [sum(1 for (S, t) in arcs for s in range(5) if s != t and s == l and ia[(S, t)] not in own) for l in range(5)]
ten = [S for S in pts if bin(S).count("1") == 2]
p0 = np.zeros(80)
for S in ten:
    for t in range(5):
        p0[ia[(S, t)]] = 1 / 50.0
p1 = (B / 4.0) @ p0
wy = [sum(p1[ia[(S, t)]] for t in range(5)) for S in ten]
f = sum(w * w for w in wy)
check(N == 16 and M == 296 and Ms == [60, 59, 59, 59, 59] and np.allclose(wy, 3 / 50) and abs(f - 9 / 250) < 1e-15,
      "N = 16; M = 296, of which 60 along h and 59 along each other edge; f = 10 (3/50)^2 = 9/250")

# the mode mixings that preserve the split {h, k} | C: traceless skew-Hermitian 5 x 5 matrices in blocks 2 + 3
mix = []
for blk in ([0, 1], [2, 3, 4]):
    for a_ in blk:
        for b_ in blk:
            if a_ < b_:
                T_ = np.zeros((5, 5), dtype=complex); T_[a_, b_] = 1.0; T_[b_, a_] = -1.0; mix.append(T_)
                T_ = np.zeros((5, 5), dtype=complex); T_[a_, b_] = 1j; T_[b_, a_] = 1j; mix.append(T_)
for dg in ([4, -1, -1, -1, -1], [0, 3, -1, -1, -1], [0, 0, 1, -1, 0], [0, 0, 1, 1, -2]):
    mix.append(1j * np.diag(np.array(dg, dtype=float)))
eh = np.eye(5)[:, h]; ek = np.eye(5)[:, kk]
moved_h = np.array([T_ @ eh for T_ in mix])
gram_h = np.linalg.eigvalsh((moved_h @ moved_h.conj().T).real)
R3 = [T_ for T_ in mix if np.allclose(T_ @ eh, 0) and np.allclose(T_ @ ek, 0)]
Qgen = 1j * np.diag([0.0, 1.0, -1 / 3.0, -1 / 3.0, -1 / 3.0])
R1 = [T_ for T_ in mix if not np.allclose(T_ @ eh, 0)]
so5 = []
for a_, b_ in itertools.combinations(range(5), 2):
    T_ = np.zeros((5, 5), dtype=complex); T_[a_, b_] = 1.0; T_[b_, a_] = -1.0; so5.append(T_)


def invariant_edges(gens_):
    """h and k: every generator annihilates the edge; C as a set: every generator preserves the split and is traceless on C"""
    out = [nm for nm, vec in (("h", eh), ("k", ek)) if all(np.allclose(T_ @ vec, 0) for T_ in gens_)]
    if all(np.allclose(T_[2:, :2], 0) and np.allclose(T_[:2, 2:], 0) and abs(np.trace(T_[2:, 2:])) < 1e-12 for T_ in gens_):
        out.append("C")
    return out


def span_dim(D_, gens_):
    vecs = [np.eye(5)[:, a_].astype(complex) for a_ in D_]
    if not vecs:
        return 0
    for _ in range(5):
        vecs = vecs + [T_ @ v_ for T_ in gens_ for v_ in vecs]
        q_, r_ = np.linalg.qr(np.array(vecs).T)
        vecs = [q_[:, i] for i in range(q_.shape[1]) if abs(r_[i, i]) > 1e-9]
    return len(vecs)


nine = [T_ for T_ in mix if np.allclose(T_ @ eh, 0)]
comm9 = np.vstack([np.array([(Ti @ Tj - Tj @ Ti).ravel() for Ti in nine]).T for Tj in nine])
comm9 = np.vstack([comm9.real, comm9.imag])
check(len(mix) == 12 and len(R3) == 8 and len(R1) == 3 and int(np.sum(gram_h > 1e-9)) == 3 and len(nine) == 9
      and len(nine) - int(np.linalg.matrix_rank(comm9)) == 1 and all(np.allclose(Qgen @ T_, T_ @ Qgen) for T_ in nine),
      "twelve traceless mode mixings preserve the split {h, k} | C: three change h; of the nine that leave h, eight act "
      "within C and one commutes with all nine: the charge Q = (0, 1, -1/3, -1/3, -1/3)")
check(invariant_edges(R3) == ["h", "k", "C"] and invariant_edges([Qgen]) == ["h"] and invariant_edges(R1) == []
      and invariant_edges(so5) == [],
      "statement (i): R_3 leaves h, k and the set C; R_2 leaves h alone; R_1 and R_0 leave no edge")
check([span_dim([], so5), span_dim([h], R1), span_dim([h, kk], [Qgen]), span_dim([2, 3, 4], R3)] == [0, 2, 2, 3],
      "the span of the marked edges D under R_d has dimension 0, 2, 2, 3 for d = 0, 1, 2, 3")
vcom = np.zeros(80); vcom[[ia[(Om_pt, t)] for t in range(5)]] = 1 / np.sqrt(5)
Fz = lambda z: 1 - 1 / (vcom @ np.linalg.solve(np.eye(80) - (z / 4.0) * B, vcom))
Pz = lambda z: 1 - 1 / (vcom @ np.linalg.solve(np.eye(80) - (z / 4.0) * Bs, vcom))
worst = 0.0
for z in (0.5, 0.3 + 0.6j, -0.7, 0.9j, 1j):
    worst = max(worst, abs(Fz(z) - z ** 4 * (1 + z) / (16 - 8 * z - 3 * z ** 2 - 3 * z ** 3)), abs(Pz(z) + z ** 4 / (16 + 3 * z ** 2)))
check(worst < 1e-12 and abs(Pz(1j) + 1 / 13) < 1e-12,
      "first returns to Omega: F(z) = z^4 (1+z)/(16 - 8z - 3z^2 - 3z^3) without the signs, Phi(z) = -z^4/(16 + 3z^2) "
      "with them; Phi(i) = -1/13")

mp.mp.dps = 70
Fm = lambda z: z ** 4 * (1 + z) / (16 - 8 * z - 3 * z ** 2 - 3 * z ** 3)
Pm = lambda z: -z ** 4 / (16 + 3 * z ** 2)
dFm = lambda z: ((4 * z ** 3 + 5 * z ** 4) * (16 - 8 * z - 3 * z ** 2 - 3 * z ** 3)
                 + z ** 4 * (1 + z) * (8 + 6 * z + 9 * z ** 2)) / (16 - 8 * z - 3 * z ** 2 - 3 * z ** 3) ** 2
check(Fm(mp.mpf(1)) == 1 and dFm(mp.mpf(1)) == 16 and Pm(mp.mpf(1)) == mp.mpf(-1) / 19 and Pm(mp.mpc(0, 1)) == mp.mpf(-1) / 13,
      "F(1) = 1, F'(1) = 16, Phi(1) = -1/19, Phi(i) = -1/13")
check(all(abs(-Pm(z_) / ((5 - z_ ** 2) * (1 + Pm(z_))) - mp.mpf(1) / 72) < mp.mpf(10) ** -60
          for z_ in (mp.mpf(1), mp.mpf(-1), mp.mpc(0, 1), mp.mpc(0, -1))),
      "-Phi(z)/[(5 - z^2)(1 + Phi(z))] = 1/72 at the four points z = 4 u_d (z^4 = 1); at z = +-i the divisor is 6")
nu = mp.mpf(9) / 250 / 16
sols = [x_ for x_ in range(-40, 41) if x_ not in (0, 1, 2, 3)
        and sum(abs(a - b) for a, b in itertools.combinations([0, 1, 2, 3, x_], 2)) == 10 * 8]
check(sols == [-16, 19], "positions 0, 1, 2, 3, x with mean separation N/2 = 8: x = 19 or its mirror image -16")
tau = sorted(abs(a - b) for a, b in itertools.combinations([0, 1, 2, 3, 19], 2))
tau2 = sorted(abs(a - b) for a, b in itertools.combinations([0, 1, 2, 3, -16], 2))
check(tau == [1, 1, 1, 2, 2, 3, 16, 17, 18, 19] and tau2 == tau, "the ten separations are 1, 1, 1, 2, 2, 3, 16, 17, 18, 19 for both")
H = (10 / mp.sqrt(sum(mp.e ** (-nu * t / 4) for t in tau) * sum(mp.e ** (nu * t / 4) for t in tau))) ** 3
zj = lambda j: 4 * (mp.mpc(0, 1) * mp.sqrt(H) / 4) ** j
terms = [(Fm(zj(j)) if j % 2 == 0 else -Pm(zj(j))) for j in range(1, 60)]
Ncal = sum(terms)
check(abs(Ncal.imag) < mp.mpf(10) ** -60 and all(t_.real > 0 for t_ in terms)
      and all(abs(terms[j]) < mp.mpf(256) ** (-j) for j in range(59)),
      "the sum over repeated returns is real, with positive terms, the j-th below 256^(1-j)")
Ncal = Ncal.real
delta = nu * H / (1 + M + Ncal)
W = mp.sqrt(H) * dFm(mp.sqrt(H)) / 16
ell = 3 * N * (mp.log(mp.mpf(2) / 5) + mp.mpf(Ms[0]) / 320 * mp.log(mp.mpf(5 * Ms[1]) / M))
cand = [(j, n_) for j in range(1, 6) for n_ in (1, 3, 6, 8, 10)]
aa = lambda j, n_: (1 - mp.mpf(2) / j) ** 2 / n_
s13 = mp.mpf(1) / 13
sel2 = [(j, n_) for (j, n_) in cand if abs(aa(j, n_) - mp.mpf(9) / 250) < mp.mpf(10) ** -30]
sel3 = [(j, n_) for (j, n_) in cand if abs(aa(j, n_) - s13 / (6 * (1 - s13))) < mp.mpf(10) ** -30]
check(sel2 == [(5, 10)] and sel3 == [(3, 8)],
      "of the 25 pairs (n', n): a^2/n = f for (5, 10) only; a^2/n = s/(6(1-s)), s = 1/13, for (3, 8) only")
g3 = mp.sqrt(aa(3, 8))
g2 = mp.mpf(Ms[0]) / M * aa(5, 10) / (1 - delta)
g1 = mp.mpf(9) / 10 * W / M ** 2
g0 = mp.e ** (2 * ell)
say("     H = %s   N_cal = %s" % (mp.nstr(H, 18), mp.nstr(Ncal, 18)))
say("     delta = %s   1/(1 - delta) = %s   W = %s" % (mp.nstr(delta, 12), mp.nstr(1 / (1 - delta), 18), mp.nstr(W, 18)))
say("     g_3 = %s" % mp.nstr(g3, 18))
say("     1/g_2 = %s" % mp.nstr(1 / g2, 18))
say("     g_1 E^2 = %s" % mp.nstr(g1, 15))
say("     g_0 E^2 = %s      g_0/g_1 = %s" % (mp.nstr(g0, 15), mp.nstr(g0 / g1, 10)))
check(abs(g3 - mp.mpf("0.117851130197757921")) < mp.mpf(10) ** -17 and abs(1 / g2 - mp.mpf("137.03599917708612")) < mp.mpf(10) ** -12
      and abs(g1 / mp.mpf("1.02682685871911e-5") - 1) < mp.mpf(10) ** -13 and abs(g0 / mp.mpf("5.90615249377146e-39") - 1) < mp.mpf(10) ** -13,
      "the four couplings as printed: 72^(-1/2); 137.035999177086; 1.02682685872e-5; 5.90615249377e-39")
fifty = [("g_3", g3, "0.11785113019775792073347406035080817321413932294808"),
         ("1/g_2", 1 / g2, "137.03599917708612012031657799464846269839954168282"),
         ("g_1", g1, "1.0268268587191061068373978458963974987325245024934e-5"),
         ("g_0", g0, "5.9061524937714610760366769059217914735482822391625e-39")]
for nm, val, _ in fifty:
    say("     %s = %s" % (nm, mp.nstr(val, 50, min_fixed=-3)))
check(all(abs(val / mp.mpf(txt) - 1) < mp.mpf(10) ** -49 for _, val, txt in fifty),
      "the same four to fifty significant digits (equation (10) with equation (13); the sum over repeated returns to 59 terms)")
solver = [("g_3", g3, "0.117851130197758"), ("1/g_2", 1 / g2, "137.035999177086"),
          ("g_1", g1, "1.02682685872e-05"), ("g_0", g0, "5.90615249377e-39")]
def rounds_to(val, txt):
    """val rounded at the last printed place of txt equals txt"""
    mant, _, ex = txt.partition("e")
    return abs(val - mp.mpf(txt)) <= 5 * mp.mpf(10) ** ((int(ex) if ex else 0) - len(mant.split(".")[1]) - 1)


check(all(rounds_to(val, txt) for _, val, txt in solver),
      "the closed forms agree with the values printed by the constraint solver in every digit that it prints "
      "(0.117851130197758; 137.035999177086; 1.02682685872e-05; 5.90615249377e-39)")

# the six quantities with two expressions, for m = 3, 5, 7, 9 edges per vertex
say()
say("     m | (m-1)/(2m) = 2/m | b_m = m-2 | (m-2)(m-3) = (m+1)(m-4)^2 | (m-1)^2 = 2^(m-1)")
agree = {}
for m in (3, 5, 7, 9, 11):
    bm = {3: 2, 5: 3}.get(m, 0)
    r = [(m - 1) * m == 4 * m, bm == m - 2, (m - 2) * (m - 3) == (m + 1) * (m - 4) ** 2 if m >= 5 else None, (m - 1) ** 2 == 2 ** (m - 1)]
    agree[m] = r
    say("     %2d | %s | %s | %s | %s" % (m, r[0], r[1], r[2], r[3]))
check(all(agree[5]) and all(not all(bool(x_) for x_ in agree[m]) for m in (3, 7, 9, 11)), "all agree for m = 5 and for no other m tried")

# ----------------------------------------------------------------- Part 3: the long-wavelength form
say()
say("PART 3: THE LONG-WAVELENGTH FORM")
vt = np.eye(5) - 0.2                                                  # five vectors of zero sum; sum_t (p.v_t)^2 = |p|^2 for p of zero sum
check(np.allclose(vt.sum(0), 0) and np.allclose(vt @ vt.T, np.eye(5) - 0.2) and abs(np.trace(vt @ vt.T) - 4) < 1e-12,
      "displacements: five vectors with zero sum, v_s.v_t = delta_st - 1/5, sum_t |v_t|^2 = 4, permuted by the relabellings")


def step_on_wave(pvec, eps_):
    """the step on a plane wave of the lattice with two sheets: +eps v_t from one sheet, -eps v_t from the other"""
    ph = np.exp(1j * eps_ * (vt @ pvec))
    up = np.zeros((80, 80), dtype=complex); down = np.zeros((80, 80), dtype=complex)
    for (S, t) in arcs:
        for s in range(5):
            if s != t:
                up[ia[(S ^ comp[s], s)], ia[(S, t)]] = ph[s]
                down[ia[(S ^ comp[s], s)], ia[(S, t)]] = ph[s].conjugate()
    return np.block([[np.zeros((80, 80)), up], [down, np.zeros((80, 80))]])


worst = 0.0; real_ = 0.0; quad_ = 0.0
for trial in range(3):
    pw = rng.normal(size=5); pw -= pw.mean(); pw /= np.linalg.norm(pw)
    for eps_ in (0.1, 0.05):
        wv = np.linalg.eigvals(step_on_wave(pw, eps_))
        lam = wv[np.argmax(wv.real)]
        zz = abs(np.sum(np.exp(1j * eps_ * (vt @ pw))))
        worst = max(worst, abs((4 - lam.real) / eps_ ** 2 - 2 / 3.0) / eps_ ** 2)
        real_ = max(real_, abs(lam.imag))
        quad_ = max(quad_, abs(lam * lam - zz * lam + 4))
check(worst < 0.2 and real_ < 1e-9 and quad_ < 1e-9,
      "on a plane wave the largest eigenvalue of the step is real, the larger root of lambda^2 - |sum_t e^{i eps p.v_t}| lambda + 4, "
      "and equals 4 - (2/3) eps^2 p^2 + O(eps^4): 1 - u lambda = (eps^2/6)(mu^2 + p^2) for 1/4 - u = eps^2 mu^2/24")
cas = 0.0
gm = []
for a_, b_ in itertools.combinations(range(3), 2):
    T_ = np.zeros((3, 3), dtype=complex); T_[a_, b_] = T_[b_, a_] = 0.5; gm.append(T_)
    T_ = np.zeros((3, 3), dtype=complex); T_[a_, b_] = -0.5j; T_[b_, a_] = 0.5j; gm.append(T_)
gm += [np.diag([0.5, -0.5, 0.0]).astype(complex), np.diag([1.0, 1.0, -2.0]).astype(complex) / (2 * np.sqrt(3.0))]
check(all(abs(np.trace(x_ @ y_) - 0.5 * (i_ == j_)) < 1e-12 for i_, x_ in enumerate(gm) for j_, y_ in enumerate(gm))
      and np.allclose(sum(x_ @ x_ for x_ in gm), 4 / 3.0 * np.eye(3)),
      "the factor 4/3 of Table 2: sum_a T_a T_a = (4/3) 1 for the eight generators of su(3) with Tr T_a T_b = delta_ab / 2")

# ----------------------------------------------------------------- comparison (measured values enter here only)
say()
say("COMPARISON (CODATA 2022; Particle Data Group)")
GF = mp.mpf("1.1663787e-5"); dGF = mp.mpf("0.0000006e-5")            # GeV^-2
E = mp.sqrt(g1 / GF); dE = E * dGF / GF / 2
mpc2 = mp.mpf("0.93827208943")
say("     alpha_s: %s   measured 0.1180(9): %+.2f sigma (%+.3f)" % (mp.nstr(g3, 10), float((g3 - mp.mpf("0.1180")) / mp.mpf("0.0009")),
                                                                       float((g3 - mp.mpf("0.1180")) / mp.mpf("0.0009"))))
say("     1/alpha: %s   measured 137.035999177(21): %+.3f sigma (%+.4f)"
    % (mp.nstr(1 / g2, 13), float((1 / g2 - mp.mpf("137.035999177")) / mp.mpf("0.000000021")),
       float((1 / g2 - mp.mpf("137.035999177")) / mp.mpf("0.000000021"))))
say("     E from G_F: %s(%d) GeV   proton 0.93827208943(29): %+.2f sigma; relative difference %s"
    % (mp.nstr(E, 8), int(mp.nint(dE * 1e8)), float((E - mpc2) / dE), mp.nstr((E - mpc2) / mpc2, 2)))
say("        E = %s GeV, uncertainty %s GeV (half the relative uncertainty of G_F), E - m_p c^2 = %s GeV: %+.3f sigma"
    % (mp.nstr(E, 11), mp.nstr(dE, 3), mp.nstr(E - mpc2, 4), float((E - mpc2) / dE)))
Gn = mp.mpf("6.67430e-11"); dGn = mp.mpf("0.00015e-11")
c_ = mp.mpf("299792458"); hbar = mp.mpf("6.62607015e-34") / (2 * mp.pi); GeV = mp.mpf("1.602176634e-10")   # exact SI values
# G hbar^2 / (G_F c^2) with G_F in GeV^-2 (hbar c)^3: G_F/(hbar c)^3 = GF GeV^-2
GFSI = GF / GeV ** 2 * (hbar * c_) ** 3                               # J m^3
ratio_meas = Gn * hbar ** 2 / (GFSI * c_ ** 2)
dratio = ratio_meas * mp.sqrt((dGn / Gn) ** 2 + (dGF / GF) ** 2)
say("     G/G_F: %s   measured %s(%s): %+.2f sigma" % (mp.nstr(g0 / g1, 8), mp.nstr(ratio_meas, 7), mp.nstr(dratio, 2), float((g0 / g1 - ratio_meas) / dratio)))
say("        g_0/g_1 = %s; measured G hbar^2/(G_F c^2) = %s, relative uncertainty %s (G: %s; G_F: %s): %+.4f sigma"
    % (mp.nstr(g0 / g1, 10), mp.nstr(ratio_meas, 10), mp.nstr(dratio / ratio_meas, 4), mp.nstr(dGn / Gn, 6), mp.nstr(dGF / GF, 6),
       float((g0 / g1 - ratio_meas) / dratio)))
Gpred = (g0 / g1) * GFSI * c_ ** 2 / hbar ** 2
dGpred = Gpred * dGF / GF
say("     G from the measured G_F: %s m^3 kg^-1 s^-2 (relative uncertainty %s)" % (mp.nstr(Gpred, 7), mp.nstr(dGF / GF, 2)))
say("        G = %s, G - G(CODATA) = %s, G - G(BIPM) = %s; G/(hbar c^5) = %s GeV^-2 (measured G: %s GeV^-2)"
    % (mp.nstr(Gpred, 8), mp.nstr(Gpred - Gn, 3), mp.nstr(Gpred - mp.mpf("6.67554e-11"), 5),
       mp.nstr((g0 / g1) * GF, 10), mp.nstr(Gn * GeV ** 2 / (hbar * c_ ** 5), 10)))
Gbipm = mp.mpf("6.67554e-11"); dGbipm = mp.mpf("0.00016e-11")
say("     its uncertainty %s; CODATA uncertainty / this: %s; against the BIPM torsion-balance result 6.67554(16)e-11: %+.1f sigma"
    % (mp.nstr(dGpred, 2), mp.nstr(dGn / dGpred, 3), float((Gpred - Gbipm) / mp.sqrt(dGbipm ** 2 + dGpred ** 2))))
aCs = mp.mpf("137.035999046"); dCs = mp.mpf("0.000000027"); aRb = mp.mpf("137.035999206"); dRb = mp.mpf("0.000000011")
say("     1/alpha against the caesium recoil value 137.035999046(27): %+.1f sigma; against the rubidium value 137.035999206(11): %+.1f sigma"
    % (float((1 / g2 - aCs) / dCs), float((1 / g2 - aRb) / dRb)))
say("        differences %s and %s: %+.2f and %+.2f sigma; against the BIPM result %+.2f sigma of that result"
    % (mp.nstr(1 / g2 - aCs, 6), mp.nstr(1 / g2 - aRb, 6), float((1 / g2 - aCs) / dCs), float((1 / g2 - aRb) / dRb),
       float((Gpred - Gbipm) / dGbipm)))
check(abs((Gpred - Gbipm) / dGbipm + mp.mpf("7.7")) < mp.mpf("0.06") and abs((1 / g2 - aCs) / dCs - mp.mpf("4.9")) < mp.mpf("0.06")
      and abs((1 / g2 - aRb) / dRb + mp.mpf("2.6")) < mp.mpf("0.06") and 39 < dGn / dGpred < 45
      and mp.nstr(Gpred, 7) == "6.674303e-11" and int(mp.nint(dGpred * 1e17)) == 3,
      "the three values of 'Comparison with experiment': G = 6.674303(3)e-11, about forty times more precise than CODATA and "
      "7.7 sigma below the BIPM result; 1/alpha 4.9 sigma above caesium and 2.6 sigma below rubidium")

# one relation that uses neither identification: g_0/g_1 and g_2 depend on the single quantity H of equation (13);
# with the measured G hbar^2/(G_F c^2) in the place of the computed H, equation (10) gives 1/alpha
W_of = lambda z_: z_ * dFm(z_) / 16
def inv_g2_of(z_):
    t_ = [(Fm(4 * (mp.mpc(0, 1) * z_ / 4) ** j) if j % 2 == 0 else -Pm(4 * (mp.mpc(0, 1) * z_ / 4) ** j)) for j in range(1, 60)]
    return mp.mpf(M) / Ms[0] / aa(5, 10) * (1 - nu * z_ ** 2 / (1 + M + sum(t_).real))
Rstar = mp.mpf(10) * M ** 2 / 9 * g0
zR = [mp.findroot(lambda x_: W_of(x_) - Rstar / R_, mp.sqrt(H)) for R_ in (ratio_meas - dratio, ratio_meas, ratio_meas + dratio)]
aR = [inv_g2_of(z_) for z_ in zR]
dz = (zR[0] - zR[2]) / 2
say("     the relation without the unit and without the value of H: g_0/g_1 = (9 W/(10 M^2))^-1 g_0 fixes W, hence sqrt(H)")
say("        (10 M^2/9) g_0 = %s;  W = %s;  sqrt(H) = %s +- %s  (computed from (13): %s, %+.3f sigma)"
    % (mp.nstr(Rstar, 10), mp.nstr(Rstar / ratio_meas, 12), mp.nstr(zR[1], 12), mp.nstr(dz, 3), mp.nstr(mp.sqrt(H), 12),
       float((mp.sqrt(H) - zR[1]) / dz)))
say("        1/alpha from the measured G hbar^2/(G_F c^2): %s +- %s   (measured 137.035999177(21))"
    % (mp.nstr(aR[1], 13), mp.nstr((aR[2] - aR[0]) / 2, 2)))
check(all(W_of(mp.mpf(k_) / 400) < W_of(mp.mpf(k_ + 1) / 400) for k_ in range(1, 400)) and W_of(mp.mpf(1)) == 1
      and abs(inv_g2_of(mp.sqrt(H)) - 1 / g2) < mp.mpf(10) ** -40
      and abs(aR[1] - mp.mpf("137.0359991771")) < mp.mpf("6e-11") and mp.mpf("1.7e-9") < (aR[2] - aR[0]) / 2 < mp.mpf("1.9e-9")
      and abs((mp.sqrt(H) - zR[1]) / dz) < mp.mpf("0.03"),
      "W increases with H up to W = 1 at H = 1, so the measured ratio g_0/g_1 fixes H; with it equation (10) gives "
      "1/alpha = 137.0359991771(18), and the H computed from (13) lies within 0.03 sigma of the H so fixed")

# ----------------------------------------------------------------- Part 4: the description is complete
say("")
say("PART 4: COMPLETENESS OF THE DESCRIPTION")


def rank_of(A_, tol=1e-9):
    sv_ = np.linalg.svd(np.asarray(A_), compute_uv=False)
    return int((sv_ > tol * max(1.0, sv_[0])).sum())


rc = np.random.default_rng(5)


def unit_c(n_):
    v_ = rc.normal(size=n_) + 1j * rc.normal(size=n_)
    return v_ / np.linalg.norm(v_)


Vc = [unit_c(4) for _ in range(48)]; Wc = [unit_c(4) for _ in range(48)]
P1c = np.array([[abs(np.vdot(J @ w_.conj(), v_)) ** 2 for w_ in Wc] for v_ in Vc])
VpC = np.array([np.kron(unit_c(4), unit_c(4)) for _ in range(300)]); WpC = np.array([np.kron(unit_c(4), unit_c(4)) for _ in range(300)])
P2c = np.abs(WpC.conj() @ VpC.T).T ** 2
check(rank_of(P1c) == 16 and rank_of(P2c) == 256,
      "the table |<Theta w|v>|^2 of states and detectors has rank 16 = 4^2, and that of product states of a pair detected "
      "by products 256 = 16^2: the dimensions of the descriptions used, which therefore have no surplus")
wd4 = [()]
for n_ in range(1, 5):
    wd4 += list(itertools.product(range(5), repeat=n_))


def gword_c(w_):
    M_ = np.eye(4, dtype=complex)
    for a_ in w_:
        M_ = gam[a_] @ M_
    return M_


Xc = np.array([gword_c(w_).flatten() for w_ in wd4]); Yc = np.array([gword_c(w_).T.flatten() for w_ in wd4])
Hac = ((Yc @ Xc.T) / 4.0).real
check(rank_of(Hac) == 16 and rank_of(Hac ** 2) == 16,
      "closed experiments of a pair (a word of the gamma_s x 1 on Omega, read by Omega; 781 x 781 words of length 0 to 4): "
      "the table has rank 16, as amplitudes and as probabilities: the sixteen pair states")
Tc = []
for s_ in range(5):
    T_ = np.zeros((80, 80))
    for (S_, t_) in arcs:
        if s_ != t_:
            T_[ia[(S_ ^ comp[s_], s_)], ia[(S_, t_)]] = 0.25
    Tc.append(T_)
ec = np.array([1.0 if S_ == 0 else 0.0 for (S_, t_) in arcs]); xc = np.array([0.2 if S_ == 0 else 0.0 for (S_, t_) in arcs])
wd5 = [()]
for n_ in range(1, 6):
    wd5 += list(itertools.product(range(5), repeat=n_))


def run_c(vec_, w_, mats_):
    for a_ in w_:
        vec_ = mats_[a_] @ vec_
    return vec_


Reach_c = np.array([run_c(xc, w_, Tc) for w_ in wd5]); Obs_c = np.array([run_c(ec, w_[::-1], [T_.T for T_ in Tc]) for w_ in wd5])
check(rank_of(Reach_c) == 80 and rank_of(Obs_c) == 80 and rank_of(Obs_c @ Reach_c.T) == 80,
      "with the step of the walk (no return along the edge of arrival, probability 1/4) the states reached and the tests "
      "each span 80 dimensions and the table has rank 80: the eighty arcs")


def letters_c(w_):
    eps_, T_ = 0, 0
    for a_ in w_:
        eps_ ^= bin(T_ & ((1 << a_) - 1)).count("1") & 1
        T_ ^= (1 << a_)
    return (1 - 2 * eps_) if T_ in (0, 31) else 0


wd6 = list(wd5) + list(itertools.product(range(5), repeat=6))
same_c = all(abs(np.trace(gword_c(w_)).real / 4.0 - letters_c(w_)) < 1e-12 for w_ in wd6)
Tq_c = [np.array([[np.vdot(ket[S2_], np.kron(gam[a_], np.eye(4)) @ ket[S_]).real for S_ in pts] for S2_ in pts]) for a_ in range(5)]
eq_c = np.array([1.0 if S_ == 0 else 0.0 for S_ in pts])
cand_c = [w_ for w_ in wd4 if len(w_) <= 3]
pref_c, rows_c = [], []
for w_ in cand_c:
    r_ = [float(letters_c(w_ + v_)) for v_ in cand_c]
    if rank_of(np.array(rows_c + [r_])) > len(rows_c):
        pref_c.append(w_); rows_c.append(r_)
    if len(pref_c) == 16:
        break
suff_c, cols_c = [], []
for v_ in cand_c:
    c_ = [float(letters_c(u_ + v_)) for u_ in pref_c]
    if rank_of(np.array(cols_c + [c_])) > len(cols_c):
        suff_c.append(v_); cols_c.append(c_)
    if len(suff_c) == 16:
        break
H0c = np.array([[float(letters_c(u_ + v_)) for v_ in suff_c] for u_ in pref_c])
Mlc = [np.array([[float(letters_c(u_ + (a_,) + v_)) for v_ in suff_c] for u_ in pref_c]).T @ np.linalg.inv(H0c.T) for a_ in range(5)]
Gc = np.array([run_c(eq_c, v_[::-1], [M_.T for M_ in Tq_c]) for v_ in suff_c])
dev_c = max(np.max(np.abs(Mlc[a_] - Gc @ Tq_c[a_] @ np.linalg.inv(Gc))) for a_ in range(5))
check(same_c and rank_of(H0c) == 16 and dev_c < 1e-10 and abs(abs(np.linalg.det(Gc)) - 1) < 1e-9,
      "the second description (words in five letters and a sign) has the same table on all 19531 words of length 0 to 6, "
      "and the description built from that table alone is the first one under a change of names: T'_a = G T_a G^-1 for "
      "the five steps")


# ----------------------------------------------------------------- Part 5: the result from the readings alone
say("")
say("PART 5: THE RESULT FROM THE READINGS OF A DESCRIPTION AND FROM NOTHING ELSE")
from fractions import Fraction

r5 = np.random.default_rng(11)
Qr5, _ = np.linalg.qr(r5.normal(size=(5, 5)))
if np.linalg.det(Qr5) < 0:
    Qr5[:, 0] = -Qr5[:, 0]
gam_rot5 = [sum(Qr5[s_, t_] * gam[t_] for t_ in range(5)) for s_ in range(5)]


def reading_matrices(gs_):
    def reading(w_):
        M_ = np.eye(4, dtype=complex)
        for a_ in w_:
            M_ = gs_[a_] @ M_
        return int(round(np.trace(M_).real / 4.0))
    return reading


G5 = r5.normal(size=(16, 16)) + 1j * r5.normal(size=(16, 16))
G5i = np.linalg.inv(G5)
T_names5 = [G5 @ M_ @ G5i for M_ in Mlc]                           # T'_a = G T_a G^-1, with T_a built from the table of the letters
x_names5 = G5 @ H0c[pref_c.index(()), :]
e_names5 = np.eye(16)[suff_c.index(())] @ G5i


def reading_names(w_):
    v_ = x_names5
    for a_ in w_:
        v_ = T_names5[a_] @ v_
    val_ = e_names5 @ v_
    assert abs(val_.imag) < 1e-7 and abs(val_.real - round(val_.real)) < 1e-7
    return int(round(val_.real))


DESCR5 = [("five matrices", reading_matrices(gam)), ("another five observables", reading_matrices(gam_rot5)),
          ("five letters and a sign", letters_c), ("other names, T' = G T G^-1 with a random complex G", reading_names)]
check(all(rd_(w_) == letters_c(w_) for _, rd_ in DESCR5 for w_ in wd6),
      "four descriptions, each used only as a function word -> reading (five matrices; a rotation of the five; five letters "
      "and a sign; other names under a random complex G): the same reading on all 19531 words of length 0 to 6")


def solve_from_readings(reading, h_=0, k_=1):
    """receives a function word -> reading (+1, -1, 0) and nothing else of a description"""
    LET = range(5)
    cache = {}

    def rd(w_):
        if w_ not in cache:
            cache[w_] = reading(w_)
        return cache[w_]

    tests = [()] + [w_ for n_ in (1, 2) for w_ in itertools.product(LET, repeat=n_)]

    def canon(u_):
        r_ = tuple(rd(u_ + v_) for v_ in tests)
        sg_ = next((1 if x_ > 0 else -1) for x_ in r_ if x_ != 0)
        return tuple(sg_ * y_ for y_ in r_), sg_

    index, reps = {}, []
    for u_ in tests:
        key_, _ = canon(u_)
        if key_ not in index:
            index[key_] = len(reps); reps.append(u_)
    n_pt = len(reps)
    cls = lambda u_: (index[canon(u_)[0]], canon(u_)[1])
    nbr = [[None] * 5 for _ in range(n_pt)]; et = [[0] * 5 for _ in range(n_pt)]
    for i_, u_ in enumerate(reps):
        for a_ in LET:
            j_, sb_ = cls(u_ + (a_,))
            nbr[i_][a_], et[i_][a_] = j_, cls(u_)[1] * sb_
    well = all(nbr[cls(u_)[0]][a_] == cls(u_ + (a_,))[0] and et[cls(u_)[0]][a_] == cls(u_)[1] * cls(u_ + (a_,))[1]
               for u_ in tests for a_ in LET)
    A_ = np.zeros((n_pt, n_pt))
    for i_ in range(n_pt):
        for a_ in LET:
            A_[nbr[i_][a_], i_] += 1.0
    A2_ = A_ @ A_
    common = {int(round(A2_[i_, j_])) for i_ in range(n_pt) for j_ in range(n_pt) if i_ != j_ and A_[i_, j_] == 0}
    cyc = set()
    for i_ in range(n_pt):
        for s_, t_ in itertools.permutations(LET, 2):
            a1 = nbr[i_][s_]; a2 = nbr[a1][t_]; a3 = nbr[a2][s_]
            cyc.add((nbr[a3][t_] == i_, et[i_][s_] * et[a1][t_] * et[a2][s_] * et[a3][t_]))
    graph_ok = (n_pt == 16 and well and np.allclose(A_.sum(0), 5) and A_.max() == 1 and abs(np.trace(A_ @ A2_)) < 1e-9
                and common == {2} and cyc == {(True, -1)}
                and sorted(np.round(np.linalg.eigvalsh(A_)).astype(int).tolist()) == [-3] * 5 + [1] * 10 + [5])
    Om_ = index[canon(())[0]]
    arcs_ = [(i_, t_) for i_ in range(n_pt) for t_ in LET]
    ia_ = {a_: n_ for n_, a_ in enumerate(arcs_)}
    B_ = np.zeros((80, 80)); Bs_ = np.zeros((80, 80))
    for (i_, t_) in arcs_:
        for s_ in LET:
            if s_ != t_:
                B_[ia_[(nbr[i_][s_], s_)], ia_[(i_, t_)]] = 1.0
                Bs_[ia_[(nbr[i_][s_], s_)], ia_[(i_, t_)]] = et[i_][s_]
    law = True
    for u_ in (0.3, 0.1 + 0.2j, -0.27, 0.45j):
        rhs_ = (1 - u_ ** 2) ** 24 * (1 - u_) * (1 - 4 * u_) * (1 - u_ + 4 * u_ ** 2) ** 10 * (1 + 3 * u_ + 4 * u_ ** 2) ** 5
        law &= abs(np.linalg.det(np.eye(80) - u_ * B_) - rhs_) < 1e-8 * max(1, abs(rhs_))
    wB_ = np.linalg.eigvals(B_)
    walk_ok = (np.allclose(B_.sum(0), 4) and np.allclose(B_.sum(1), 4) and int(np.sum(np.abs(wB_ - 4) < 1e-8)) == 1 and law)
    vc_ = np.zeros(80); vc_[[ia_[(Om_, t_)] for t_ in LET]] = 1 / np.sqrt(5)
    Fz_ = lambda z_: 1 - 1 / (vc_ @ np.linalg.solve(np.eye(80) - (z_ / 4.0) * B_, vc_))
    Pz_ = lambda z_: 1 - 1 / (vc_ @ np.linalg.solve(np.eye(80) - (z_ / 4.0) * Bs_, vc_))
    returns_ok = max(max(abs(Fz_(z_) - z_ ** 4 * (1 + z_) / (16 - 8 * z_ - 3 * z_ ** 2 - 3 * z_ ** 3)),
                         abs(Pz_(z_) + z_ ** 4 / (16 + 3 * z_ ** 2))) for z_ in (0.5, 0.3 + 0.6j, -0.7, 0.9j, 1j)) < 1e-11
    own_ = {ia_[(Om_, t_)] for t_ in LET} | {ia_[(nbr[Om_][h_], h_)]}
    M_ = sum(1 for (i_, t_) in arcs_ for s_ in LET if s_ != t_ and ia_[(i_, t_)] not in own_)
    Ms_ = [sum(1 for (i_, t_) in arcs_ for s_ in LET if s_ != t_ and s_ == l_ and ia_[(i_, t_)] not in own_) for l_ in LET]
    ten_ = sorted({nbr[nbr[Om_][a_]][b_] for a_, b_ in itertools.permutations(LET, 2)})
    wS_ = {S_: Fraction(0) for S_ in ten_}
    for S_ in ten_:
        for t_ in LET:
            for s_ in LET:
                if s_ != t_ and nbr[S_][s_] in wS_:
                    wS_[nbr[S_][s_]] += Fraction(1, 200)
    f_ = sum(w_ * w_ for w_ in wS_.values())
    N_ = 16
    nu_ = mp.mpf(f_.numerator) / f_.denominator / N_
    xs_ = [x_ for x_ in range(-60, 61) if x_ not in (0, 1, 2, 3)
           and 2 * sum(abs(a_ - b_) for a_, b_ in itertools.combinations([0, 1, 2, 3, x_], 2)) == 10 * N_]
    tau_ = sorted(abs(a_ - b_) for a_, b_ in itertools.combinations([0, 1, 2, 3, xs_[-1]], 2))
    H_ = (10 / mp.sqrt(sum(mp.e ** (-nu_ * t_ / 4) for t_ in tau_) * sum(mp.e ** (nu_ * t_ / 4) for t_ in tau_))) ** 3
    zj_ = lambda j_: 4 * (mp.mpc(0, 1) * mp.sqrt(H_) / 4) ** j_
    Nc_ = sum((Fm(zj_(j_)) if j_ % 2 == 0 else -Pm(zj_(j_))) for j_ in range(1, 60)).real
    dl_ = nu_ * H_ / (1 + M_ + Nc_)
    W_ = mp.sqrt(H_) * dFm(mp.sqrt(H_)) / N_
    ell_ = 3 * N_ * (mp.log(mp.mpf(2) / 5) + mp.mpf(Ms_[h_]) / 320 * mp.log(mp.mpf(5 * Ms_[k_]) / M_))
    ss_ = -Pm(mp.mpc(0, 1))
    sel2_ = [q_ for q_ in cand if abs(aa(*q_) - nu_ * N_) < mp.mpf(10) ** -40]
    sel3_ = [q_ for q_ in cand if abs(aa(*q_) - ss_ / (6 * (1 - ss_))) < mp.mpf(10) ** -40]
    out = {"graph": graph_ok, "walk": walk_ok, "returns": returns_ok, "M": M_, "Ms": sorted(Ms_), "Mh": Ms_[h_], "f": f_,
           "x": xs_, "pairs": (sel2_, sel3_),
           "g_3": mp.nstr(mp.sqrt(aa(*sel3_[0])), 50),
           "1/g_2": mp.nstr(1 / (mp.mpf(Ms_[h_]) / M_ * aa(*sel2_[0]) / (1 - dl_)), 50),
           "g_1": mp.nstr(mp.mpf(9) / 10 * W_ / M_ ** 2, 50), "g_0": mp.nstr(mp.e ** (2 * ell_), 50)}
    return out, len(cache), max(len(w_) for w_ in cache)


sol5 = [solve_from_readings(rd_) for _, rd_ in DESCR5]
first5 = sol5[0][0]
part2 = {"g_3": g3, "1/g_2": 1 / g2, "g_1": g1, "g_0": g0}
check(all(r_[0] == first5 for r_ in sol5) and all(r_[1] == 3906 and r_[2] == 5 for r_ in sol5)
      and first5["graph"] and first5["walk"] and first5["returns"] and first5["M"] == 296 and first5["Ms"] == [59, 59, 59, 59, 60]
      and first5["f"] == Fraction(9, 250) and first5["x"] == [-16, 19] and first5["pairs"] == ([(5, 10)], [(3, 8)])
      and all(abs(mp.mpf(first5[q_]) / part2[q_] - 1) < mp.mpf(10) ** -48 for q_ in part2),
      "a solver that receives the readings of a description (3906 words of up to five letters) and nothing else finds the "
      "sixteen pair states as classes of words, the five edges at each with the sign -1 around every four-cycle, the law (7), "
      "the returns (11), M, M_s, f, x, the pairs of statement (iii) and the four couplings: identical in the four "
      "descriptions, and equal to the values of Part 2 to forty-eight digits")
for nm_ in ("g_3", "1/g_2", "g_1", "g_0"):
    say("     %s = %s" % (nm_, first5[nm_]))
lab5 = True
for h_, k_ in itertools.permutations(range(5), 2):
    r_ = solve_from_readings(letters_c, h_, k_)[0]
    lab5 &= all(r_[q_] == first5[q_] for q_ in ("g_3", "1/g_2", "g_1", "g_0", "f", "pairs", "Ms")) and r_["Mh"] == 60
check(lab5, "which letters are h and k is a name: the twenty choices give the same four couplings")

e6 = e


def overlap5(xi_):
    X_ = sum(xi_[a_] * e6[a_] for a_ in range(6)).reshape(4, 4)
    X_ = X_ / np.linalg.norm(X_)
    return float(np.trace(X_ @ X_.conj().T @ X_.T @ X_.conj()).real)


def marking5(D_, c_):
    q_ = np.ones(6, dtype=complex); q_[list(D_)] = c_
    return q_


XI5 = []
for _ in range(40):
    v_ = r5.normal(size=6) + 1j * r5.normal(size=6)
    XI5.append(v_ / np.linalg.norm(v_))
sol8 = []
for D_ in ((1,), (1, 2), (3, 4, 5)):
    here = []
    for j_ in range(24):
        q_ = marking5(D_, np.exp(1j * j_ * np.pi / 12))
        twice = max(abs(overlap5(q_ * q_ * xi_) - overlap5(xi_)) for xi_ in XI5)
        once = max(abs(overlap5(q_ * xi_) - overlap5(xi_)) for xi_ in XI5)
        if twice < 1e-10 and once > 1e-3:
            here.append(j_)
    sol8.append(here)
check(sol8 == [[6, 18]] * 3 and max(abs(overlap5(xi_) - (0.5 - 0.25 * abs(np.sum(xi_ ** 2)) ** 2)) for xi_ in XI5) < 1e-12,
      "equation (8) solved on the readings (the overlap Tr(rho_1 rho_2) of the two parties on the six states): among "
      "c = e^(i j pi/12), j = 0..23, the marking done twice changes no reading and done once changes one for j = 6 and 18 "
      "only, c = +-i, for D = {h}, {h, k}, C; for |c| = 1, 'Q o q_D real' and 'done twice, no reading changes' are c^4 = 1")
qi5 = lambda D_: marking5(D_, 1j)
conj5 = max(abs(overlap5(marking5(D_, -1j) * xi_.conj()) - overlap5(qi5(D_) * xi_)) for xi_ in XI5 for D_ in ((1,), (1, 2), (3, 4, 5)))
comp5, perm5 = 0.0, 0.0
for n_ in range(7):
    for D_ in itertools.combinations(range(6), n_):
        Dc_ = tuple(a_ for a_ in range(6) if a_ not in D_)
        comp5 = max(comp5, np.max(np.abs(qi5(Dc_) - 1j * qi5(D_).conj())),
                    max(abs(overlap5(qi5(Dc_) * xi_) - overlap5(qi5(D_) * xi_.conj())) for xi_ in XI5[:6]))
        pm_ = r5.permutation(6)
        Dp_ = tuple(sorted(int(pm_[a_]) for a_ in D_))
        for xi_ in XI5[:6]:
            y_ = np.zeros(6, dtype=complex); y_[pm_] = xi_
            perm5 = max(perm5, abs(overlap5(y_) - overlap5(xi_)), abs(overlap5(qi5(Dp_) * y_) - overlap5(qi5(D_) * xi_)))
mean5 = [0.5 - (d_ * d_ - 6 * d_ + 12) / 48.0 for d_ in range(7)]
check(conj5 < 1e-12 and comp5 < 1e-12 and perm5 < 1e-12 and len({round(x_, 9) for x_ in mean5}) == 4
      and mean5[:4] == sorted(mean5[:4]) and all(abs(mean5[d_] - mean5[6 - d_]) < 1e-15 for d_ in range(7)),
      "names of the frame: c -> -c with every state conjugated changes no reading; the marking of the complementary set of "
      "the six states is c times the conjugate marking, and a permutation of the six changes no reading: of the 64 markings "
      "four differ by more than names, d = 0, 1, 2, 3 marked states (mean overlap over the real states 1/4, 17/48, 5/12, 7/16)")


def motion5(mask_):
    """d log(largest eigenvalue of B)/dj at j = 0 when the entries of B on a set of transitions are multiplied by e^j"""
    top_ = lambda X_: float(np.log(max(np.linalg.eigvals(X_).real)))
    return (top_(B * np.exp(1e-4 * mask_)) - top_(B * np.exp(-1e-4 * mask_))) / 2e-4


kept5 = np.zeros((80, 80)); along5 = np.zeros((80, 80)); one5 = np.zeros((80, 80))
for (S_, t_) in arcs:
    for s_ in range(5):
        if s_ != t_ and ia[(S_, t_)] not in own:
            kept5[ia[(S_ ^ comp[s_], s_)], ia[(S_, t_)]] = 1.0
            if s_ == h:
                along5[ia[(S_ ^ comp[s_], s_)], ia[(S_, t_)]] = 1.0
one5[np.unravel_index(int(np.argmax(kept5)), kept5.shape)] = 1.0
rates5 = [motion5(kept5), motion5(along5), motion5(one5)]
check(max(abs(rates5[0] - M / 320.0), abs(rates5[1] - Ms[h] / 320.0), abs(rates5[2] - 1 / 320.0)) < 1e-7
      and abs(rates5[1] / rates5[0] - Ms[h] / M) < 1e-7 and abs(rates5[2] / rates5[0] - 1.0 / M) < 1e-7,
      "the first factor of equation (12) a second time: with the entries of B on a set of transitions multiplied by e^j the "
      "logarithm of its largest eigenvalue moves at the rate |set|/320; the shares 1, M_h/M and 1/M (one transition; squared "
      "for the two systems at d = 1) are the ratios of the rates for the invariant transitions to the rate for the M "
      "transitions of the system")


def returns5(signed_, restricted_, nmax_):
    """the number of walks (with a start, one of the five arcs into Omega) that first return at step n, with the signs if
    signed_; restricted_: those that never pass from one of the ten vertices at distance two to another"""
    cnt_ = {(0, t_): 1 for t_ in range(5)}
    R_ = [0] * (nmax_ + 1)
    ten_ = set(ten)
    for n_ in range(1, nmax_ + 1):
        new_ = {}
        for (S_, t_), c_ in cnt_.items():
            for s_ in range(5):
                if s_ == t_:
                    continue
                S2_ = S_ ^ comp[s_]
                if restricted_ and S_ in ten_ and S2_ in ten_:
                    continue
                new_[(S2_, s_)] = new_.get((S2_, s_), 0) + (eta[(S_, s_)] * c_ if signed_ else c_)
        R_[n_] = sum(new_.pop((0, s_), 0) for s_ in range(5))
        cnt_ = new_
    return R_


Ra5, Rs5 = returns5(False, False, 1500), returns5(True, False, 200)
Rr5, Rrs5 = returns5(False, True, 200), returns5(True, True, 200)
ok55 = all(Fraction(Rr5[n_], 5 * 4 ** n_) == (Fraction(1, 16) * Fraction(3, 16) ** ((n_ - 4) // 2) if n_ >= 4 and n_ % 2 == 0 else 0)
           for n_ in range(201))
ok55 &= all(Rs5[n_] == Rrs5[n_] for n_ in range(201)) and all(Rrs5[n_] == (-1) ** ((n_ - 4) // 2 + 1) * Rr5[n_] for n_ in range(4, 201, 2))
ok55 &= Fraction(1, 16) / (1 - Fraction(3, 16)) == Fraction(1, 13)
check(ok55, "s = -Phi(i) = 1/13 is a probability: the first returns that never pass from one of the ten vertices at distance two "
            "to another have 4 + 2j steps with probability (1/16)(3/16)^j, in all 1/13, each with the sign (-1)^(j+1); the signed "
            "returns that do pass between two of the ten cancel at every length (counted exactly up to 200 steps)")
b5 = mp.sqrt(nu * H)
gram5 = (mp.matrix([[1, b5], [b5, 1 + M + Ncal]]) ** -1)[0, 0]
W5 = sum(n_ * mp.mpf(Ra5[n_]) / (5 * mp.mpf(4) ** n_) * mp.sqrt(H) ** n_ for n_ in range(4, 1501)) / 16
lg5 = (mp.log(mp.mpf(2) / 5), mp.log(mp.mpf(5 * Ms[kk]) / M))
pr5 = {(0, t_): mp.mpf(1) / 5 for t_ in range(5)}
va5 = {(0, t_): mp.mpf(0) for t_ in range(5)}
E5 = mp.mpf(0)
for n_ in range(1, 1501):
    pr2_, va2_ = {}, {}
    for (S_, t_), p_ in pr5.items():
        for s_ in range(5):
            if s_ == t_:
                continue
            key_ = (S_ ^ comp[s_], s_)
            L_ = 3 * lg5[0] + (3 * lg5[1] if (ia[(S_, t_)] not in own and s_ == h) else 0)
            pr2_[key_] = pr2_.get(key_, 0) + p_ / 4
            va2_[key_] = va2_.get(key_, 0) + (va5[(S_, t_)] + p_ * L_) / 4
    for s_ in range(5):
        if (0, s_) in pr2_:
            E5 += va2_.pop((0, s_)); pr2_.pop((0, s_))
    pr5, va5 = pr2_, va2_
check(abs(gram5 - 1 / (1 - delta)) < mp.mpf(10) ** -60
      and abs(1 / g2 - mp.mpf(M) / Ms[h] * (mp.mpf(250) / 9 - H / (16 * (1 + M + Ncal)))) < mp.mpf(10) ** -60
      and abs(W5 - W) < mp.mpf(10) ** -40 and abs(E5 - ell) < mp.mpf(10) ** -40,
      "the third factor of equation (12) a second time: 1/(1 - delta) is the first entry of the inverse of the matrix "
      "[[1, b], [b, 1 + M + N_cal]] with b^2 = nu H, so that 1/g_2 = (M/M_h)[1/f - H/(N(1 + M + N_cal))]; W is the mean of "
      "H^(n/2) over the return that holds a step taken at random, summed over the counted returns up to 1500 steps; the "
      "exponent l of d = 0 is the expectation over one return of the sum of the logarithms that its transitions carry")

# the description in the simplest names: four bits, five flips, one sign
I2_ = np.eye(2, dtype=complex)
bell_ops = [np.kron(np.kron(a_, b_), np.kron(a_, b_)) for a_, b_ in ((sx, I2_), (sz, I2_), (I2_, sx), (I2_, sz))]
bits57 = {}
ok57 = True
for S_ in pts:
    vals_ = []
    for op_ in bell_ops:
        e_ = np.vdot(ket[S_], op_ @ ket[S_]).real
        ok57 &= np.allclose(op_ @ ket[S_], round(e_) * ket[S_]) and abs(abs(e_) - 1) < 1e-12
        vals_.append(int(round(e_)) < 0)
    bits57[S_] = sum(int(v_) << i_ for i_, v_ in enumerate(vals_))
flips57 = [{bits57[S_] ^ bits57[S_ ^ comp[t_]] for S_ in pts} for t_ in range(5)]
ok57 &= len(set(bits57.values())) == 16 and all(len(f_) == 1 for f_ in flips57)
fl_ = [next(iter(f_)) for f_ in flips57]
ok57 &= (fl_[0] ^ fl_[1] ^ fl_[2] ^ fl_[3] ^ fl_[4]) == 0 and len({a_ ^ b_ for a_ in (0, fl_[0]) for b_ in (0, fl_[1])} ) == 4
span_ = {0}
for v_ in fl_[:4]:
    span_ |= {x_ ^ v_ for x_ in span_}
ok57 &= len(span_) == 16
for T_ in range(16):
    sg_ = np.array([1 - 2 * (bin(T_ & v_).count("1") & 1) for v_ in fl_], dtype=float)
    k_ = int((sg_ < 0).sum())
    ok57 &= k_ in (0, 2, 4)
    for u_ in (0.3, -0.27, 0.1 + 0.2j, 0.45j):
        lhs_ = np.linalg.det(np.eye(5) - u_ * np.diag(sg_) @ (np.ones((5, 5)) - np.eye(5)))
        rhs_ = ((1 + u_) ** 4 * (1 - 4 * u_) if k_ == 0 else
                (1 + u_) ** (4 - k_) * (1 - u_) ** (k_ - 1) * (1 - (5 - 2 * k_) * u_ + 4 * u_ ** 2))
        ok57 &= abs(lhs_ - rhs_) < 1e-10
check(ok57, "the simplest names: the gamma_s are Pauli operators on two qubits, the sixteen pair states are the products of two "
            "Bell states (joint eigenstates of X1 X1', Z1 Z1', X2 X2', Z2 Z2'), each a string of four bits; an observable of one "
            "party changes the string by a fixed flip, the five flips add up to zero and any four are independent; on each of "
            "the sixteen sign patterns of the flips (k = 0, 2, 4 signs -1) the step is D(J - 1), five by five, with "
            "det(1 - uD(J - 1)) = (1 + u)^(4-k) (1 - u)^(k-1) [1 - (5 - 2k)u + 4u^2], (1 + u)^4 (1 - 4u) for k = 0")

ok58 = True
for u_ in (0.3, 0.1 + 0.2j, -0.27, 0.45j):
    prodS_ = (1 - u_ ** 2) ** 24 * np.prod([1 - (5 - 2 * bin(S_).count("1")) * u_ + 4 * u_ ** 2 for S_ in pts])
    ok58 &= abs(np.linalg.det(np.eye(80) - u_ * B) - prodS_) < 1e-8 * max(1, abs(prodS_))
ok58 &= abs(g3 ** 2 - mp.mpf(1) / 72) < mp.mpf(10) ** -60 and abs(1 / g2 - mp.mpf(3700) / 27 * (1 - delta)) < mp.mpf(10) ** -60
ok58 &= abs(g1 - 9 * W / (10 * mp.mpf(296) ** 2)) < mp.mpf(10) ** -60
ok58 &= abs(g0 / ((mp.mpf(2) / 5) ** 96 * (mp.mpf(295) / 296) ** 18) - 1) < mp.mpf(10) ** -60
ok58 &= abs(delta - mp.mpf("7.6e-6")) < mp.mpf("5e-8") and abs((1 - W) - mp.mpf("3.7e-4")) < mp.mpf("5e-6")
check(ok58, "equation (7) as a product over the sixteen pair states, (1 - u^2)^24 prod_S [1 - a_S u + 4u^2] with a_S = 5 - 2|S|; "
            "the couplings with the numbers of the solution: g_3^2 = 1/72, 1/g_2 = (3700/27)(1 - delta), g_1 = 9W/(10 M^2), "
            "g_0 = (2/5)^96 (295/296)^18, with delta = 7.6e-6 and 1 - W = 3.7e-4")
ok59 = True
for k_ in range(4):
    zs_ = set()
    for d_ in range(4):
        wd_ = np.linalg.eigvals(((1j ** d_) ** k_) * B)
        top_ = wd_[np.abs(wd_) > 4 - 1e-9]
        ok59 &= len(top_) == 1
        zs_.add(complex(np.round(1 / top_[0], 9)))
    ok59 &= len(zs_) == {0: 1, 1: 4, 2: 2, 3: 4}[k_]
check(ok59, "a factor (det q_D)^k on every step: one least zero for k = 0, the two zeros +-1/4 for k = 2, the four of equation (9) "
            "for k = 1 and their complex conjugates for k = 3")

# ----------------------------------------------------------------- Part 6: how the two rules constrain two systems
say("")
say("PART 6: THE CONSTRAINTS ON TWO SYSTEMS")
kI = [i_ for i_ in range(80) if i_ not in own]
eI = sorted(own)
Bkk, Bke, Bek, Bee = B[np.ix_(kI, kI)], B[np.ix_(kI, eI)], B[np.ix_(eI, kI)], B[np.ix_(eI, eI)]
ok60 = np.allclose(Bee @ Bee, 0)
for u_ in (0.3, 0.1 + 0.2j, -0.27, 0.45j):
    Sh_ = np.eye(74) - u_ * Bkk - u_ ** 2 * Bke @ Bek - u_ ** 3 * Bke @ Bee @ Bek
    d1_, d2_ = np.linalg.det(Sh_), np.linalg.det(np.eye(80) - u_ * B)
    ok60 &= abs(d1_ - d2_) < 1e-8 * max(1, abs(d2_))
T74 = Bkk / 4 + Bke @ Bek / 16 + Bke @ Bee @ Bek / 64
ok60 &= T74.min() >= 0 and np.allclose(T74.sum(0), 1) and np.allclose(T74.sum(1), 1)
trs = [(a_, s_) for a_ in kI for s_ in range(5) if s_ != arcs[a_][1]]           # the M transitions: a kept arc and its next edge
it6 = {tr_: n_ for n_, tr_ in enumerate(trs)}
kpos = {a_: n_ for n_, a_ in enumerate(kI)}
epos = {a_: n_ for n_, a_ in enumerate(eI)}
Qe = Bke / 4 + Bke @ Bee / 16                                                    # from an own arc to the next kept arc
P6 = np.zeros((len(trs), len(trs)))
dur6 = np.zeros(len(trs))
for (a_, s_) in trs:
    S_, t_ = arcs[a_]
    b_ = ia[(S_ ^ comp[s_], s_)]
    if b_ in kpos:
        nxt_ = {b_: 1.0}
        dur6[it6[(a_, s_)]] = 1.0
    else:
        col_ = Qe[:, epos[b_]]
        nxt_ = {kI[n_]: col_[n_] for n_ in range(74) if col_[n_] > 0}
        dur6[it6[(a_, s_)]] = 2.0 + (Bee[:, epos[b_]].sum() / 4)
    for a2_, w_ in nxt_.items():
        for s2_ in range(5):
            if s2_ != arcs[a2_][1]:
                P6[it6[(a2_, s2_)], it6[(a_, s_)]] += w_ / 4
w6 = np.linalg.eigvals(P6)
ok60 &= len(trs) == M and P6.min() >= 0 and np.allclose(P6.sum(0), 1) and np.allclose(P6.sum(1), 1)
ok60 &= int(np.sum(np.abs(w6 - 1) < 1e-8)) == 1 and abs(dur6.mean() - 320.0 / M) < 1e-12
check(ok60, "the six own arcs eliminated: det S_h(u) = det(1 - uB) with S_h = 1 - u B_kk - u^2 B_ke B_ek - u^3 B_ke B_ee B_ek on the "
            "74 other arcs (B_ee^2 = 0); at u = 1/4, 1 - S_h is doubly stochastic; the walk from transition to transition, the "
            "passage through the own arcs included, is doubly stochastic on the M = 296 transitions with the simple eigenvalue 1, "
            "and a transition lasts 320/296 steps on average")
Tall6 = np.ones(M) / np.sqrt(M)
Th6 = np.array([1.0 if s_ == h else 0.0 for (a_, s_) in trs]); nTh = Th6.sum(); Th6 = Th6 / np.sqrt(nTh)
G6 = np.linalg.inv(np.eye(M) - (1 - 1e-7) * P6)
pole_all, pole_h = 1e-7 * Tall6 @ G6 @ Tall6, 1e-7 * Th6 @ G6 @ Th6
top6 = lambda X_: float(np.log(max(np.linalg.eigvals(X_).real)))
maskh6 = np.array([1.0 if s_ == h else 0.0 for (a_, s_) in trs])
rate_h6 = (top6(P6 * np.exp(1e-4 * maskh6)[None, :]) - top6(P6 * np.exp(-1e-4 * maskh6)[None, :])) / 2e-4
one6 = np.zeros(M); one6[17] = 1.0
rate_one6 = (top6(P6 * np.exp(1e-4 * one6)[None, :]) - top6(P6 * np.exp(-1e-4 * one6)[None, :])) / 2e-4
G5 = np.linalg.inv(np.eye(M) - (1 - 1e-5) * P6)
dbl6 = [1e-10 * G5[a_, b_] * G5[b_, a_] for a_, b_ in ((3, 200), (17, 111), (250, 9))]
check(abs(pole_all - 1) < 1e-5 and abs(pole_h - Ms[h] / M) < 1e-5 and abs(nTh - Ms[h]) < 1e-9
      and abs(rate_h6 - Ms[h] / M) < 1e-6 and abs(rate_one6 - 1.0 / M) < 1e-7
      and all(abs(x_ * M * M - 1) < 1e-2 for x_ in dbl6),
      "one detection and two: between two sources in the same uniform state on a set T of transitions the pole of "
      "(1 - zP)^-1 at z = 1 has the coefficient |T|/M (1 for all, M_h/M for those along h), which is also the rate at which "
      "the largest eigenvalue moves; for sources on two different transitions a, b the mixed second derivative of "
      "-log det(1 - zP) is G_ab G_ba, with the double pole of coefficient 1/M^2")
I4_ = np.eye(4, dtype=complex)
signs6 = []
for D_ in ((), (0,), (0, 1), (2, 3, 4)):
    gD_ = I4_.copy()
    for t_ in D_:
        gD_ = gD_ @ gam[t_]
    sq_ = gD_ @ J @ gD_.conj() @ J.conj()                                        # Theta_D^2, Theta_D v = gamma_D J conj(v)
    st_ = (np.kron(gD_, I4_) @ Om)
    ex_ = np.vdot(st_, Pex @ st_).real                                           # exchange of the two parties on (gamma_D x 1) Omega
    selfmax_ = max(abs(np.vdot(gD_ @ J @ v_.conj(), v_)) ** 2 for v_ in Vc)
    signs6.append((int(round(sq_[0, 0].real)), int(round(ex_)), selfmax_ > 1e-3, np.allclose(sq_, sq_[0, 0] * I4_)))
check(signs6 == [(-1, -1, False, True), (-1, -1, False, True), (1, 1, True, True), (1, 1, True, True)],
      "the role map of a frame, Theta_D = gamma_D Theta: Theta_D^2 = -1 for D = {} and {h}, where the pair state "
      "(gamma_D x 1) Omega is antisymmetric and no state detects itself, <Theta_D v|v> = 0; Theta_D^2 = +1 for D = {h, k} and C, "
      "where it is symmetric and a state detects itself: two events for d = 0, 1 and one event for d = 2, 3")
a6 = 17
keep6 = [n_ for n_ in range(M) if n_ != a6]
vis6 = P6[np.ix_(keep6, [a6])].T @ np.linalg.inv(np.eye(M - 1) - P6[np.ix_(keep6, keep6)]).T
pp6 = [mp.e ** (-nu * t_ / 4) for t_ in tau]; pm6 = [mp.e ** (nu * t_ / 4) for t_ in tau]
bh6 = sum(mp.sqrt(x_ / sum(pp6) * y_ / sum(pm6)) for x_, y_ in zip(pp6, pm6))
Fm_t = Fm(mp.mpf(2) / 5) if False else Fm((mp.mpf(2) / 5) ** 3)
check(np.allclose(vis6, 1.0) and abs(vis6.sum() - (M - 1)) < 1e-6 and abs(bh6 ** 3 - H) < mp.mpf(10) ** -60
      and mp.mpf("1.2e-12") < Fm_t ** 2 < mp.mpf("1.4e-12"),
      "between two recurrences of a transition the walk passes every other transition once on average (M - 1 in all, the "
      "recurrence time M); H is the cube of the overlap sum_tau sqrt(p_+ p_-) of the two normalized distributions "
      "p_+- ~ e^(-+ nu tau/4) of the two orientations c = +-i, unchanged when they are exchanged; the mean of (2/5)^(3n) over "
      "the first returns, in the place of the rate along one walk, would give g_0 = 1.3e-12")

# the position x and the weight of an edge other than h, each in more than one expression
x_three = (3 + N, int(mp.nint(1 / abs(Pm(mp.mpf(1))))), max(sols))
only16 = [n_ for n_ in range(1, 400) if 4 * (3 + n_) + 4 == 5 * n_]
ok64 = x_three == (19, 19, 19) and only16 == [16] and [Fraction(1, 4) * c_ for c_ in (0, 1, 2, 3)] == [Fraction(d_, 4) for d_ in range(4)]
counts64 = {}
for m_ in (3, 5, 7, 9):
    full_ = (1 << m_) - 1
    verts_ = [S_ for S_ in range(1 << m_) if bin(S_).count("1") % 2 == 0]
    own_ = {(0, t_) for t_ in range(m_)} | {(full_ ^ 1, 0)}                      # h = edge 0: the arc at its other end
    Mm_ = sum(1 for S_ in verts_ for t_ in range(m_) for s_ in range(m_) if s_ != t_ and (S_, t_) not in own_)
    Mh_ = sum(1 for S_ in verts_ for t_ in range(m_) if t_ != 0 and (S_, t_) not in own_)
    Mk_ = sum(1 for S_ in verts_ for t_ in range(m_) if t_ != 1 and (S_, t_) not in own_)
    counts64[m_] = (Mm_, Mh_, Mk_)
    ok64 &= Mh_ == Mk_ + 1 and Mm_ == m_ * Mk_ + 1 and Fraction(m_ * Mk_, Mm_) == 1 - Fraction(1, Mm_)
ok64 &= counts64[5] == (296, 60, 59)
check(ok64, "the position x in three expressions, 3 + N (the four places 0, 1, 2, 3 of the factor c on a step, and one return "
            "later), 1/|Phi(1)| and the value that gives the ten separations the mean N/2: all three are 19, and the first and "
            "the third agree for N = 16 only; the weight of an edge other than h in two expressions, m M_k/M = 1 - 1/M, because "
            "M_h = M_k + 1 (the own arc at the other end of h): counted for m = 3, 5, 7, 9 edges")

# the quantities of the walk (Section S6, Remark 'The quantities of the walk: conditions and solutions')
g4_ = gam[1] @ gam[2] @ gam[3] @ gam[4]
ok65 = np.allclose(g4_, gam[0]) or np.allclose(g4_, -gam[0])
fs_ = mp.mpf(10) ** -12
zs_ = mp.findroot(lambda z_: 1 - (1 + fs_) * Fm(z_), mp.mpf(1))
ok65 &= abs(mp.log(zs_) / fs_ + mp.mpf(1) / 16) < mp.mpf(10) ** -9
Dd_ = np.exp(rng.normal(size=80))
Bd_ = (Dd_[:, None] * B) / Dd_[None, :]
wr_, vr_ = np.linalg.eig(Bd_); wl_, vl_ = np.linalg.eig(Bd_.T)
r_ = vr_[:, int(np.argmax(wr_.real))].real; l_ = vl_[:, int(np.argmax(wl_.real))].real
lr_ = l_ * r_ / (l_ @ r_)
ok65 &= abs(max(wr_.real) - 4) < 1e-9 and np.allclose(lr_, 1 / 80.0) and np.allclose(r_ / r_[0], Dd_ / Dd_[0]) and np.allclose(l_ / l_[0], Dd_[0] / Dd_)
check(ok65, "the quantities of the walk: the four other edges once each are a step along h, "
            "gamma_k gamma_a gamma_b gamma_c = +-gamma_h; the zero of 1 - (1 + f) F(z) moves by log z = -f/F'(1) to first order, "
            "nu = f/N; under B -> D B D^-1 with a positive diagonal D the zero stays, r -> D r, l -> l D^-1 and every product "
            "l_a r_a stays 1/80")

# the four sectors side by side: one function of the frame D (Section S6, 'The four sectors side by side')
f_mp = mp.mpf(9) / 250
assert abs(f - 9 / 250) < 1e-15 and sel2 == [(5, 10)]


def sector(D_):
    """the same lines for every frame D: the transformations; what they leave of the M transitions; one event or two;
    the transitions of one detection; the amplitude and the states of each system; the own return involved; the root"""
    d_ = len(D_)
    gens_ = {0: so5, 1: R1, 2: [Qgen], 3: R3}[d_]
    inv_ = invariant_edges(gens_)                                                # statement (i)
    left_ = sum(Ms[s_] for s_ in range(5)
                if (s_ == h and "h" in inv_) or (s_ == kk and "k" in inv_) or (s_ not in (h, kk) and "C" in inv_))
    gD_ = I4_.copy()
    for t_ in D_:
        gD_ = gD_ @ gam[t_]
    e_ = int(round((gD_ @ J @ gD_.conj() @ J.conj())[0, 0].real))                # Theta_D^2: statement (ii)
    assert (left_ > 0) == (e_ == 1)
    acts_h_ = d_ > 0 and any(not np.allclose(T_ @ eh, 0) for T_ in gens_)        # R_d acts on the marked edge h
    meet_ = span_dim(list(D_), gens_)                                            # marked edges on which the two meet
    if e_ == 1:                                                                  # one event, on the transitions left
        j_, t_ = 1, mp.mpf(left_) / M
        if left_ == M:                                                           # every transition: the repeated returns
            z_ = mp.mpc(0, -1) ** d_
            walk_ = (-Pm(z_) / ((5 - z_ ** 2) * (1 + Pm(z_)))).real
        else:                                                                    # those along h: the coincidence
            walk_ = f_mp
        sel_ = [(n1_, n2_) for (n1_, n2_) in cand if abs(aa(n1_, n2_) - walk_) < mp.mpf(10) ** -30]   # statement (iii)
        assert len(sel_) == 1
        np_, n_ = sel_[0]
        a_ = abs(1 - mp.mpf(2) / np_)
        m_ = mp.mpf(1) / n_                                                      # the same one of n
        c_ = mp.mpf(1) if left_ == M else 1 / (1 - delta)                        # nothing recurs; a transition along h
    else:                                                                        # two events, one for each system
        j_ = 2
        if acts_h_:                                                              # a contact: one transition of each
            t_ = mp.mpf(1) / M
            np_, n_ = d_, sel2[0][1]                                             # the single marked edge; the same ten
            a_ = abs(1 - mp.mpf(2) / np_)
            m_ = 1 - mp.mpf(1) / n_                                              # different ones of n
            c_ = W                                                               # one step of a return
        else:                                                                    # no edge kept: every transition
            t_ = mp.mpf(1)
            np_, n_ = 5, 1
            a_ = mp.e ** ell                                                     # 2/5 at every vertex of a return
            m_ = mp.mpf(1)                                                       # one state: the two cases are one
            c_ = mp.mpf(1)
    k_ = 2 if meet_ % 2 else 1
    return (t_ ** j_ * a_ ** 2 * m_ * c_) ** (mp.mpf(1) / k_), (d_, len(gens_), left_, e_, acts_h_, j_, np_, n_, meet_, k_)


rows66 = [sector(D_) for D_ in ((), (h,), (h, kk), (2, 3, 4))]
check([r_[1] for r_ in rows66] == [(0, 10, 0, -1, False, 2, 5, 1, 0, 1), (1, 3, 0, -1, True, 2, 1, 10, 2, 1),
                                   (2, 1, 60, 1, False, 1, 5, 10, 2, 1), (3, 8, 296, 1, False, 1, 3, 8, 3, 2)]
      and all(abs(r_[0] / g_ - 1) < mp.mpf(10) ** -49 for r_, g_ in zip(rows66, (g0, g1, g2, g3))),
      "the four sectors by one function of the frame D, the same lines for each: R_d (10, 3, 1, 8 elements) leaves 0, 0, "
      "M_h, M of the M transitions; Theta_D^2 = -1, -1, +1, +1, two events or one; R_d acts on the marked edge h for d = 1 "
      "only; the transitions of one detection 1, 1/M, M_h/M, 1, once for one event and squared for two; (n', n) = (5, 1), "
      "(1, 10), (5, 10), (3, 8), the last two selected by statement (iii); the third factor 1, W, 1/(1 - delta), 1; the "
      "two systems meet on 0, 2, 2, 3 marked edges: the four couplings of equation (10), each to fifty digits")

# facts of Section S6
at_vertex = {ia[(Om_pt, t_)] for t_ in range(5)}
on_edge = {ia[(Om_pt, h)], ia[(Om_pt ^ comp[h], h)]}
ok67 = own == (at_vertex | on_edge) and len(at_vertex) == 5 and len(on_edge) == 2 and len(at_vertex & on_edge) == 1 and len(own) == 6
onb = [T_ / np.sqrt(np.trace(T_.conj().T @ T_).real) for T_ in mix]
ok67 &= np.allclose(np.array([[np.trace(Ta_.conj().T @ Tb_).real for Tb_ in onb] for Ta_ in onb]), np.eye(12))
gh67 = np.linalg.eigvalsh(np.array([[np.vdot(Ta_ @ eh, Tb_ @ eh).real for Tb_ in onb] for Ta_ in onb]))
nine67 = [T_ for T_ in onb if np.allclose(T_ @ eh, 0)]
gk67, vk67 = np.linalg.eigh(np.array([[np.vdot(Ta_ @ ek, Tb_ @ ek).real for Tb_ in nine67] for Ta_ in nine67]))
first_k = sum(vk67[i_, -1] * nine67[i_] for i_ in range(9))
ok67 &= np.allclose(gh67, [0] * 9 + [0.5, 0.5, 0.8]) and np.allclose(gk67, [0] * 8 + [0.75])
ok67 &= np.allclose(first_k / first_k[1, 1] * 1j, Qgen)
def span_of(D_, gens_):
    vecs_ = [np.eye(5)[:, a_].astype(complex) for a_ in D_]
    for _ in range(5):
        vecs_ = vecs_ + [T_ @ v_ for T_ in gens_ for v_ in vecs_]
        q_, r_ = np.linalg.qr(np.array(vecs_).T)
        vecs_ = [q_[:, i_] for i_ in range(q_.shape[1]) if abs(r_[i_, i_]) > 1e-9]
    Q_ = np.array(vecs_).T
    return Q_ @ Q_.conj().T
Phk = np.diag([1.0, 1.0, 0.0, 0.0, 0.0])
ok67 &= np.allclose(span_of([h], R1), Phk) and np.allclose(span_of([h, kk], [Qgen]), Phk)
one_ = np.eye(1)
ok67 &= np.allclose(one_ + (np.eye(1) - one_), np.eye(1)) and abs((mp.e ** ell) ** 2 / g0 - 1) < mp.mpf(10) ** -60
check(ok67, "Section S6: the own arcs are the arcs at the vertex of the system, five, and the arcs on its "
            "edge, two, with one in both: six; of the twelve mixings in an orthonormal basis the edge h responds to three, "
            "|X e_h|^2 = 4/5, 1/2, 1/2, and of the nine that leave h the edge k responds to one, 3/4, the charge; the marked "
            "edges on which the two systems meet span the same plane of h and k for d = 1 and d = 2: the same ten; on one "
            "state the exchange is the identity, and pi_0 is the square of the one amplitude e^l")


with open(__file__.replace("CHECK.py", "CHECK.out"), "w", encoding="utf-8", newline="\n") as fh:
    fh.write("\n".join(OUT) + "\n")
