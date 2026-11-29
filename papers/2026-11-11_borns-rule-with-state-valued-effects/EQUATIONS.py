# -*- coding: utf-8 -*-
"""EQUATIONS.py -- every equation and every number of the article
"Born's rule with state-valued effects and the coupling constants of the four interactions",
checked in the order of the text.

The program starts from five explicit 4 x 4 matrices and the antiunitary conjugation, builds the sixteen pair states, the
step operator on the eighty states, the first returns and the system at rest, and checks each displayed equation of the
main text and each formula of Methods 1 to 8; the constants are evaluated at 100 digits and compared with the measured
values (CODATA 2022, Particle Data Group), which are typed in below.  Each check prints the equation it belongs to.

Run:  python -I -B EQUATIONS.py        (numpy, scipy, sympy, mpmath; about one minute)
"""
import itertools as it, math
import numpy as np, sympy as sp, mpmath as mp
mp.mp.dps = 110
rng = np.random.default_rng(1)
ok = []


def check(tag, name, cond):
    ok.append(bool(cond)); print('  [%s] (%s) %s' % ('ok' if cond else 'FAIL', tag, name))


sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1, -1]).astype(complex); I2 = np.eye(2)
kron = np.kron
g = [kron(sx, I2), kron(sy, I2), kron(sz, sx), kron(sz, sy), kron(sz, sz)]
I4 = np.eye(4)
J = g[1] @ g[3]                                           # Theta v = J conj(v)
Theta = lambda v: J @ v.conj()
print('eq. (1)')
a, b = rng.normal(size=4) + 1j * rng.normal(size=4), rng.normal(size=4) + 1j * rng.normal(size=4)
a /= np.linalg.norm(a); b /= np.linalg.norm(b)
ra, rb = np.outer(a, a.conj()), np.outer(b, b.conj())
SW = np.zeros((16, 16))
for i in range(4):
    for j in range(4):
        SW[4 * j + i, 4 * i + j] = 1
check('1', 'Tr(rho_A rho_B) = Tr[P(rho_A x rho_B)] = |<a|b>|^2', abs(np.trace(ra @ rb) - np.trace(SW @ kron(ra, rb))) < 1e-12 and abs(np.trace(ra @ rb) - abs(np.vdot(a, b)) ** 2) < 1e-12)

print('eq. (2)')
check('2', 'J antisymmetric, J conj(J) = -1, and <Theta v|v> = 0 on random states', np.allclose(J.T, -J) and np.allclose(J @ J.conj(), -I4)
      and all(abs(np.vdot(Theta(v), v)) < 1e-12 for v in rng.normal(size=(20, 4)) + 1j * rng.normal(size=(20, 4))))
v1 = np.array([1, 0, 0], complex); v2 = np.array([1, 1j, 0], complex) / math.sqrt(2)
check('2', 'Theta^2 = +1 (J = 1): |<Theta v|v>| takes the values 1 and 0 (dimension at least two)', abs(abs(np.vdot(v1.conj(), v1)) - 1) < 1e-12 and abs(np.vdot(v2.conj(), v2)) < 1e-12)

print('eq. (3)')
# traceless Hermitian operators commuting with Theta: X = J conj(X) J^-1
basis = []
for i in range(4):
    for j in range(4):
        for ph in (1, 1j):
            E = np.zeros((4, 4), complex); E[i, j] = ph; basis.append(E)
rows = []
for E in basis:
    rows.append(np.concatenate([(E - E.conj().T).ravel().real, (E - E.conj().T).ravel().imag,
                                (E - J @ E.conj() @ np.linalg.inv(J)).ravel().real, (E - J @ E.conj() @ np.linalg.inv(J)).ravel().imag, [np.trace(E).real, np.trace(E).imag]]))
ns = np.linalg.svd(np.array(rows).T)[2][np.linalg.matrix_rank(np.array(rows).T):]
ops = [sum(c * E for c, E in zip(row, basis)) for row in ns]
check('3', 'the traceless Hermitian operators that commute with Theta form a real space of dimension 5, each squaring to a number', len(ops) == 5
      and all(np.allclose(X @ X, np.trace(X @ X) / 4 * I4) for X in [sum(rng.normal() * o for o in ops) for _ in range(5)]))
check('3', 'the five gamma_s are such operators, anticommute, and gamma_1...gamma_5 = -1 here', all(np.allclose(J @ x.conj() @ np.linalg.inv(J), x) for x in g)
      and all(np.allclose(g[s] @ g[t] + g[t] @ g[s], 2 * (s == t) * I4) for s in range(5) for t in range(5)) and np.allclose(g[0] @ g[1] @ g[2] @ g[3] @ g[4], -I4))
v = rng.normal(size=4) + 1j * rng.normal(size=4); v /= np.linalg.norm(v)
Pv = np.outer(v, v.conj()) + np.outer(Theta(v), Theta(v).conj())
y = np.array([np.trace((2 * Pv - I4) @ x).real / 4 for x in g])
check('3', '2P_v - 1 = sum y_s gamma_s with y a real unit vector; 1 - P_v is a projector of the same kind (rank 2, commuting with Theta)',
      np.allclose(2 * Pv - I4, sum(y[s] * g[s] for s in range(5))) and abs(np.dot(y, y) - 1) < 1e-12 and np.linalg.matrix_rank(I4 - Pv) == 2)

print('eq. (4)')
Om = sum(kron(np.eye(4)[i], Theta(np.eye(4)[i].astype(complex))) for i in range(4)) / 2
EO = 4 * np.outer(Om, Om.conj())
L = kron(I4, I4) + sum(kron(x, x.conj()) for x in g)      # second factor in the conjugate (partner) representation: see note below
# the article writes gamma_s x gamma_s; with the convention |x> = (gamma_x x 1)Omega and Omega = (1/2) sum |i> x Theta|i>
L2 = kron(I4, I4) + sum(kron(x, x) for x in g)
gens = [g[s] @ g[t] for s in range(5) for t in range(s)]
comm = []
for E in [np.outer(np.eye(16)[i], np.eye(16)[j]) for i in range(16) for j in range(16)]:
    comm.append(np.concatenate([(E @ (kron(G, I4) + kron(I4, G)) - (kron(G, I4) + kron(I4, G)) @ E).ravel() for G in gens]))
rk = np.linalg.matrix_rank(np.array(comm).T, tol=1e-9)
check('4', 'the operators commuting with every g x g, g in Sp(2), form a space of dimension 3 (I, P, E_Omega)', 256 - rk == 3
      and all(np.allclose(X @ (kron(G, I4) + kron(I4, G)), (kron(G, I4) + kron(I4, G)) @ X) for X in (SW, EO) for G in gens))
check('4', 'L = 1 + sum gamma_s x gamma_s = 2(P + E_Omega), with Omega = (1/2) sum_i |i> x Theta|i>', np.allclose(L2, 2 * (SW + EO)))
# partial conjugation X -> Theta X^dagger Theta^-1 on the second factor maps P to E_Omega
def sharp2(M):
    out = np.zeros((16, 16), complex)
    for i, j, k, l in it.product(range(4), repeat=4):
        A_ = np.outer(np.eye(4)[i], np.eye(4)[j]); B_ = np.outer(np.eye(4)[k], np.eye(4)[l])
        coef = M[4 * i + k, 4 * j + l]
        if abs(coef) > 1e-14:
            out += coef * kron(A_, J @ B_.conj().T.conj() @ np.linalg.inv(J))
    return out
check('4', 'the conjugation of the second factor maps P to E_Omega and E_Omega to P', np.allclose(sharp2(SW), EO) and np.allclose(sharp2(EO), SW))
rbT = J @ rb.conj() @ np.linalg.inv(J)                     # Theta rho_B Theta^-1
check('4', '(1/2) Tr[L (rho_A x rho_B)] = Tr rho_A rho_B + Tr rho_A Theta rho_B Theta^-1 on product states (on Omega itself <L>/2 = 3)',
      abs(np.trace(L2 @ kron(ra, rb)).real / 2 - (np.trace(ra @ rb) + np.trace(ra @ rbT)).real) < 1e-12 and abs(np.vdot(Om, L2 @ Om).real / 2 - 3) < 1e-12)
names, states = [], []
for r in (0, 2, 4):
    for S in it.combinations(range(5), r):
        M = I4.copy()
        for s in S:
            M = M @ g[s]
        names.append(S); states.append(kron(M, I4) @ Om)
Lv = [np.vdot(s_, L2 @ s_).real / np.vdot(s_, s_).real for s_ in states]
check('4', 'L|x> = (6 - 2|x|)|x> on the sixteen states: 6 (1), 2 (10), -2 (5); 6 - L >= 0 vanishes only on Omega',
      all(abs(Lv[i] - (6 - 2 * len(names[i]))) < 1e-12 for i in range(16)) and sorted(np.round(np.linalg.eigvalsh(L2), 9)) == [-2] * 5 + [2] * 10 + [6])
ag = [[np.vdot(s_, kron(x, x) @ s_).real / np.vdot(s_, s_).real for x in g] for s_ in states]
check('4', '(gamma_t x gamma_t)|x> = (-1)^[t in x]|x>: the two members agree on 5 - |x| of the five observables', all(abs(ag[i][t] - (-1) ** (t in names[i])) < 1e-12 for i in range(16) for t in range(5)))

print('eqs. (5)-(7)')
bits = lambda S: sum(1 << s for s in S)
rels = [bits(S) for S in names]; ri = {m: i for i, m in enumerate(rels)}
gmove = [31 ^ (1 << t) for t in range(5)]
nst = 80; sid = lambda i, t: 5 * i + t
B = np.zeros((nst, nst)); R = np.zeros((nst, nst))
for i, m in enumerate(rels):
    for t in range(5):
        for s in range(5):
            if s != t:
                B[sid(ri[m ^ gmove[s]], s), sid(i, t)] = 1
        R[sid(ri[m ^ gmove[t]], t), sid(i, t)] = 1
A16 = np.zeros((16, 16))
for i, m in enumerate(rels):
    for s in range(5):
        A16[ri[m ^ gmove[s]], i] = 1
check('5', 'eighty states, four continuations each; the sixteen states with their links: spectrum of A = {5, 1 (10), -3 (5)}', np.all(B.sum(0) == 4)
      and sorted(np.round(np.linalg.eigvalsh(A16)).astype(int)) == [-3] * 5 + [1] * 10 + [5])
u = sp.symbols('u')
k = lambda N: 1 + 4 * u ** 2 - u * (5 - 2 * N)
poly = sp.expand((1 - u ** 2) ** 24 * k(0) * k(2) ** 10 * k(4) ** 5)
ev = np.linalg.eigvals(B)
ok_det = all(abs(np.linalg.det(np.eye(nst) - uu * B) - complex(poly.subs(u, uu))) < 1e-6 * max(1, abs(complex(poly.subs(u, uu)))) for uu in (0.13, -0.21 + 0.1j, 0.3j, 0.05 - 0.2j))
check('6', 'det(1 - uB) = (1-u^2)^24 k0 k2^10 k4^5, k_N = 1 + 4u^2 - u(5-2N); = (1-u^2)^24 u^16 det[(6-L) + chi], chi = (1-u)(1-4u)/u', ok_det
      and sp.simplify(k(0) * k(2) ** 10 * k(4) ** 5 - u ** 16 * ((1 - u) * (1 - 4 * u) / u) * (4 + (1 - u) * (1 - 4 * u) / u) ** 10 * (8 + (1 - u) * (1 - 4 * u) / u) ** 5) == 0)
mods = sorted(np.round(np.abs(ev), 6))
check('7', 'B has the simple root 4 and every other root of modulus 2 or 1: u = 1/4 is the only zero in |u| < 1/2; null vector uniform', mods[-1] == 4.0 and mods[-2] == 2.0 and set(mods[:-1]) == {1.0, 2.0}
      and np.allclose(B @ np.ones(nst), 4 * np.ones(nst)) and sp.diff(k(0), u).subs(u, sp.Rational(1, 4)) == -3)
# closed histories: Tr B^l = sum |Tr gamma(w)|^2
def closed_sum(l):
    tot = 0
    for w in it.product(range(5), repeat=l):
        if all(w[i] != w[(i + 1) % l] for i in range(l)):
            M = I4.copy()
            for s in w:
                M = g[s] @ M
            tot += abs(np.trace(M)) ** 2
    return tot
check('6', 'Tr B^l = sum over closed words of |Tr gamma(w)|^2 for l = 2..6', all(abs(np.trace(np.linalg.matrix_power(B, l)) - closed_sum(l)) < 1e-6 for l in range(2, 7)))
# signed walk
amp = {}
for i, m in enumerate(rels):
    for s in range(5):
        j = ri[m ^ gmove[s]]
        vec = kron(g[s], I4) @ states[i]
        amp[i, s] = (np.vdot(states[j], vec) / np.vdot(states[j], states[j])).real
Bs = np.zeros((nst, nst)); As = np.zeros((16, 16))
for i in range(16):
    for t in range(5):
        for s in range(5):
            if s != t:
                Bs[sid(ri[rels[i] ^ gmove[s]], s), sid(i, t)] = amp[i, s]
    for s in range(5):
        As[ri[rels[i] ^ gmove[s]], i] = amp[i, s]
polys = sp.expand((1 - u ** 2) ** 24 * (1 + 3 * u ** 2 + 16 * u ** 4) ** 8)
check('7', 'with the signs of the gamma_s: A_-^2 = 5 and det(1 - uB_-) = (1-u^2)^24 (1 + 3u^2 + 16u^4)^8', np.allclose(As @ As, 5 * np.eye(16))
      and all(abs(np.linalg.det(np.eye(nst) - uu * Bs) - complex(polys.subs(u, uu))) < 1e-6 for uu in (0.13, -0.21 + 0.1j, 0.3j)))

print('eqs. (8)-(10)')
h_, k_ = 0, 1
L8 = [Lv[ri[0]], Lv[ri[gmove[h_]]], Lv[ri[bits((h_, k_))]]]
conj = (I4 + 1j * g[k_]) / math.sqrt(2)
check('8', 'L = 6, -2, 2 on Omega, (gamma_h x 1)Omega, |hk>; (gamma_a gamma_b)^2 = -1; gamma_h gamma_k gamma_h gamma_k = -1',
      np.allclose(L8, [6, -2, 2]) and np.allclose((g[0] @ g[1]) @ (g[0] @ g[1]), -I4))
check('9', 'i gamma_h commutes with the step along h and anticommutes with the four others; exp(i pi gamma_k/4) (i gamma_h) exp(-i pi gamma_k/4) = gamma_h gamma_k, which anticommutes with the steps along h and k',
      np.allclose(1j * g[h_] @ g[h_], g[h_] @ (1j * g[h_])) and all(np.allclose(1j * g[h_] @ g[t] + g[t] @ (1j * g[h_]), 0) for t in range(1, 5))
      and np.allclose(conj @ (1j * g[h_]) @ conj.conj().T, g[h_] @ g[k_]) and np.allclose(g[h_] @ g[k_] @ g[h_] + g[h_] @ g[h_] @ g[k_], 0)
      and np.allclose(g[h_] @ g[k_] @ g[k_] + g[k_] @ g[h_] @ g[k_], 0) and all(np.allclose(g[h_] @ g[k_] @ g[c_] - g[c_] @ g[h_] @ g[k_], 0) for c_ in (2, 3, 4)))
# six antisymmetric pair states and the quadratic form
e6 = [Om] + [1j * kron(x, I4) @ Om for x in g]
okpf = True
for _ in range(20):
    xi = rng.normal(size=6) + 1j * rng.normal(size=6); xi /= np.linalg.norm(xi)
    psi = sum(xi[a_] * e6[a_] for a_ in range(6)); psi = psi / np.linalg.norm(psi)
    Psi = psi.reshape(4, 4)
    rhoA = Psi @ Psi.conj().T
    okpf &= abs(np.trace(rhoA @ rhoA).real - (0.5 - abs(np.sum(xi ** 2)) ** 2 / 4)) < 1e-10
G6 = np.array([[np.vdot(e6[a_], e6[b_]) for b_ in range(6)] for a_ in range(6)])
check('9', 'the six antisymmetric pair states e_0 = Omega, e_t = i(gamma_t x 1)Omega are orthonormal and Tr rho_A^2 = 1/2 - |sum xi_a^2|^2/4', np.allclose(G6, np.eye(6)) and okpf)
pp, mm = sp.symbols('pp mm')                               # q = pp off D, mm on D  (pp = alpha + beta, mm = alpha - beta)
sol = sp.solve([pp ** 2 - 1, mm ** 2 + 1], [pp, mm], dict=True)
qs = [(complex(s_[pp]), complex(s_[mm])) for s_ in sol]
check('9', 'q = alpha + beta(1 - 2P_D), q^dag q = 1, q^T q = 1 - 2P_D: q = +-1 off D and +-i on D (q_D or its conjugate, up to sign)',
      len(qs) == 4 and all(abs(abs(x) - 1) < 1e-12 and abs(abs(y_) - 1) < 1e-12 for x, y_ in qs) and {(x, y_) for x, y_ in qs} == {(1, 1j), (1, -1j), (-1, 1j), (-1, -1j)})
cnt = {d: (math.comb(d, 2) + math.comb(6 - d, 2), d * (6 - d)) for d in range(4)}
def centre_dim(d):                                         # the centre of the rotations of the six directions that preserve d|6-d
    gs_ = []
    for a_ in range(6):
        for b_ in range(a_):
            if (a_ < d) == (b_ < d):
                E_ = np.zeros((6, 6)); E_[a_, b_] = 1; E_[b_, a_] = -1; gs_.append(E_)
    A_ = np.vstack([np.array([(Gi @ Gj - Gj @ Gi).ravel() for Gi in gs_]).T for Gj in gs_])
    return len(gs_) - np.linalg.matrix_rank(A_, tol=1e-9)
check('9', 'rotations of the six preserved / changed by the decomposition d|6-d: 15/0, 10/5, 7/8, 6/9; the preserved algebra has a centre only at d = 2 (so(2)+so(4))', [centre_dim(d) for d in range(4)] == [0, 0, 1, 0] and cnt == {0: (15, 0), 1: (10, 5), 2: (7, 8), 3: (6, 9)})
lead = {}
for dname, D in (('1', (0,)), ('2', (0, 1)), ('3', (2, 3, 4))):
    Bp = B.astype(complex).copy()
    for i in range(16):
        for t in range(5):
            for s in D:
                if s != t:
                    Bp[sid(ri[rels[i] ^ gmove[s]], s), sid(i, t)] *= 1j
    lead[dname] = max(abs(np.linalg.eigvals(Bp)))
check('10', 'phase i on the steps along D only: leading root %.4f (d=1), %.4f (d=2), %.4f (d=3) < 4; a common phase on every step keeps 4 and turns the zero to i^d/4'
      % (lead['1'], lead['2'], lead['3']), abs(lead['1'] - 3.5195) < 5e-5 and abs(lead['2'] - 3.3438) < 5e-5 and abs(lead['3'] - 3.3438) < 5e-5
      and all(abs(max(abs(np.linalg.eigvals((-1j) ** d_ * B))) - 4) < 1e-9 and np.linalg.svd(np.eye(nst) - (1j ** d_ / 4) * ((-1j) ** d_ * B), compute_uv=False)[-1] < 1e-9 for d_ in (1, 2, 3)))
# Wielandt: random phases on the transitions lower the spectral radius unless they are a common phase up to a change of frame at each state
worst = 0
for _ in range(20):
    ph = np.exp(1j * rng.uniform(0, 2 * np.pi, size=B.shape)) * (B > 0)
    worst = max(worst, max(abs(np.linalg.eigvals(ph))))
gauge = np.exp(1j * rng.uniform(0, 2 * np.pi, size=nst))
Bg = np.exp(0.7j) * (gauge[:, None] * B / gauge[None, :])
check('10', 'Wielandt, in examples: with random phases on the transitions the leading root is below 4 in 20 trials (largest %.3f); a common phase times a change of frame at each state keeps it at 4' % worst,
      worst < 3.9 and abs(max(abs(np.linalg.eigvals(Bg))) - 4) < 1e-9)

print('eq. (11)')
n_ = sp.symbols('n', positive=True); x0, x1 = sp.symbols('x0 x1', real=True)
s11 = sp.solve([x0 ** 2 - 1, 2 * x0 * x1 + n_ * x1 ** 2], [x0, x1], dict=True)
check('11', 'X = x0 + x1 11^T, X^T X = 1, x1 != 0: X = +-(2/n 11^T - 1)', {(s_[x0], sp.simplify(s_[x1])) for s_ in s11 if s_[x1] != 0} == {(-1, 2 / n_), (1, -2 / n_)})
y0, y1 = sp.symbols('y0 y1')                               # complex amplitudes: norm kept and undone by its repetition
s11b = sp.solve([y0 ** 2 - 1, 2 * y0 * y1 + n_ * y1 ** 2], [y0, y1], dict=True)
check('11', 'X = x0 + x1 11^T with X^2 = 1 and x1 != 0 is +-(2/n 11^T - 1) for complex amplitudes too; it is then unitary',
      {(s_[y0], sp.simplify(s_[y1])) for s_ in s11b if s_[y1] != 0} == {(-1, 2 / n_), (1, -2 / n_)})
J5 = np.ones((5, 5)); al_, be_ = 0.83, 2.1
Xab = lambda al, be: np.exp(1j * al) * (np.eye(5) + (np.exp(1j * be) - 1) * J5 / 5)
check('11', 'the unitary X = x0 + x1 11^T are exp(i alpha)[1 + (exp(i beta) - 1) 11^T/n]; X^2 = 1 with x1 != 0 selects beta = pi: the reflection 2P - 1 of the symmetric combination, P = 11^T/n',
      np.allclose(Xab(al_, be_).conj().T @ Xab(al_, be_), np.eye(5)) and not np.allclose(Xab(al_, be_) @ Xab(al_, be_), np.eye(5))
      and np.allclose(Xab(math.pi, math.pi), 2 * J5 / 5 - np.eye(5)) and np.allclose(Xab(math.pi, math.pi) @ Xab(math.pi, math.pi), np.eye(5)))
check('11', 'the matrix (1+w^2) - (2w/5)A at w = -1 is 8/5 times (1+4u^2) - uA at u = -1/4', np.allclose(2 * np.eye(16) + 0.4 * A16, 1.6 * (1.25 * np.eye(16) + 0.25 * A16)))
t0, r0, rv = sp.Rational(2, 5), sp.Rational(3, 5), sp.Rational(1, 3)
U = float(t0) * B - float(r0) * R
w_ = 0.37 + 0.2j
check('11', 'U = t0 B - r0 R is unitary, (U^2)_aa = r0^2, det(1 - wU) = (1-w^2)^24 det[(1+w^2) - (2w/5)A]', np.allclose(U.T @ U, np.eye(nst)) and np.allclose(np.diag(U @ U), float(r0) ** 2)
      and abs(np.linalg.det(np.eye(nst) - w_ * U) - (1 - w_ ** 2) ** 24 * np.linalg.det((1 + w_ ** 2) * np.eye(16) - 0.4 * w_ * A16)) < 1e-9)
kk = [k(N).subs(u, -sp.Rational(1, 4)) for N in (0, 2, 4)]
check('11', 'at u = -1/4: (k0, k2, k4) = (5/2, 3/2, 1/2); t0 = 1/k0, r0 = k2/k0, r_v = k4/k2', kk == [sp.Rational(5, 2), sp.Rational(3, 2), sp.Rational(1, 2)] and 1 / kk[0] == t0 and kk[1] / kk[0] == r0 and kk[2] / kk[1] == rv)
grade = [len(S) for S in names]
out_t = [(i, t, s) for i in range(16) if grade[i] == 2 for t in range(5) for s in range(5) if s != t]
arr_t = [ri[rels[i] ^ gmove[s]] for i, t, s in out_t]
on_t = [j for j in arr_t if grade[j] == 2]
per = {j: on_t.count(j) for j in set(on_t)}
f = sp.Rational(10) * sp.Rational(12, 200) ** 2
check('11', 'of the 200 transitions out of the ten tensor states 120 arrive on tensor states, 12 on each: f = 10 (12/200)^2 = r0^2/10 = 9/250', len(out_t) == 200 and len(on_t) == 120 and set(per.values()) == {12} and f == r0 ** 2 / 10 == sp.Rational(9, 250))
# the turn of the unitary step and the fraction of agreeing observables (every relation)
evU = np.linalg.eigvals(U)
cosU = sorted(set(np.round(evU.real, 9)))
check('11', 'the unitary step has the phases cos(phi) = (L-1)/5 = 1, 1/5, -3/5 (and -1): cos^2(phi/2) = (5 - |x|)/5 = the fraction of the five observables on which the two members of |x> agree',
      cosU == [-1.0, -0.6, 0.2, 1.0] and [int(np.sum(abs(evU.real - c_) < 1e-9)) for c_ in (1.0, 0.2, -0.6, -1.0)] == [26, 20, 10, 24]
      and all(sp.Rational(6 - 2 * n_ - 1, 5) == c_ and (1 + c_) / 2 == sp.Rational(5 - n_, 5) for n_, c_ in ((0, sp.Integer(1)), (2, sp.Rational(1, 5)), (4, sp.Rational(-3, 5)))))

print('eq. (12)')
z = sp.symbols('z')
# first return from Omega: classes of states by (grade of x, relation of the last direction to x)
P = B / 4.0
omega_states = [sid(ri[0], t) for t in range(5)]
others = [a_ for a_ in range(nst) if a_ not in omega_states]
def first_return_series(signed, zmax=60):
    M_ = (Bs if signed else B)
    out = []
    vec = np.zeros(nst)
    for t in range(5):                                   # first step from Omega: probability 1/5, any direction
        j = ri[rels[ri[0]] ^ gmove[t]]
        vec[sid(j, t)] += 0.2 * (amp[ri[0], t] if signed else 1.0)
    for l in range(1, zmax + 1):
        out.append(sum(vec[a_] for a_ in omega_states))
        vec2 = (M_ / 4.0) @ np.where(np.isin(np.arange(nst), omega_states), 0.0, vec)
        vec = vec2
    return out
fl = first_return_series(False, 400)
Fz = lambda zz: zz ** 4 * (1 + zz) / (16 - 8 * zz - 3 * zz ** 2 - 3 * zz ** 3)
Phiz = lambda zz: -zz ** 4 / (16 + 3 * zz ** 2)
ser = lambda coef, zz: sum(c * zz ** (l + 1) for l, c in enumerate(coef))
sl = first_return_series(True, 400)
check('12', 'first return: F(z) = z^4(1+z)/(16-8z-3z^2-3z^3), F(1) = 1, F\'(1) = 16; with signs Phi(z) = -z^4/(16+3z^2), Phi(+-1) = -1/19, Phi(+-i) = -1/13',
      all(abs(ser(fl, zz) - Fz(zz)) < 1e-9 for zz in (0.9, 0.5 + 0.3j, -0.8)) and all(abs(ser(sl, zz) - Phiz(zz)) < 1e-9 for zz in (0.9, 0.5 + 0.3j, 1j * 0.95))
      and abs(sum((l + 1) * c for l, c in enumerate(fl)) - 16) < 1e-6 and sp.Rational(-1, 19) == sp.nsimplify(Phiz(sp.Integer(1))) and sp.simplify(Phiz(sp.I) + sp.Rational(1, 13)) == 0
      and Fz(z).subs(z, 1) == 1 and sp.diff(Fz(z), z).subs(z, 1) == 16 and sp.simplify(Phiz(-sp.Integer(1)) + sp.Rational(1, 19)) == 0 and sp.simplify(Phiz(-sp.I) + sp.Rational(1, 13)) == 0)

print('eq. (13)')
e_blk = omega_states + [sid(ri[gmove[h_]], h_)]
k_blk = [a_ for a_ in range(nst) if a_ not in e_blk]
Bee = B[np.ix_(e_blk, e_blk)]; Bkk = B[np.ix_(k_blk, k_blk)]; Bke = B[np.ix_(k_blk, e_blk)]; Bek = B[np.ix_(e_blk, k_blk)]
uu = 0.25
Sh = lambda q: np.eye(74) - q * Bkk - q ** 2 * Bke @ Bek - q ** 3 * Bke @ Bee @ Bek
W74 = np.eye(74) - Sh(uu)
trans = [(a_, s_) for a_ in k_blk for s_ in range(5) if s_ != a_ % 5]          # a transition: a retained state and one of its four continuations
Ch = sum(1 for a_, s_ in trans if s_ == h_)
Cj = [sum(1 for a_, s_ in trans if s_ == t) for t in range(1, 5)]
check('13', 'B_ee^2 = 0, det S_h(u) = det(1 - uB); at u = 1/4 the walk on the 74 states is doubly stochastic; M = 74 x 4 = 296 transitions, C_h = 60, C_j = 59',
      np.allclose(Bee @ Bee, 0) and abs(np.linalg.det(Sh(0.2)) - np.linalg.det(np.eye(nst) - 0.2 * B)) < 1e-9
      and np.allclose(W74.sum(0), 1) and np.allclose(W74.sum(1), 1) and len(trans) == 296 and Ch == 60 and Cj == [59] * 4)

qd = [0, 1, -sp.Rational(1, 3), -sp.Rational(1, 3), -sp.Rational(1, 3)]          # charges of the directions h, k, c1, c2, c3
Qof = lambda m: sum(qd[t] for t in range(5) if m >> t & 1)
okq = all(Qof(m ^ gmove[t]) + Qof(m) == qd[t] * (2 * (m >> t & 1) - 1) for m in rels for t in range(5))
check('13', 'Q(x xor g_t) + Q(x) = q_t (2[t in x] - 1): every step reverses Q and changes it by q_t; a step along h takes Q to -Q and adds no charge (q_h = 0); Q takes the values 0, +-1/3, +-2/3, +-1',
      okq and sorted({Qof(m) for m in rels}) == [-1, -sp.Rational(2, 3), -sp.Rational(1, 3), 0, sp.Rational(1, 3), sp.Rational(2, 3), 1])
Bj = B.copy(); dj = 1e-6
hcols = [(a_, s_) for a_ in k_blk for s_ in range(5) if s_ != a_ % 5 and s_ == h_]
for a_, s_ in hcols:
    Bj[sid(ri[rels[a_ // 5] ^ gmove[s_]], s_), a_] *= math.exp(dj)
shift_u = -math.log(max(np.linalg.eigvals(Bj).real) / 4) / dj
check('15', 'in original steps a source e^j on the 60 retained transitions along h moves the zero by d log u/dj = -60/320 (%.6f); 320/296 = 40/37 original steps per retained transition' % shift_u, abs(shift_u + 60 / 320) < 1e-4)
print('eq. (14)')
Fp1 = mp.mpf(16)
nu = mp.mpf(9) / 250 / Fp1
tau = [mp.mpf(0), mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(3) / 4, mp.mpf(3) / 4 + Fp1 / 4]
D10 = sorted(abs(a_ - b_) for a_, b_ in it.combinations(tau, 2))
Mp = sum(mp.e ** (-nu * d_) for d_ in D10) / 10; Mm = sum(mp.e ** (nu * d_) for d_ in D10) / 10
H = (Mp * Mm) ** mp.mpf(-1.5)
BC = sum(mp.sqrt((mp.e ** (-nu * d_) / (10 * Mp)) * (mp.e ** (nu * d_) / (10 * Mm))) for d_ in D10)
mF = lambda zz: zz ** 4 * (1 + zz) / (16 - 8 * zz - 3 * zz ** 2 - 3 * zz ** 3)
mPhi = lambda zz: -zz ** 4 / (16 + 3 * zz ** 2)
Ncal = mp.mpf(0)
for j in range(1, 60):
    zj = 4 * (mp.mpc(0, 1) * mp.sqrt(H) / 4) ** j
    Ncal += mp.re(-mPhi(zj) if j % 2 else mF(zj))
WW = mp.sqrt(H) * mp.diff(mF, mp.sqrt(H)) / 16
check('14', 'times (0,1,2,3,19)/4, ten intervals (1,1,1,2,2,3,16,17,18,19)/4 (mean 2, variance 61/16), nu = 9/4000', [int(4 * d_) for d_ in D10] == [1, 1, 1, 2, 2, 3, 16, 17, 18, 19]
      and abs(sum(D10) / 10 - 2) < 1e-30 and abs(sum(d_ * d_ for d_ in D10) / 10 - 4 - mp.mpf(61) / 16) < 1e-30 and nu == mp.mpf(9) / 4000)
print('     H = %s ; N = %s ; W_W = %s' % (mp.nstr(H, 14), mp.nstr(Ncal, 12), mp.nstr(WW, 12)))
check('14', 'H = [sum sqrt(p+ p-)]^3 = 0.99997104933, N = 0.0770830922, W_W = 0.9996273562', abs(H - BC ** 3) < 1e-30 and abs(H - mp.mpf('0.99997104933')) < 1e-11
      and abs(Ncal - mp.mpf('0.0770830922')) < 1e-10 and abs(WW - mp.mpf('0.9996273562')) < 1e-10)

print('eqs. (15)-(16)')
idx = {a_: i for i, a_ in enumerate(k_blk)}
M_ = len(trans); tix = {tr: i for i, tr in enumerate(trans)}
step_to = lambda a_, s_: sid(ri[rels[a_ // 5] ^ gmove[s_]], s_)
back = 0.25 * Bke + 0.0625 * Bke @ Bee                                    # from an eliminated state back to the retained ones (B_ee^2 = 0)
eix = {a_: i for i, a_ in enumerate(e_blk)}
Pm = np.zeros((M_, M_))                                                    # the walk on the 296 transitions
for (a_, s_) in trans:
    b_ = step_to(a_, s_)
    if b_ in idx:
        land = {b_: 1.0}
    else:
        col = back[:, eix[b_]]
        land = {k_blk[i]: col[i] for i in np.flatnonzero(col)}
    for c_, pr in land.items():
        for s2 in range(5):
            if s2 != c_ % 5:
                Pm[tix[(c_, s2)], tix[(a_, s_)]] += pr * 0.25
check('15', 'on the 296 transitions the walk is doubly stochastic (uniform r and l)', np.allclose(Pm.sum(0), 1) and np.allclose(Pm.sum(1), 1))
dur = []
for (a_, s_) in trans:
    b_ = step_to(a_, s_)
    if b_ in idx:
        dur.append(1.0)
    else:
        p1_ = float((0.25 * Bke[:, eix[b_]]).sum())        # back to a retained state after one more step; otherwise after two (B_ee^2 = 0)
        dur.append(1.0 + p1_ + 2 * (1 - p1_))
check('15', 'a transition lasts 320/296 = 40/37 steps of the walk on average (%.9f)' % np.mean(dur), abs(np.mean(dur) - 40 / 37) < 1e-12)
Tset = [tix[tr] for tr in trans if tr[1] == h_]
def lam_shift(sel, dj=1e-6):
    Pj = Pm.copy(); Pj[sel, :] *= math.exp(dj)
    return math.log(max(np.linalg.eigvals(Pj).real)) / dj
XT = np.zeros(M_); XT[Tset] = 1 / math.sqrt(len(Tset))
zz_ = 1 - 1e-7
res = (1 - zz_) * XT @ np.linalg.solve(np.eye(M_) - zz_ * Pm, XT)
i1, i2 = 3, 77
def logdet2(j1, j2, zq):
    Pj = Pm.copy(); Pj[i1, :] *= math.exp(j1); Pj[i2, :] *= math.exp(j2)
    return -np.log(np.linalg.det(np.eye(M_) - zq * Pj))
eps_, zq = 1e-5, 1 - 1e-5
d2 = (logdet2(eps_, eps_, zq) - logdet2(eps_, -eps_, zq) - logdet2(-eps_, eps_, zq) + logdet2(-eps_, -eps_, zq)) / (4 * eps_ ** 2)
check('15', 'a source e^j on T moves the largest root by |T|/M (%.6f vs %.6f); the residue between one normalized state on T is |T|/M (%.6f)'
      % (lam_shift(Tset), len(Tset) / M_, res), abs(lam_shift(Tset) - len(Tset) / M_) < 1e-4 and abs(res - len(Tset) / M_) < 1e-4)
check('15', 'two single transitions: each moves the largest root by 1/M (%.9f, %.9f; 1/M = %.9f), and the double pole of the mixed derivative of -log det(1 - zP) has the coefficient M^-2 (%.5e vs %.5e)'
      % (lam_shift([i1]), lam_shift([i2]), 1 / M_, d2 * (1 - zq) ** 2, 1 / M_ ** 2),
      abs(lam_shift([i1]) * M_ - 1) < 1e-4 and abs(lam_shift([i2]) * M_ - 1) < 1e-4 and abs(d2 * (1 - zq) ** 2 * M_ ** 2 - 1) < 1e-3)
Xo = np.zeros(M_); Xo[Tset[0]] = 1 / math.sqrt(2); Xo[Tset[1]] = -1 / math.sqrt(2)
res_o = (1 - zz_) * Xo @ np.linalg.solve(np.eye(M_) - zz_ * Pm, Xo)
check('15', 'the coefficient |T|/M is that of the uniform state on T: a state of opposite phases on two transitions has the coefficient %.1e' % res_o, abs(res_o) < 1e-4)
nS = 7; CC = rng.normal(size=(nS, nS)) + 1j * rng.normal(size=(nS, nS)); CC = CC @ CC.conj().T + nS * np.eye(nS)
HH = rng.normal(size=(nS, nS)) + 1j * rng.normal(size=(nS, nS)); HH = HH + HH.conj().T
def schur(E_):
    K_ = E_ * CC - HH
    return K_[:3, :3] - K_[:3, 3:] @ np.linalg.solve(K_[3:, 3:], K_[3:, :3])
E0_, dE_ = 0.37, 1e-6
K0_ = E0_ * CC - HH
Rm = np.vstack([np.eye(3), -np.linalg.solve(K0_[3:, 3:], K0_[3:, :3])])
SE_ = (schur(E0_ + dE_) - schur(E0_ - dE_)) / (2 * dE_)
check('15', 'for a Hermitian kernel K(E) = E C - H the energy derivative of the Schur complement is R^dag C R, R = (1, -K22^-1 K21)^T: the norm of the whole history, the eliminated part included',
      np.allclose(SE_, Rm.conj().T @ CC @ Rm, atol=1e-6))
Kc = np.eye(6) - 0.3 * rng.normal(size=(6, 6)); Xs = rng.normal(size=(6, 2)); Ys = rng.normal(size=(6, 3))
def ld(s_, t_):
    top = np.hstack([Kc, -s_ * Xs @ Xs.T]); bot = np.hstack([-t_ * Ys @ Ys.T, Kc.T])
    return -math.log(abs(np.linalg.det(np.vstack([top, bot]))))
e2 = 1e-4
mixed = (ld(e2, e2) - ld(e2, -e2) - ld(-e2, e2) + ld(-e2, -e2)) / (4 * e2 * e2)
check('16', 'second mixed derivative of -log det [[K, -sXX^T],[-tYY^T, K^T]] at 0 = ||Y^T K^-1 X||_F^2 ; on n equal states the same state has 1/n, different ones 1 - 1/n',
      abs(mixed - np.linalg.norm(Ys.T @ np.linalg.inv(Kc) @ Xs) ** 2) < 1e-4
      and all(abs(np.trace(np.kron(np.eye(n_) / n_, np.eye(n_) / n_) @ np.eye(n_ * n_)[[n_ * j_ + i_ for i_ in range(n_) for j_ in range(n_)]]) - 1 / n_) < 1e-12 for n_ in (8, 10)))

print('eq. (17) and Methods 6')
mu_, ka_ = 0.3, 0.2
Mm_ = sp.Matrix(np.zeros((4, 4)))
E1 = (math.cos(mu_) * I4 - 1j * math.sin(mu_) * g[0]); E2 = (math.cos(ka_) * I4 - 1j * math.sin(ka_) * g[1])
om = np.arccos(np.linalg.eigvals(E2 @ E1).real)
check('17', 'exp(-i kappa gamma_t) exp(-i mu gamma_h) has cos(omega) = cos(mu) cos(kappa)', np.allclose(np.cos(om), math.cos(mu_) * math.cos(ka_)))
import scipy.linalg as sla
e_ = 1e-3; kap = e_ * np.array([0.7, -0.4, 0.5]); mu1 = 0.9 * e_
stepD = sla.expm(-1j * kap[2] * g[4]) @ sla.expm(-1j * kap[1] * g[3]) @ sla.expm(-1j * kap[0] * g[2]) @ sla.expm(-1j * mu1 * g[0])
HD = mu1 * g[0] + kap[0] * g[2] + kap[1] * g[3] + kap[2] * g[4]
check('17', 'at long wavelength the step is exp(-i H), H = mu gamma_h + sum kappa_t gamma_t (Dirac, beta = gamma_h, alpha_t = gamma_t), with H^2 = (mu^2 + |kappa|^2) 1',
      np.linalg.norm(stepD - sla.expm(-1j * HD)) < 5 * e_ ** 2 and np.allclose(HD @ HD, (mu1 ** 2 + kap @ kap) * I4))
m_, p_ = 0.7, np.array([0.3, -0.5, 0.2]); E_ = math.sqrt(m_ ** 2 + p_ @ p_)
Hd = m_ * g[0] + p_[0] * g[2] + p_[1] * g[3] + p_[2] * g[4]                    # h = 1st direction, k = 2nd, C = the other three
Nd = Hd + 1j * E_ * g[1]
Sd = (I4 + 1j * g[1]) / math.sqrt(2)                                          # the conjugation of Methods 3, exp(i pi gamma_k/4)
wd, vd = np.linalg.eigh(Hd); psi_ = vd[:, np.isclose(wd, E_)]
Noff = Hd + 1j * 1.3 * g[1]
check('17', 'the conjugation exp(i pi gamma_k/4) turns Dirac\'s equation into (m gamma_h + iE gamma_k + sum_C p_t gamma_t) phi = 0: the operator squares to m^2 + p^2 - E^2, i gamma_k times it is S H S^-1 - E, and the rest energy is generated by gamma_h gamma_k',
      np.allclose(Noff @ Noff, (m_ ** 2 + p_ @ p_ - 1.69) * I4) and np.allclose(Nd @ Nd, 0) and np.allclose(1j * g[1] @ Nd, Sd @ Hd @ Sd.conj().T - E_ * I4)
      and psi_.shape[1] == 2 and np.allclose(Nd @ Sd @ psi_, 0) and np.allclose(Sd @ g[0] @ Sd.conj().T, -1j * g[0] @ g[1]))
# transport: second order of the signed law in the circulations
links = sorted({tuple(sorted((i, ri[rels[i] ^ gmove[s]]))) for i in range(16) for s in range(5)})
inc = np.zeros((len(links), 16))
for e_, (a_, b_) in enumerate(links):
    inc[e_, a_] = -1; inc[e_, b_] = 1
cyc = np.linalg.svd(inc.T)[2][np.linalg.matrix_rank(inc.T):]
check('M6', '40 links, 15 differences of frame phases, 25 circulations', len(links) == 40 and cyc.shape[0] == 25)
sig = lambda uq: 2 / (((1 - uq) * (1 - 4 * uq) / uq + 5) ** 2 - 5) ** 2
check('M6', 'sigma(u) = 2/[(chi+5)^2 - 5]^2 = 1/200 at u = +-1/4 and 1/98 at u = +-i/4', abs(sig(0.25) - 1 / 200) < 1e-12 and abs(sig(-0.25) - 1 / 200) < 1e-12 and abs(sig(0.25j) - 1 / 98) < 1e-12 and abs(sig(-0.25j) - 1 / 98) < 1e-12)
def logdetK(theta, uq):
    At = np.zeros((16, 16), complex)
    for e_, (a_, b_) in enumerate(links):
        sgn = As[b_, a_]
        At[b_, a_] = sgn * np.exp(1j * theta[e_]); At[a_, b_] = As[a_, b_] * np.exp(-1j * theta[e_])
    return np.log(np.linalg.det((1 + 4 * uq * uq) * np.eye(16) - uq * At))
# squares: least closed histories of the sixteen states
squares = set()
for i in range(16):
    for s in range(5):
        for t in range(5):
            if s != t:
                a_, b_, c_, d_ = i, ri[rels[i] ^ gmove[s]], ri[rels[i] ^ gmove[s] ^ gmove[t]], ri[rels[i] ^ gmove[t]]
                squares.add(tuple(sorted([(a_, b_), (b_, c_), (c_, d_), (d_, a_)], key=lambda e: (min(e), max(e)))))
lix = {l_: e_ for e_, l_ in enumerate(links)}
def circ(theta, sq):
    tot = 0
    for (a_, b_) in sq:
        e_ = lix[tuple(sorted((a_, b_)))]
        tot += theta[e_] if a_ < b_ else -theta[e_]
    return tot
# orient each square consistently
osq = []
for i in range(16):
    for s in range(5):
        for t in range(s):
            a_, b_, c_, d_ = i, ri[rels[i] ^ gmove[s]], ri[rels[i] ^ gmove[s] ^ gmove[t]], ri[rels[i] ^ gmove[t]]
            key = frozenset([a_, b_, c_, d_])
            osq.append((key, [(a_, b_), (b_, c_), (c_, d_), (d_, a_)]))
uniq = {}
for key, sq in osq:
    uniq.setdefault(key, sq)
okk = True
for trial in range(2):
    dirn = cyc.T @ rng.normal(size=25); dirn /= np.linalg.norm(dirn)
    for uq in (0.25, 0.25j):
        rem = []
        for amp_ in (1e-3, 1e-2, 2e-2):
            th = amp_ * dirn
            lhs = (logdetK(th, uq) - logdetK(0 * th, uq)).real
            rhs = -sig(uq).real / 2 * sum(circ(th, sq) ** 2 for sq in uniq.values())
            rem.append(lhs - rhs)
            okk &= abs(lhs / rhs - 1) < (1e-3 if amp_ == 1e-3 else 0.2)
        okk &= abs(rem[2] / rem[1] - 16) < 2                                 # the remainder is of fourth order
thg = inc @ rng.normal(size=16)                                              # differences of frame phases: a change of frame at each state
okk &= all(abs(logdetK(thg, uq) - logdetK(0 * thg, uq)) < 1e-9 for uq in (0.25, 0.25j))
check('M6', 'log det K_theta/det K_0 = -(sigma/2) sum over the %d squares of (circulation)^2 + O(theta^4), at u = 1/4 and i/4; differences of frame phases drop out' % len(uniq), okk)
# the algebra: u(2)+u(3) acting on C^5, displacement of the unit vector along h
unit = lambda i, j: np.outer(np.eye(5)[i], np.eye(5)[j])
gens12 = []
for blk in ([0, 1], [2, 3, 4]):
    gens12 += [1j * unit(i, i) for i in blk]
    for i, j in it.combinations(blk, 2):
        gens12 += [(unit(i, j) - unit(j, i)) / math.sqrt(2), 1j * (unit(i, j) + unit(j, i)) / math.sqrt(2)]
# traceless part (12 generators): remove the overall trace direction
G13 = np.array([np.concatenate([(G_ @ np.eye(5)[0]).real, (G_ @ np.eye(5)[0]).imag]) for G_ in gens12])
tr_dir = np.array([np.trace(G_).imag for G_ in gens12]); tr_dir = tr_dir / np.linalg.norm(tr_dir)
Pperp = np.eye(13) - np.outer(tr_dir, tr_dir)
gram = Pperp @ (G13 @ G13.T) @ Pperp
evg = sorted(np.round(np.linalg.eigvalsh(gram), 9))[::-1]
check('M6', 'displacement of the unit vector along h by the twelve traceless generators of u(2)+u(3): Gram eigenvalues (4/5, 1/2, 1/2, 0 x 9): three change h, nine preserve it',
      len(gens12) == 13 and np.linalg.matrix_rank(Pperp) == 12 and abs(evg[0] - 0.8) < 1e-9 and abs(evg[1] - 0.5) < 1e-9 and abs(evg[2] - 0.5) < 1e-9 and all(abs(x_) < 1e-9 for x_ in evg[3:]))
eps4 = lambda a_, b_, c_, d_: sp.LeviCivita(a_, b_, c_, d_)
okt = all(abs(np.trace(g[0] @ g[a_] @ g[b_] @ g[c_] @ g[d_]) - 4 * s_ * int(eps4(a_ - 1, b_ - 1, c_ - 1, d_ - 1))) < 1e-9 for a_, b_, c_, d_ in it.permutations(range(1, 5), 4) for s_ in [np.trace(g[0] @ g[1] @ g[2] @ g[3] @ g[4]).real / 4])
check('M6', 'tr(gamma_h gamma_a gamma_b gamma_c gamma_d) = +-4 epsilon_abcd (sign = that of gamma_1...gamma_5)', okt)
eps_t = np.zeros((4, 4, 4, 4))
for perm in it.permutations(range(4)):
    eps_t[perm] = int(sp.LeviCivita(*perm))
Rc = rng.normal(size=(4, 4, 4, 4)); Rc = Rc - Rc.transpose(1, 0, 2, 3); Rc = Rc - Rc.transpose(0, 1, 3, 2)      # R^{ab} = (1/2) R^{ab}_{mn} theta^m ^ theta^n
E2 = np.einsum('am,bn->abmn', np.eye(4), np.eye(4)) - np.einsum('an,bm->abmn', np.eye(4), np.eye(4))           # theta^a ^ theta^b
ell_ = 1.7; Fc = Rc - E2 / ell_ ** 2
wedge = lambda A_, B_: 0.25 * np.einsum('mnrs,abmn,cdrs->abcd', eps_t, A_, B_)                                  # coefficient of the volume form
lhs_g = 0.25 * np.einsum('abcd,abcd->', eps_t, wedge(Fc, Fc) - wedge(Rc, Rc))
Rscal = np.einsum('abab->', Rc)
check('M6', '(1/4) eps_abcd (F^ab ^ F^cd - R^ab ^ R^cd) = -(1/l^2)(R - 6/l^2) vol with F^ab = R^ab - theta^a ^ theta^b/l^2: the Einstein-Hilbert term with Lambda l^2 = 3',
      abs(lhs_g + (Rscal - 6 / ell_ ** 2) / ell_ ** 2) < 1e-9)

print('eq. (18), Methods 7, Table 1')
M = mp.mpf(296); Chm = mp.mpf(60); eta0 = mp.mpf(295) / 296
alpha_s = mp.mpf(1) / 3 / mp.sqrt(8)
SF = mp.matrix([[1, mp.sqrt(nu * H)], [mp.sqrt(nu * H), 1 + M + Ncal]])
c24 = (SF ** -1)[0, 0]
delta = nu * H / (1 + M + Ncal)
alpha = Chm / M * mp.mpf(9) / 25 / 10 * c24
GFE2 = mp.mpf(9) / 10 * WW / M ** 2
W = mp.mpf(2) / 5 ** 1 if False else (mp.mpf(2) / 5) ** 48 * eta0 ** 9
GE2 = W ** 2
GF = mp.mpf('1.1663787e-5'); sGF = mp.mpf('0.0000006e-5')
E = mp.sqrt(GFE2 / GF)
print('     alpha_s = %s ; delta = %s ; 1/alpha = %s' % (mp.nstr(alpha_s, 12), mp.nstr(delta, 12), mp.nstr(1 / alpha, 15)))
print('     G_F E^2 = %s ; W = %s ; G E^2 = %s ; E = %s GeV ; G/G_F = %s' % (mp.nstr(GFE2, 12), mp.nstr(W, 11), mp.nstr(GE2, 12), mp.nstr(E, 10), mp.nstr(GE2 / GFE2, 9)))
check('18', 'alpha_s = 1/sqrt(72) = 0.1178511302; 1/72 = -Phi(1)/(4[1+Phi(1)]) = -Phi(i)/(6[1+Phi(i)])', abs(alpha_s - mp.mpf('0.1178511302')) < 1e-10
      and abs(-mPhi(mp.mpf(1)) / (4 * (1 + mPhi(mp.mpf(1)))) - mp.mpf(1) / 72) < 1e-30 and abs(-mPhi(mp.mpc(0, 1)) / (6 * (1 + mPhi(mp.mpc(0, 1)))) - mp.mpf(1) / 72) < 1e-30)
check('18', '(S_F^-1)_11 = 1/(1-delta) = 1.0000075736; 1/alpha = (10M/(C_h r0^2))(1-delta) = 137.0359991771', abs(c24 - 1 / (1 - delta)) < 1e-30 and abs(c24 - mp.mpf('1.0000075736')) < 1e-10
      and abs(1 / alpha - mp.mpf('137.0359991771')) < 1e-10)
check('18', '1/M^2 = 1.1413440e-5', abs(1 / M ** 2 - mp.mpf('1.1413440e-5')) < 5e-13)
check('18', 'G_F E^2 = (9/10) W_W/M^2 = 1.0268268587e-5; W = t0^48 eta0^9 = 7.685149637e-20; G E^2 = 5.9061524938e-39', abs(GFE2 / mp.mpf('1.0268268587e-5') - 1) < 1e-10
      and abs(W / mp.mpf('7.685149637e-20') - 1) < 1e-9 and abs(GE2 / mp.mpf('5.9061524938e-39') - 1) < 1e-10)
mpc2, smp = mp.mpf('0.93827208943'), mp.mpf('0.00000000029')
sE = E * sGF / GF / 2
Gm, sGm = mp.mpf('6.67430e-11'), mp.mpf('0.00015e-11')
hbarc = mp.mpf('0.1973269804e-15')          # GeV m
c_ = mp.mpf('299792458'); GeV = mp.mpf('1.602176634e-10')   # J
# G in natural units (GeV^-2): G_N = G * (GeV/c^2)^2 / (hbar c [J m]) ... G m1 m2 / r with m = E/c^2, energy in GeV: G_nat = G GeV^2/(c^4 hbar c)
G_nat = Gm * GeV / (c_ ** 4 * hbarc)
ratio_meas = G_nat / GF; s_ratio = ratio_meas * mp.sqrt((sGm / Gm) ** 2 + (sGF / GF) ** 2)
ratio_calc = GE2 / GFE2
print('     E = %s GeV (sigma from G_F %s): (E - m_p c^2)/sigma = %s ; relative difference %s' % (mp.nstr(E, 11), mp.nstr(sE, 3), mp.nstr((E - mpc2) / sE, 3), mp.nstr((E - mpc2) / mpc2, 3)))
print('     G/G_F: computed %s, measured %s +- %s : %s sigma' % (mp.nstr(ratio_calc, 9), mp.nstr(ratio_meas, 7), mp.nstr(s_ratio, 2), mp.nstr((ratio_calc - ratio_meas) / s_ratio, 3)))
am, sam = mp.mpf('137.035999177'), mp.mpf('0.000000021')
asm, sasm = mp.mpf('0.1180'), mp.mpf('0.0009')
print('     1/alpha: %s sigma ; alpha_s: %s sigma' % (mp.nstr((1 / alpha - am) / sam, 3), mp.nstr((alpha_s - asm) / sasm, 3)))
check('T1', 'Table 1: alpha_s -0.17 sigma, 1/alpha +0.004, E vs m_p c^2 +0.20 (5 parts in 10^8), G/G_F +0.02', abs((alpha_s - asm) / sasm + 0.17) < 0.01 and abs((1 / alpha - am) / sam - 0.004) < 0.003
      and abs((E - mpc2) / sE - 0.20) < 0.02 and abs((ratio_calc - ratio_meas) / s_ratio - 0.02) < 0.02 and abs((E - mpc2) / mpc2 - 5.4e-8) < 1e-8)
G_pred = ratio_calc * GF * c_ ** 4 * hbarc / GeV
sG_pred = G_pred * sGF / GF
cs, scs = mp.mpf('137.035999046'), mp.mpf('0.000000027'); rb, srb = mp.mpf('137.035999206'), mp.mpf('0.000000011')
bipm, sbipm = mp.mpf('6.67554e-11'), mp.mpf('0.00016e-11')
print('     G from G_F: %s +- %s ; CODATA uncertainty / this = %s ; against BIPM: %s sigma ; 1/alpha against Cs: %s, Rb: %s'
      % (mp.nstr(G_pred, 8), mp.nstr(sG_pred, 2), mp.nstr(sGm / sG_pred, 3), mp.nstr((G_pred - bipm) / sbipm, 3), mp.nstr((1 / alpha - cs) / scs, 3), mp.nstr((1 / alpha - rb) / srb, 3)))
check('D', 'Discussion: G = 6.674303(3)e-11 from G_F, about forty times more precise than CODATA, 7.7 sigma below the corrected BIPM value 6.67554(16)e-11; 1/alpha 4.9 sigma above Cs, 2.6 sigma below Rb',
      abs(G_pred - mp.mpf('6.674303e-11')) < 2e-17 and 35 < sGm / sG_pred < 50 and abs((G_pred - bipm) / sbipm + 7.7) < 0.1 and abs((1 / alpha - cs) / scs - 4.9) < 0.1 and abs((1 / alpha - rb) / srb + 2.6) < 0.1)
# stiffness 48 and the average over histories
lamA = np.linalg.eigvalsh(A16); wA, vA = np.linalg.eigh(A16); v0 = vA[:, -1]
lam2 = []
for row in cyc:
    A1 = np.zeros((16, 16), complex); A2 = np.zeros((16, 16), complex)
    for e_, (a_, b_) in enumerate(links):
        A1[b_, a_] += 1j * row[e_]; A1[a_, b_] -= 1j * row[e_]; A2[b_, a_] -= 0.5 * row[e_] ** 2; A2[a_, b_] -= 0.5 * row[e_] ** 2
    first = vA[:, :-1].conj().T @ A1 @ v0
    lam2.append(float(np.real(np.vdot(v0, A2 @ v0) + np.sum(np.abs(first) ** 2 / (wA[-1] - wA[:-1])))))
dlog = 1 / (8 * 0.25 - 5)
check('M7', 'a circulation lowers the largest root of A by |theta|^2/16 and moves the zero by |theta|^2/48 (d log zeta/d lambda = -1/3)', max(lam2) - min(lam2) < 1e-10 and abs(-1 / np.mean(lam2) - 16) < 1e-9
      and abs(dlog + 1 / 3) < 1e-12 and abs(np.mean(lam2) * dlog - 1 / 48) < 1e-10)
check('M7', 'the bilinear product (det q_S)^2 = (-1)^|S| equals the pairing with the conjugate, |det q_S|^2 = 1, for |S| = 0, 2 and is -1 for |S| = 3',
      all(abs((1j ** n_) ** 2 - (-1) ** n_) < 1e-12 and abs(abs(1j ** n_) ** 2 - 1) < 1e-12 for n_ in (0, 2, 3)) and (1j ** 3) ** 2 == -1)
check('M7', 'with the frame of the last two steps (h the last direction, k the one before), every step has three continuations that leave the plane F = {h, k}, and one, along k, that does not',
      all(sum(1 for s_ in range(5) if s_ != h2 and s_ not in (h2, k2)) == 3 for h2 in range(5) for k2 in range(5) if k2 != h2))
vbar = mp.log(mp.mpf(2) / 5) + mp.mpf(60) / 320 * mp.log(eta0)
avg = ((mp.mpf(2) / 5) * (1 - mp.mpf(60) / 320 + mp.mpf(60) / 320 * eta0)) ** 48
print('     exp(48 vbar) = %s ; [mean transmission per step]^48 = %s (ratio %s)' % (mp.nstr(mp.e ** (48 * vbar), 10), mp.nstr(avg, 10), mp.nstr(avg / mp.e ** (48 * vbar) - 1, 3)))
check('M7', 'W = exp(48 vbar), vbar = log t0 + (60/320) log eta0', abs(mp.e ** (48 * vbar) / W - 1) < 1e-30)
annealed = mF((mp.mpf(2) / 5) ** 3)                           # the average over histories of t0^(3 l) over the first-return length l
print('     average over histories: sum_l f_l t0^(3l) = F_ret(t0^3) = %s ; squared = %s' % (mp.nstr(annealed, 6), mp.nstr(annealed ** 2, 4)))
check('M7', 'an average over histories of t0^(3 l) (l the length of a first return) is F_ret(t0^3) = 1.15e-6; its square is 1.3e-12', abs(annealed ** 2 / mp.mpf('1.3e-12') - 1) < 0.03)
# read-backs (Methods 8): the measured values inverted, one quantity at a time, everything else as computed
# (24) the amplitude of a step in the factor a of (18): r0 = 1 - t0, r_v = (1 - 2 t0)/(1 - t0), W = t0^48 eta0^9
r0_a = mp.sqrt(10 * M * (1 - delta) / (Chm * am)); t0_a = 1 - r0_a; st0_a = r0_a * sam / am / 2
W_meas = mp.sqrt(ratio_meas * GFE2)
t0_G = (W_meas / eta0 ** 9) ** (mp.mpf(1) / 48); st0_G = t0_G * (s_ratio / ratio_meas) / 2 / 48
rv_s = asm * mp.sqrt(8); t0_s = (1 - rv_s) / (2 - rv_s); st0_s = sasm * mp.sqrt(8) / (2 - rv_s) ** 2
print('     (24) t0 from alpha: %s +- %s ; from G and G_F: %s +- %s ; from alpha_s: %s +- %s'
      % (mp.nstr(t0_a, 13), mp.nstr(st0_a, 2), mp.nstr(t0_G, 10), mp.nstr(st0_G, 2), mp.nstr(t0_s, 4), mp.nstr(st0_s, 1)))
check('M8', '(24) read-backs of t0 = 2/5: 0.400000000000(46) from alpha, 0.399999998(94) from G and G_F, 0.3998(9) from alpha_s',
      abs(t0_a - mp.mpf('0.4')) < st0_a and abs(st0_a - mp.mpf('4.6e-11')) < 1e-12 and abs(t0_G - mp.mpf('0.399999998')) < 1e-9 and abs(st0_G - mp.mpf('9.4e-8')) < 1e-9
      and abs(t0_s - mp.mpf('0.3998')) < 1e-4 and abs(st0_s - mp.mpf('0.0009')) < 1e-4)
# (25) M in the norm 1 + M + N of delta (alpha); M in M^-2 with E = m_p c^2 (G_F); the exponent of exp(48 vbar) (G, G_F); alpha_s^-2
dl_m = 1 - am * Chm * mp.mpf(9) / 25 / (10 * M)                      # the delta that reproduces the measured 1/alpha
M_a = nu * H / dl_m - 1 - Ncal; sM_a = nu * H / dl_m ** 2 * (1 - dl_m) * sam / am
M_F = mp.sqrt(mp.mpf(9) / 10 * WW / (GF * mpc2 ** 2)); sM_F = M_F * mp.sqrt((sGF / GF) ** 2 + (2 * smp / mpc2) ** 2) / 2
n_G = mp.log(W_meas) / vbar; sn_G = (s_ratio / ratio_meas) / 2 / abs(vbar)
n_s = 1 / asm ** 2; sn_s = 2 * sasm / asm ** 3
print('     (25) M from alpha: %s +- %s ; from G_F and m_p c^2: %s +- %s ; exponent from G and G_F: %s +- %s ; 1/alpha_s^2: %s +- %s'
      % (mp.nstr(M_a, 9), mp.nstr(sM_a, 1), mp.nstr(M_F, 10), mp.nstr(sM_F, 1), mp.nstr(n_G, 10), mp.nstr(sn_G, 1), mp.nstr(n_s, 4), mp.nstr(sn_s, 2)))
check('M8', '(25) read-backs of the integers: M = 296.000(6) from alpha, 296.00002(8) from G_F and m_p c^2; 48.00000(1) from G and G_F; 72(1) from alpha_s',
      abs(M_a - 296) < sM_a and abs(sM_a - mp.mpf('0.006')) < 5e-4 and abs(M_F - mp.mpf('296.00002')) < 1e-5 and abs(sM_F - mp.mpf('8e-5')) < 1e-5
      and abs(n_G - 48) < sn_G and abs(sn_G - mp.mpf('1.2e-5')) < 3e-6 and abs(n_s - 72) < sn_s and abs(sn_s - 1.1) < 0.1)
print('SUMMARY: %d of %d checks pass' % (sum(ok), len(ok)))
raise SystemExit(0 if all(ok) else 1)
