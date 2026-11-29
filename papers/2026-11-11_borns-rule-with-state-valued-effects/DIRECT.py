# -*- coding: utf-8 -*-
"""DIRECT.py -- the second method of the article: direct computation.

The article solves each of its equations analytically, step by step (Methods 1-7). This program does not follow those
steps. Its only input is the constraint:

    every effect is the state of a system of the same kind, a system's own earlier state included;
    all references have equal standing; probabilities are normalized.

Part 1 solves the constraint numerically for systems of one kind: the antiunitary conjugation is found by
minimizing the spread of the probability that a state is found in its own conjugate; the dimension, the observables,
the operator of a pair and the Wick rotation of a splitting are then computed from it. No matrix is typed in.
Part 2 follows one system found step by step by its own earlier state: the walk, its zeros, the step that keeps the
norm, and histories generated one step at a time, each step a complete measurement with four equal continuations.
Part 3 places in those histories the configurations that define the constants of the kept laws (two charges at
rest, two static colour sources, a contact of two currents, two masses at rest) and counts.
Part 4 sets three numbers side by side for each constant: counted in the histories, computed from the matrices of
the finite system by linear algebra, and measured.

What is solved, what is counted and what is composed.  The system (Part 1) is solved for numerically; the walk, its
zeros, the returns, the transitions of the system at rest and the events of Part 3 are computed from the matrices and
counted in the generated histories, without the closed forms of the article.  The counted quantities are then composed
into the four constants by the expressions of Methods 4 and 7 of the article (the ten intervals and the overlap H, the
repeated returns, the two-by-two block of the electric row, the contact, the transmission of the frame).  Three
quantities in the column "counted" are not counts: the amplitudes of a step (solved in Part 2), the stiffness 48 of the
critical zero (computed from the matrix of the sixteen states) and, in the contact, the overlap H (from the matrices).

Run:  python -I -B DIRECT.py      (numpy, scipy; about four minutes; writes DIRECT.out and the folder direct/
                                   with the data of the figures)
"""
import os, sys, time, math, itertools as it
import numpy as np
import scipy.linalg as sla
import scipy.optimize as sopt

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'direct')
os.makedirs(DATA, exist_ok=True)
OUT = open(os.path.join(HERE, 'DIRECT.out'), 'w', encoding='utf-8')
T0 = time.time()
NCHK = [0, 0]
NL = chr(10)


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    OUT.write(s + NL)
    OUT.flush()


def check(name, ok):
    NCHK[0] += 1
    NCHK[1] += bool(ok)
    say('  [%s] %s' % ('PASS' if ok else 'FAIL', name))
    return ok


def table(name, header, rows):
    with open(os.path.join(DATA, name), 'w', encoding='ascii') as fh:
        fh.write(' '.join(header) + NL)
        for r in rows:
            fh.write(' '.join(('%.10g' % x) if not isinstance(x, str) else x for x in r) + NL)


rng = np.random.default_rng(20261112)
I4 = np.eye(4)

# ====================================================================================================================
say('PART 0. THE INPUT: the constraint.')
say('  Every effect is the state of a system of the same kind, a system\'s own earlier state included;')
say('  all references have equal standing; probabilities are normalized.')

# ====================================================================================================================
say('')
say('PART 1. SYSTEMS OF ONE KIND, SOLVED NUMERICALLY')

# -------- 1.1 roles
say('')
say('1.1 Roles. A state is taken to the effect it defines by an antiunitary map Theta = J K (K complex conjugation,')
say('    J unitary). Constraint: the probability |<Theta v|v>|^2 that a state is found in its own conjugate is the')
say('    same for every state. Solved by minimizing its spread over J, in dimensions 2 to 6, from random starts.')


def unit_vectors(n, m):
    V = rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n))
    return V / np.linalg.norm(V, axis=1)[:, None]


def J_from(x, n):
    Z = (x[:n * n] + 1j * x[n * n:]).reshape(n, n)
    U, s_, Vh = np.linalg.svd(Z)
    return U @ Vh


def self_prob(J, V):
    return np.abs(np.einsum('mi,ij,mj->m', V, J.conj().T, V)) ** 2       # |<Theta v|v>|^2 = |v^T J^dag v|^2


best = {}
traces = {}
for n in range(2, 7):
    V = unit_vectors(n, 400)
    obj = lambda x: float(np.var(self_prob(J_from(x, n), V)))
    res_best = None
    for start in range(4):
        tr = []
        x0 = rng.normal(size=2 * n * n)
        r_ = sopt.minimize(obj, x0, method='BFGS', callback=lambda xk: tr.append(obj(xk)), options={'gtol': 1e-14, 'maxiter': 600})
        if res_best is None or r_.fun < res_best[0]:
            res_best = (r_.fun, J_from(r_.x, n), [obj(x0)] + tr)
    best[n] = res_best
    traces[n] = res_best[2]
    Jn = res_best[1]
    say('    dimension %d: least spread found %.2e ; mean probability %.2e ; |J + J^T| = %.1e ; |J conj(J) + I| = %.1e'
        % (n, res_best[0], float(np.mean(self_prob(Jn, V))), np.linalg.norm(Jn + Jn.T), np.linalg.norm(Jn @ Jn.conj() + np.eye(n))))
check('the spread vanishes in the even dimensions and in no odd one',
      all(best[n][0] < 1e-12 for n in (2, 4, 6)) and all(best[n][0] > 1e-4 for n in (3, 5)))
check('at every solution J is antisymmetric, that is Theta^2 = J conj(J) = -I, and the probability is zero for every state',
      all(np.linalg.norm(best[n][1] + best[n][1].T) < 1e-2 for n in (2, 4, 6)))
rows = []
for k in range(max(len(traces[n]) for n in traces)):
    rows.append([k] + [max(traces[n][min(k, len(traces[n]) - 1)], 1e-34) for n in range(2, 7)])
table('spread.dat', ['it', 'n2', 'n3', 'n4', 'n5', 'n6'], rows[:400])


def refine(Jn):
    """The solution lies on the branch J^T = -J; the nearest point of that branch, to machine precision."""
    A = (Jn - Jn.T) / 2
    U, s_, Vh = np.linalg.svd(A)
    return U @ Vh


Jsol = {n: refine(best[n][1]) for n in (2, 4, 6)}
check('refined on that branch: Theta^2 = -I to machine precision in dimensions 2, 4, 6',
      all(np.linalg.norm(Jsol[n] @ Jsol[n].conj() + np.eye(n)) < 1e-12 for n in (2, 4, 6)))

# -------- 1.2 answers
say('')
say('1.2 Answers. The answer "yes" of a system in the state v is the least projector that contains v and commutes')
say('    with Theta; the answer "no" must be an effect of the same kind.')
ranks = {}
for n in (2, 4, 6):
    Jn = Jsol[n]
    v = unit_vectors(n, 1)[0]
    w = Jn @ v.conj()
    Pv = np.outer(v, v.conj()) + np.outer(w, w.conj())
    ranks[n] = (np.linalg.matrix_rank(Pv, 1e-9), np.linalg.matrix_rank(np.eye(n) - Pv, 1e-9),
                np.linalg.norm(Pv @ Jn - Jn @ Pv.conj()))
    say('    dimension %d: rank of "yes" %d, rank of "no" %d' % (n, ranks[n][0], ranks[n][1]))
check('"yes" has rank two and commutes with Theta; "no" has the same rank only in dimension four',
      all(ranks[n][0] == 2 and ranks[n][2] < 1e-12 for n in ranks) and [n for n in ranks if ranks[n][1] == 2] == [4])
J = Jsol[4]
Th = lambda v: J @ v.conj()

# -------- 1.3 observables
say('')
say('1.3 Observables. The two-valued observables 2 P_v - I of 300 random states span a real space; its dimension')
say('    and an orthonormal basis are computed.')
Vs = unit_vectors(4, 300)
Qs = []
for v in Vs:
    w = Th(v)
    Qs.append(2 * (np.outer(v, v.conj()) + np.outer(w, w.conj())) - I4)
stack = np.array([np.concatenate([q.real.ravel(), q.imag.ravel()]) for q in Qs])
sv = np.linalg.svd(stack, compute_uv=False)
dimQ = int(np.sum(sv > 1e-9 * sv[0]))
gam = []
for q in Qs:
    x = q.copy()
    for g_ in gam:
        x = x - (np.trace(g_ @ x).real / 4) * g_
    nrm = math.sqrt(max(np.trace(x @ x).real / 4, 0))
    if nrm > 1e-6:
        gam.append(x / nrm)
    if len(gam) == dimQ:
        break
check('they span five dimensions', dimQ == 5 and len(gam) == 5)
anti = max(np.linalg.norm(gam[a] @ gam[b] + gam[b] @ gam[a] - 2 * (a == b) * I4) for a in range(5) for b in range(5))
check('an orthonormal basis is five anticommuting matrices of square one (largest residual %.1e): Dirac\'s algebra' % anti, anti < 1e-10)
check('every one of them commutes with Theta', all(np.linalg.norm(g_ @ J - J @ g_.conj()) < 1e-10 for g_ in gam))
prod5 = gam[0] @ gam[1] @ gam[2] @ gam[3] @ gam[4]
if np.allclose(prod5, -I4):
    gam[4] = -gam[4]
check('their product is the identity once the fifth is oriented', np.allclose(gam[0] @ gam[1] @ gam[2] @ gam[3] @ gam[4], I4))

# -------- 1.4 pair
say('')
say('1.4 Pair. The operators on two systems that are invariant under every common change of basis g commuting with')
say('    Theta, and under Theta applied to one factor, are computed as null spaces.')
aH = []
for a in range(4):
    for b in range(4):
        E = np.zeros((4, 4), complex)
        if a == b:
            E[a, a] = 1j
        elif a < b:
            E[a, b] = 1
            E[b, a] = -1
        else:
            E[a, b] = 1j
            E[b, a] = 1j
        aH.append(E)                                                     # a real basis of the anti-Hermitian matrices
lin = np.array([np.concatenate([(E @ J - J @ E.conj()).real.ravel(), (E @ J - J @ E.conj()).imag.ravel()]) for E in aH]).T
u_, s_, vt_ = np.linalg.svd(lin)
alg = [sum(c * E for c, E in zip(row, aH)) for row in vt_[np.sum(s_ > 1e-9):]]
check('the changes of basis that commute with Theta have ten generators', len(alg) == 10)
gs = [sla.expm(sum(c * X for c, X in zip(rng.normal(size=10), alg))) for _ in range(5)]
big = []
for g_ in gs:
    G2 = np.kron(g_, g_)
    big.append(np.kron(G2, np.eye(16)) - np.kron(np.eye(16), G2.T))      # vec of (G Y - Y G), row-major
u_, s_, vt_ = np.linalg.svd(np.vstack(big))
comm = [row.conj().reshape(16, 16) for row in vt_[np.sum(s_ > 1e-9):]]
comm = [Y for Y in comm if max(np.linalg.norm(np.kron(g_, g_) @ Y - Y @ np.kron(g_, g_)) for g_ in gs) < 1e-8]
check('the operators invariant under g x g are three-dimensional', len(comm) == 3)


def theta_on_second(Y):
    """Theta on the second factor: partial transpose there, conjugated by J."""
    T4 = Y.reshape(4, 4, 4, 4).transpose(0, 3, 2, 1).reshape(16, 16)
    KJ = np.kron(I4, J)
    return KJ @ T4 @ KJ.conj().T


Cm = np.array([Y.ravel() for Y in comm]).T
Tm = np.linalg.lstsq(Cm, np.array([theta_on_second(Y).ravel() for Y in comm]).T, rcond=None)[0]
ev_, vec_ = np.linalg.eig(Tm)
inv_sp = [sum(vec_[k, j] * comm[k] for k in range(3)) for j in range(3) if abs(ev_[j] - 1) < 1e-8]
check('Theta on one factor maps this space to itself with eigenvalues +1, +1, -1: two invariant operators',
      sorted(np.round(ev_.real, 8).tolist()) == [-1.0, 1.0, 1.0] and len(inv_sp) == 2)
Lop = np.kron(I4, I4) + sum(np.kron(g_, g_) for g_ in gam)
Sm = np.array([Y.ravel() for Y in inv_sp]).T
resid = np.linalg.norm(Sm @ np.linalg.lstsq(Sm, Lop.ravel(), rcond=None)[0] - Lop.ravel()) / np.linalg.norm(Lop)
resid1 = np.linalg.norm(Sm @ np.linalg.lstsq(Sm, np.eye(16).ravel(), rcond=None)[0] - np.eye(16).ravel()) / 4
check('they are the identity and L = I x I + sum_s gamma_s x gamma_s (residuals %.1e, %.1e)' % (resid1, resid), resid < 1e-8 and resid1 < 1e-8)
wL, vL = np.linalg.eigh(Lop)
levels = sorted({int(round(x)) for x in wL}, reverse=True)
mult = [int(np.sum(np.abs(wL - lv) < 1e-8)) for lv in levels]
say('    eigenvalues of L: %s with multiplicities %s' % (levels, mult))
check('L has the eigenvalues 6, 2, -2 with multiplicities 1, 10, 5', levels == [6, 2, -2] and mult == [1, 10, 5])
Om = vL[:, np.argmax(wL)]
red = Om.reshape(4, 4) @ Om.reshape(4, 4).conj().T
check('complete agreement is one entangled state, in which each system alone is I/4', np.allclose(red, I4 / 4))
worst = min(float(np.real(np.vdot(np.kron(a_, b_), (6 * np.eye(16) - Lop) @ np.kron(a_, b_))))
            for a_, b_ in zip(unit_vectors(4, 300), unit_vectors(4, 300)))
check('no product state agrees completely: 6 - <L> is at least 4 on products (least found %.3f)' % worst, worst > 4 - 1e-9)

# the sixteen pair states
rels = [m for m in range(32) if bin(m).count('1') % 2 == 0]
ri = {m: i for i, m in enumerate(rels)}
grade = {m: bin(m).count('1') for m in rels}


def word(m):
    w = I4.astype(complex)
    for a in range(5):
        if m >> a & 1:
            w = w @ gam[a]
    return w if np.allclose(w.conj().T, w) else 1j * w


basis = np.array([np.kron(word(m), I4) @ Om for m in rels]).T
check('the sixteen states (gamma_x x I) Omega, x an even product, are orthonormal; L = 6 - 2|x| on them',
      np.allclose(basis.conj().T @ basis, np.eye(16))
      and np.allclose(basis.conj().T @ Lop @ basis, np.diag([6 - 2 * grade[m] for m in rels])))

# -------- 1.5 splitting
say('')
say('1.5 Splitting. On the six antisymmetric states of a pair the form of eq. (1) is computed, and the map q that')
say('    keeps the norm and reverses the form on a part D is solved for from random starts.')


def pf4(A):
    return A[0, 1] * A[2, 3] - A[0, 2] * A[1, 3] + A[0, 3] * A[1, 2]


six = [Om] + [np.kron(g_, I4) @ Om for g_ in gam]
check('the six states are antisymmetric under the exchange of the two systems', all(np.allclose(s6.reshape(4, 4), -s6.reshape(4, 4).T) for s6 in six))
pfO = pf4(Om.reshape(4, 4))
form = np.array([[(pf4((six[a] + six[b]).reshape(4, 4)) - pf4(six[a].reshape(4, 4)) - pf4(six[b].reshape(4, 4))) / (2 * pfO)
                  for b in range(6)] for a in range(6)])
check('the form is xi_0^2 - sum_t xi_t^2 on these six directions', np.allclose(form, np.diag([1, -1, -1, -1, -1, -1])))


def split_eqs(x):
    al, be = x[0] + 1j * x[1], x[2] + 1j * x[3]
    e1, e2 = al + be, al - be                                          # the values of q off D and on D
    return [abs(e1) ** 2 - 1, abs(e2) ** 2 - 1, (e1 * e1 - 1).real, (e1 * e1 - 1).imag, (e2 * e2 + 1).real, (e2 * e2 + 1).imag]


sols = set()
for trial in range(60):
    r_ = sopt.least_squares(split_eqs, rng.normal(size=4), xtol=1e-15, ftol=1e-15, gtol=1e-15)
    if r_.cost < 1e-24:
        al, be = r_.x[0] + 1j * r_.x[1], r_.x[2] + 1j * r_.x[3]
        sols.add((complex(np.round(al + be, 8)), complex(np.round(al - be, 8))))
say('    solutions (value off D, value on D): %s' % sorted(sols, key=lambda z: (z[0].real, z[1].imag)))
check('q is +-1 off D and +-i on D: q_D = I - P_D + i P_D up to a sign and a conjugation; det q_D = i^d',
      sols == {(1 + 0j, 1j), (1 + 0j, -1j), (-1 + 0j, 1j), (-1 + 0j, -1j)})
keep_move = []
for d in range(4):
    keep = d * (d - 1) // 2 + (6 - d) * (5 - d) // 2
    Dset = list(range(d))
    gens = [(a, b) for a in range(6) for b in range(a + 1, 6)]
    kept = [(a, b) for (a, b) in gens if (a in Dset) == (b in Dset)]
    centre = 0
    for (a, b) in kept:                                                # a kept rotation that commutes with every kept one
        Rab = np.zeros((6, 6))
        Rab[a, b], Rab[b, a] = 1, -1
        ok = True
        for (c, e) in kept:
            Rce = np.zeros((6, 6))
            Rce[c, e], Rce[e, c] = 1, -1
            ok &= np.allclose(Rab @ Rce, Rce @ Rab)
        centre += ok
    keep_move.append((len(kept), 15 - len(kept), centre))
say('    splittings d|6-d, d = 0..3: rotations that keep it, that move it, central ones: %s' % keep_move)
check('four splittings keep 15, 10, 7, 6 rotations; only 2|4 has a central one',
      keep_move == [(15, 0, 0), (10, 5, 0), (7, 8, 1), (6, 9, 0)])

# ====================================================================================================================
say('')
say('PART 2. ONE SYSTEM AND ITS OWN EARLIER STATE')

# -------- 2.1 the step and the law
say('')
say('2.1 The step and the law. One step is one two-valued observable gamma_s applied by the earlier state.')
Gam = [basis.conj().T @ np.kron(gam[s], I4) @ basis for s in range(5)]
FULL = 31
gmove = [FULL ^ (1 << s) for s in range(5)]
check('gamma_s takes the pair state x to the single pair state x + g_s, g_s the four directions other than s, with a phase',
      all([rels[i] for i in range(16) if abs(Gam[s][i, ri[m]]) > 1e-9] == [m ^ gmove[s]] for s in range(5) for m in rels))
sgn = np.zeros((5, 32), complex)
for s in range(5):
    for m in rels:
        sgn[s, m] = Gam[s][ri[m ^ gmove[s]], ri[m]]
sgk = np.zeros((5, 32), np.int8)
for s in range(5):
    for m in rels:
        sgk[s, m] = int(round(np.angle(sgn[s, m]) / (np.pi / 2))) % 4
check('the phases are powers of i; the same observable twice returns the pair state (no comparison)',
      np.allclose(1j ** sgk[:, rels].astype(float), sgn[:, rels]) and all(np.allclose(g_ @ g_, I4) for g_ in gam))
recs = [(m, t) for m in rels for t in range(5)]
rix = {r: i for i, r in enumerate(recs)}
B = np.zeros((80, 80))
Bs = np.zeros((80, 80), complex)
for (m, t) in recs:
    for s in range(5):
        if s != t:
            B[rix[(m ^ gmove[s], s)], rix[(m, t)]] = 1
            Bs[rix[(m ^ gmove[s], s)], rix[(m, t)]] = sgn[s, m]
ok = True
for n in range(2, 8):
    lhs = np.trace(np.linalg.matrix_power(B, n))
    rhs = 0.0
    for wd in it.product(range(5), repeat=n):
        if any(wd[i] == wd[(i + 1) % n] for i in range(n)):
            continue
        g_ = I4.astype(complex)
        for s in wd:
            g_ = gam[s] @ g_
        rhs += abs(np.trace(g_)) ** 2
    ok &= abs(lhs - rhs) < 1e-6
check('the number of closed histories of n steps is the sum of the Born squares of their amplitudes, Tr B^n = sum |Tr gamma(w)|^2 (n = 2..7)', ok)
evB = np.linalg.eigvals(B)
zeros = 1 / evB
crit = zeros[np.argmin(np.abs(zeros))]
say('    zeros of det(I - uB): the least in modulus is u = %.12f %+.1ei ; the next have modulus %.6f'
    % (crit.real, crit.imag, np.sort(np.abs(zeros))[1]))
check('the four continuations of a step are complete, 4u = 1, exactly at the only zero inside |u| < 1/2',
      abs(crit - 0.25) < 1e-10 and np.sort(np.abs(zeros))[1] > 0.5 - 1e-6 and np.allclose(B.sum(axis=0), 4))
A16 = np.zeros((16, 16))
for m in rels:
    for s in range(5):
        A16[ri[m ^ gmove[s]], ri[m]] = 1
uu = 0.137
check('eliminating the last direction leaves the pair operator and one number: det(I - uB) = (1-u^2)^24 u^16 det[(6 - L) + chi(u)]',
      abs(np.linalg.slogdet(np.eye(80) - uu * B)[1]
          - (24 * math.log(1 - uu * uu) + 16 * math.log(uu)
             + np.linalg.slogdet(6 * np.eye(16) - np.diag([6 - 2 * grade[m] for m in rels]) + ((1 - uu) * (1 - 4 * uu) / uu) * np.eye(16))[1])) < 1e-9)
zr = {}
for z_ in zeros:
    key = (round(z_.real, 6), round(z_.imag, 6))
    zr[key] = zr.get(key, 0) + 1
table('zeros.dat', ['re', 'im', 'mult'], [[k[0], k[1], v] for k, v in sorted(zr.items())])

# -------- 2.2 the frame and the splitting carried
say('')
say('2.2 The frame, and the splitting carried.')
h_, k_ = 0, 1
r1 = np.kron(gam[h_], I4) @ Om
r2 = np.kron(gam[h_] @ gam[k_], I4) @ Om
check('the present with itself, with one step before and with two steps before: L = 6, -2, 2 (reference, direction h, plane F)',
      np.allclose(Lop @ Om, 6 * Om) and np.allclose(Lop @ r1, -2 * r1) and np.allclose(Lop @ r2, 2 * r2))
hk = gam[h_] @ gam[k_]
Hk = (I4 + 1j * gam[k_]) / np.sqrt(2)
check('a step is a quarter turn and the least closed history h k h k a full turn, -I; the rotation i gamma_h of the own time is the rotation gamma_h gamma_k of the plane',
      np.allclose(hk @ hk, -I4) and np.allclose(gam[h_] @ gam[k_] @ gam[h_] @ gam[k_], -I4) and np.allclose(Hk @ (1j * gam[h_]) @ Hk.conj().T, hk))
Town = 1j * gam[h_]
check('the own time advances on the steps along h and is reversed by the others',
      np.allclose(gam[h_] @ Town @ gam[h_], Town) and all(np.allclose(gam[s] @ Town @ gam[s], -Town) for s in range(1, 5)))


def lead(Bm):
    w_ = np.linalg.eigvals(Bm)
    return w_[np.argmax(abs(w_))]


rows = []
carried_ok, alone_ok = True, True
for d, S in ((0, set()), (1, {0}), (2, {0, 1}), (3, {2, 3, 4})):
    Bdir = np.zeros((80, 80), complex)
    for (m, t) in recs:
        for s in range(5):
            if s != t:
                Bdir[rix[(m ^ gmove[s], s)], rix[(m, t)]] = 1j if s in S else 1
    la, lc = lead(Bdir), lead((1j ** d) * B)
    ua, uc = 1 / la, 1 / lc
    rows.append([d, uc.real, uc.imag, ua.real, ua.imag, abs(la)])
    carried_ok &= abs(abs(uc) - 0.25) < 1e-10
    alone_ok &= (d == 0) or abs(la) < 4 - 1e-3
    say('    d = %d: carried on every step, the zero is at u = %+.4f %+.4fi (modulus %.4f); with the phase only on the steps along the'
        ' rotated directions the leading root is %.4f' % (d, uc.real, uc.imag, abs(uc), abs(la)))
table('points.dat', ['d', 'cre', 'cim', 'are', 'aim', 'root'], rows)
check('carried on every step the critical zero stays on |u| = 1/4, at the four points i^d/4 (up to conjugation)', carried_ok)
check('with the phase only on the steps along the rotated directions the root falls below 4: the four continuations are no longer complete', alone_ok)

# -------- 2.3 the step that keeps the norm
say('')
say('2.3 The step that keeps the norm. X = p I + q 11^T on d alternatives with X^T X = I, solved from random starts.')
coin = {}
for d in (5, 3):
    found = set()
    for trial in range(40):
        r_ = sopt.least_squares(lambda x: [x[0] ** 2 - 1, 2 * x[0] * x[1] + d * x[1] ** 2], rng.normal(size=2), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if r_.cost < 1e-24:
            found.add((round(float(r_.x[0]), 9), round(float(r_.x[1]), 9)))
    moving = sorted(s_ for s_ in found if abs(s_[1]) > 1e-6)
    p_, q_ = moving[0]
    for newton in range(4):                                             # the same two equations, to machine precision
        Fv = np.array([p_ * p_ - 1, 2 * p_ * q_ + d * q_ * q_])
        Jv = np.array([[2 * p_, 0], [2 * q_, 2 * p_ + 2 * d * q_]])
        p_, q_ = np.array([p_, q_]) - np.linalg.solve(Jv, Fv)
    coin[d] = (abs(q_), abs(p_ + q_))
    say('    d = %d: solutions (p, q) = %s ; the two with q != 0 transmit %.6f and return %.6f' % (d, sorted(found), abs(q_), abs(p_ + q_)))
t0, r0 = coin[5]
tv, rv = coin[3]
check('the step that keeps the norm transmits 2/d and returns 1 - 2/d: (t0, r0) = (%.4f, %.4f), (t_v, r_v) = (%.4f, %.4f)' % (t0, r0, tv, rv),
      abs(t0 - 0.4) < 1e-9 and abs(r0 - 0.6) < 1e-9 and abs(tv - 2 / 3) < 1e-9 and abs(rv - 1 / 3) < 1e-9)
Rv = np.zeros((80, 80))
for (m, t) in recs:
    Rv[rix[(m ^ gmove[t], t)], rix[(m, t)]] = 1
Ust = t0 * B - r0 * Rv
check('on the walk U = t0 B - r0 R (R the reversal of the last step) is unitary', np.allclose(Ust.T @ Ust, np.eye(80)))

# -------- 2.4 histories
say('')
say('2.4 Histories, generated one step at a time: each step one complete measurement with four equal continuations.')
closing = [rix[(0, t)] for t in range(5)]


def history(T, seed):
    g = np.random.default_rng(seed)
    s0 = int(g.integers(5))
    m0 = int(rels[g.integers(16)])
    jumps = (1 + g.integers(0, 4, size=T)).astype(np.int8)
    s = ((s0 + np.cumsum(jumps, dtype=np.int64)) % 5).astype(np.int8)
    del jumps
    gm = np.array(gmove, np.int8)[s]
    m = np.bitwise_xor.accumulate(gm)
    m ^= np.int8(m0)
    del gm
    mprev = np.empty_like(m)
    mprev[0] = m0
    mprev[1:] = m[:-1]
    c = (np.cumsum(sgk[s, mprev], dtype=np.int64) % 4).astype(np.int8)
    sprev = np.empty_like(s)
    sprev[0] = s0
    sprev[1:] = s[:-1]
    return s, m, c, sprev, mprev


T = 40_000_000
s_A, m_A, c_A, sp_A, mp_A = history(T, 1)
say('    one history of %d steps (%.0f s)' % (T, time.time() - T0))
check('no step repeats the last direction, and the four others are taken equally often',
      np.all(s_A != sp_A) and abs(np.mean(s_A == (sp_A + 1) % 5) - 0.25) < 1e-3)
gtab = np.array([bin(x).count('1') for x in range(32)], np.int8)
ret_t = np.flatnonzero(m_A == 0)
ell = np.diff(ret_t)
rk = (c_A[ret_t[1:]].astype(np.int64) - c_A[ret_t[:-1]]) % 4
check('every return to complete agreement has the amplitude +1 or -1', np.all(rk % 2 == 0))
rs = (1j ** rk.astype(float)).real
Lmax = 400
fl = np.bincount(ell, minlength=Lmax)[:Lmax] / len(ell)
nc = [i for i in range(80) if i not in closing]
P = B / 4
Ps = Bs / 4
Q = P[np.ix_(nc, nc)]
Qsg = Ps[np.ix_(nc, nc)]
start = np.zeros(75)
start[[nc.index(j) for j in np.flatnonzero(P[:, closing[0]])]] = 0.25
starts_s = np.zeros(75, complex)
for j in np.flatnonzero(P[:, closing[0]]):
    starts_s[nc.index(j)] = Ps[j, closing[0]]
exit_ = P[np.ix_(closing, nc)].sum(axis=0)
exit_s = Ps[np.ix_(closing, nc)].sum(axis=0)
f_ex = np.zeros(Lmax)
phi_ex = np.zeros(Lmax, complex)
vu, vs = start.copy(), starts_s.copy()
for Lq in range(2, Lmax):
    f_ex[Lq] = exit_ @ vu
    phi_ex[Lq] = exit_s @ vs
    vu = Q @ vu
    vs = Qsg @ vs
phi_ex = phi_ex.real
Fser = lambda z: sum(f_ex[Lq] * z ** Lq for Lq in range(Lmax))
dFser = lambda z: sum(Lq * f_ex[Lq] * z ** (Lq - 1) for Lq in range(1, Lmax))
Phiser = lambda z: sum(phi_ex[Lq] * z ** Lq for Lq in range(Lmax))
mean_ret_ex = float(dFser(1.0))
say('    returns counted: %d ; mean length %.4f ; from the matrix of the walk %.6f ; signed sum counted %.6f, from the matrix %.6f'
    % (len(ell), ell.mean(), mean_ret_ex, rs.mean(), Phiser(1.0)))
check('every history returns (total probability %.9f); the mean return is 16 steps, counted within 0.1 per cent' % Fser(1.0),
      abs(Fser(1.0) - 1) < 1e-9 and abs(mean_ret_ex - 16) < 1e-6 and abs(ell.mean() - 16) < 0.016)
check('the lengths of the returns counted in the history follow those of the matrix (largest difference %.1e)' % np.max(np.abs(fl[:60] - f_ex[:60])),
      np.max(np.abs(fl[:60] - f_ex[:60])) < 5e-4)
table('returns.dat', ['l', 'counted', 'matrix'], [[Lq, fl[Lq], f_ex[Lq]] for Lq in range(2, 61)])
i0 = ret_t[20]
table('history.dat', ['t', 'L', 's'], [[j, 6 - 2 * int(gtab[m_A[i0 + j]]), int(s_A[i0 + j])] for j in range(0, 201)])

say('')
say('    A system at rest keeps h. Its present (the five states at complete agreement and the state that leaves it along h)')
say('    is set aside; the transitions between the other 74 states are counted in the history.')
rec_hidden = (m_A[:-1] == 0) | ((m_A[:-1] == gmove[h_]) & (s_A[:-1] == h_))
rec_ = ~rec_hidden
nxt = s_A[1:]
code = (m_A[:-1].astype(np.int64) * 5 + s_A[:-1]) * 5 + nxt
codes, counts = np.unique(code[rec_], return_counts=True)
M_count = len(codes)
cL_meas = float(np.mean(nxt[rec_] == h_))
cj_meas = float(np.mean(nxt[rec_] == k_))
qh_meas = float(np.mean(rec_ & (nxt == h_)))
wts = counts / counts.sum() * M_count
alongh = (codes % 5) == h_
order = np.argsort(~alongh, kind='stable')
table('weights.dat', ['i', 'w', 'h'], [[j + 1, wts[o], int(alongh[o])] for j, o in enumerate(order)])
hidden = set([(0, t) for t in range(5)] + [(gmove[h_], h_)])
keptr = [r for r in recs if r not in hidden]
kix = {r: i for i, r in enumerate(keptr)}
deps = [(a, s) for a in keptr for s in range(5) if s != a[1]]
dix = {d_: i for i, d_ in enumerate(deps)}


def arrivals(state):
    if state in kix:
        return {state: 1.0}
    out = {}
    m, t = state
    for s in range(5):
        if s != t:
            for c_, p_ in arrivals((m ^ gmove[s], s)).items():
                out[c_] = out.get(c_, 0.0) + p_ / 4
    return out


M_ex = len(deps)
arr_of = [arrivals((a[0] ^ gmove[s], s)) for (a, s) in deps]


def WC(marks=None):
    Wm = np.zeros((len(keptr), len(keptr)))
    for i, (a, s) in enumerate(deps):
        w_ = 0.25 * (1.0 if marks is None else marks[i])
        for c_, p_ in arr_of[i].items():
            Wm[kix[c_], kix[a]] += w_ * p_
    return Wm


W0 = WC()
C_h = sum(1 for (a, s) in deps if s == h_)
C_k = sum(1 for (a, s) in deps if s == k_)
cL_ex, eta_ex = C_h / M_ex, 5 * C_k / M_ex
say('    counted: %d distinct transitions; share along h %.6f, along another direction %.6f; weights between %.4f/M and %.4f/M'
    % (M_count, cL_meas, cj_meas, wts.min(), wts.max()))
say('    from the matrix: %d states, %d transitions, %d along h, %d along each other direction' % (len(keptr), M_ex, C_h, C_k))
check('the reduced walk is doubly stochastic: every one of its M = 296 transitions has the weight 1/M',
      (len(keptr), M_ex, C_h, C_k) == (74, 296, 60, 59) and np.allclose(W0.sum(axis=0), 1) and np.allclose(W0.sum(axis=1), 1))
check('counted in the history: 296 transitions of equal weight within 2 per cent, the share along h within 4e-4 of 60/296',
      M_count == 296 and abs(wts - 1).max() < 0.02 and abs(cL_meas - cL_ex) < 4e-4)
OUT.flush()

# -------- 2.5 mass
say('')
say('2.5 Mass. A phase mu on a step at rest and a phase k on a step of translation, composed numerically.')
rows = []
worst_d = 0.0
for mu in (0.0, 0.25, 0.5):
    for kk in np.linspace(0.0, 1.2, 25):
        Uq = sla.expm(-1j * kk * gam[2]) @ sla.expm(-1j * mu * gam[h_])
        om = float(np.min(np.abs(np.angle(np.linalg.eigvals(Uq)))))
        worst_d = max(worst_d, abs(math.cos(om) - math.cos(mu) * math.cos(kk)))
        rows.append([mu, kk, om, math.sqrt(mu * mu + kk * kk)])
table('dispersion.dat', ['mu', 'k', 'omega', 'rel'], rows)
check('the phase per step obeys cos(omega) = cos(mu) cos(k) (largest difference %.1e): E^2 = m^2 + p^2 at long wavelength' % worst_d, worst_d < 1e-12)
vt = np.eye(5) - 1 / 5
eps_, m_ = 1e-3, 0.6
ucm = 0.25 - eps_ ** 2 * m_ ** 2 / 24
chi_ = (1 - ucm) * (1 - 4 * ucm) / ucm
pvec = vt @ rng.normal(size=5)
pvec /= np.linalg.norm(pvec)
ap = np.sum(np.exp(1j * eps_ * (vt @ pvec)))
Qk = ((chi_ + 5) ** 2 - abs(ap) ** 2) / (5 * eps_ ** 2)
check('on the chart the kernel of the law is m^2 + p^2 with u = 1/4 - eps^2 m^2/24 (found %.6f for m = 0.6, |p| = 1)' % Qk, abs(Qk - (m_ ** 2 + 1)) < 1e-4)

say('    The static response of the law at its critical zero between two places of the chart (a torus of 80^3 cells).')
ptv = {1: np.array([1, 0, 0]), 2: np.array([0, 1, 0]), 3: np.array([0, 0, 1]), 4: np.array([-1, -1, -1]), 0: np.array([0, 0, 0])}
P3 = np.array([[0, .75, -.25, -.25, -.25], [0, -.25, .75, -.25, -.25], [0, -.25, -.25, .75, -.25]])
physp = lambda n: np.asarray(n) @ P3
Ls = 80
kf = 2 * np.pi * np.fft.fftfreq(Ls)
K1, K2, K3 = np.meshgrid(kf, kf, kf, indexing='ij')
kv = np.stack([K1, K2, K3], -1).reshape(-1, 3)
del K1, K2, K3
arcs = [(sh, t) for sh in range(2) for t in range(5)]
aix = {a_: i for i, a_ in enumerate(arcs)}
Gsum = np.zeros(kv.shape[0], complex)
for c0 in range(0, kv.shape[0], 32768):
    kc = kv[c0:c0 + 32768]
    Bk = np.zeros((kc.shape[0], 10, 10), complex)
    for (sh, t) in arcs:
        for s in range(5):
            if s == t:
                continue
            dvec = ptv[s] if sh == 0 else -ptv[s]
            Bk[:, aix[(1 - sh, s)], aix[(sh, t)]] = np.exp(-1j * kc @ dvec)
    Kk = np.eye(10)[None] - 0.25 * Bk
    zero = np.all(np.abs(kc) < 1e-12, axis=1)
    Kk[zero] = np.eye(10)
    Gi = np.linalg.inv(Kk)
    Gi[zero] = 0
    Gsum[c0:c0 + 32768] = Gi.sum(axis=(1, 2))
    del Bk, Kk, Gi
Gr = np.fft.ifftn(Gsum.reshape(Ls, Ls, Ls)).real
del Gsum, kv
coef = []
rows = []
for dn in ([1, 0, 0], [1, 1, 0], [2, -1, 0], [1, 2, 3]):
    dn = np.array(dn)
    pts = []
    for mstep in range(1, 60):
        nvec = mstep * dn
        rr_ = float(np.linalg.norm(physp(nvec)))
        if rr_ > 20:
            break
        if rr_ >= 4:
            pts.append((rr_, Gr[nvec[0] % Ls, nvec[1] % Ls, nvec[2] % Ls]))
    rr = np.array([q[0] for q in pts])
    Xf = np.stack([1 / (4 * math.pi * rr), np.ones_like(rr), rr ** 2], 1)      # the torus adds a constant and a term in r^2
    sol = np.linalg.lstsq(Xf, np.array([q[1] for q in pts]), rcond=None)[0]
    coef.append(sol[0])
    for (r__, g__) in pts:
        rows.append([r__, (g__ - sol[1] - sol[2] * r__ ** 2), sol[0] / (4 * math.pi * r__)])
C_all = float(np.mean(coef))
table('potential.dat', ['r', 'G', 'fit'], sorted(rows))
say('    number in front of 1/(4 pi r) in four directions: %s' % ', '.join('%.3f' % c_ for c_ in coef))
check('the static response is 1/r, the same in every direction (spread %.1f per cent)' % (100 * (max(coef) / min(coef) - 1)), max(coef) / min(coef) - 1 < 0.03)
OUT.flush()

# -------- 2.6 one norm
say('')
say('2.6 One norm. A source on transitions of the system at rest, found by its own earlier state or by another system.')
lamW = lambda Wm: float(np.max(np.linalg.eigvals(Wm).real))


def shift(sel):
    e_ = 1e-5
    mp_ = np.array([math.exp(e_) if sel(i) else 1.0 for i in range(M_ex)])
    mm_ = np.array([math.exp(-e_) if sel(i) else 1.0 for i in range(M_ex)])
    return (math.log(lamW(WC(mp_))) - math.log(lamW(WC(mm_)))) / (2 * e_)


sh_h = shift(lambda i: deps[i][1] == h_)
sh_1 = shift(lambda i: i == 17)
check('found by its own earlier state: a source on the transitions along h moves the zero by %.6f = 60/296; on one transition by %.6f = 1/296' % (sh_h, sh_1),
      abs(sh_h - 60 / 296) < 1e-7 and abs(sh_1 - 1 / 296) < 1e-7)
Pd = np.zeros((M_ex, M_ex))
for i, (a, s) in enumerate(deps):
    for c_, p_ in arr_of[i].items():
        for s2 in range(5):
            if s2 != c_[1]:
                Pd[dix[(c_, s2)], i] += p_ / 4
Xh = np.array([1.0 if s == h_ else 0.0 for (a, s) in deps])
Xh /= np.linalg.norm(Xh)
zc = 1 - 1e-7
res_h = (1 - zc) * (Xh @ np.linalg.solve(np.eye(M_ex) - zc * Pd, Xh))
check('found by another system: between two sources, each the normalized state on the transitions along h, the residue of the pole is %.6f = 60/296' % res_h,
      abs(res_h - 60 / 296) < 1e-5)
ia, ib = 17, 203


def pole2(dl):
    def Fdet(ja, jb):
        mk = np.ones(M_ex)
        mk[ia] = math.exp(ja)
        mk[ib] = math.exp(jb)
        return -np.linalg.slogdet(np.eye(len(keptr)) - (1 - dl) * WC(mk))[1]
    hh = dl * 4
    return dl * dl * (Fdet(hh, hh) - Fdet(hh, -hh) - Fdet(-hh, hh) + Fdet(-hh, -hh)) / (4 * hh * hh)


dpole = 2 * pole2(1e-4) - pole2(2e-4)
check('two sources on one transition each give at the pole the product of their weights, 1/M^2 (found %.4e, 1/M^2 = %.4e)' % (dpole, 1 / M_ex ** 2),
      abs(dpole * M_ex ** 2 - 1) < 0.01)
m_occ = np.linalg.solve(np.eye(M_ex - 1) - np.delete(np.delete(Pd, ia, 0), ia, 1), np.delete(Pd[:, ia], ia))
check('between two recurrences of one transition the history passes every other transition once on average', np.allclose(m_occ, 1))
Kr = np.eye(6) + 0.3 * (rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6)))
Xs, Ys = unit_vectors(6, 1)[0], unit_vectors(6, 1)[0]
born = np.trace(np.linalg.inv(Kr.conj().T) @ np.outer(Ys, Ys.conj()) @ np.linalg.inv(Kr) @ np.outer(Xs, Xs.conj())).real
check('between a preparation and a detection the two-source term is |Y^dag K^-1 X|^2', abs(born - abs(np.vdot(Ys, np.linalg.inv(Kr) @ Xs)) ** 2) < 1e-12)

# -------- 2.7 channels and orientations
say('')
say('2.7 Channels, and the two orientations of time.')
turn_rec = [i for i, (m, t) in enumerate(recs) if grade[m] == 2]
arr = np.zeros(16)
for i in turn_rec:
    for j in np.flatnonzero(B[:, i]):
        arr[ri[recs[j][0]]] += 0.25 / len(turn_rec)
arr_turn = np.array([arr[ri[m]] if grade[m] == 2 else 0 for m in rels])
f_ex_ = float(np.sum(arr_turn ** 2))
r0_walk = float(arr_turn.sum())
check('a system on the ten tensor states is on them after a step with the share %.6f = r0, on each alike; two such systems are then in the same one with f = %.6f = r0^2/10'
      % (r0_walk, f_ex_), abs(r0_walk - r0) < 1e-12 and abs(f_ex_ - r0 ** 2 / 10) < 1e-12)
rho10 = np.eye(10) / 10
SW = np.zeros((100, 100))
for i in range(10):
    for j in range(10):
        SW[i * 10 + j, j * 10 + i] = 1
same10 = float(np.trace(SW @ np.kron(rho10, rho10)))
check('eq. (1) on n equal states: the same state with 1/n, different states with 1 - 1/n (ten states: %.2f and %.2f)' % (same10, 1 - same10), abs(same10 - 0.1) < 1e-12)
Fp1 = mean_ret_ex
Phi1 = float(Phiser(1.0))


def H_of(nu, Fp):
    tau_ = [0, 0.25, 0.5, 0.75, 0.75 + Fp / 4]
    D_ = [abs(a - b) for a, b in it.combinations(tau_, 2)]
    Mp_ = sum(math.exp(-nu * d) for d in D_) / 10
    Mm_ = sum(math.exp(nu * d) for d in D_) / 10
    return (Mp_ * Mm_) ** -1.5, D_


nu_ex = f_ex_ / Fp1
H_ex, D_ex = H_of(nu_ex, Fp1)
say('    times of the five directions (periods): 0, 1/4, 1/2, 3/4 and 3/4 + (mean return)/4 = %.4f ; 1/|signed sum of returns| = %.4f steps' % (0.75 + Fp1 / 4, -1 / Phi1))
say('    ten intervals: mean %.4f, variance %.6f ; fidelity of the two orientations on three directions H = %.11f' % (np.mean(D_ex), np.var(D_ex), H_ex))
check('the fifth time, one mean return after the fourth, is 19 steps = 1/|Phi(1)|; the intervals have mean 2 and variance 61/16',
      abs(3 + Fp1 - 19) < 1e-6 and abs(-1 / Phi1 - 19) < 1e-6 and abs(np.mean(D_ex) - 2) < 1e-9 and abs(np.var(D_ex) - 61 / 16) < 1e-9)


def N_law(H, K=40):
    tot = 0
    for kq in range(1, K + 1):
        zk = 4 * (1j * math.sqrt(H) / 4) ** kq
        tot += (-Phiser(zk) if kq % 2 else Fser(zk))
    return tot.real


def N_count(H, ell_, rs_, K=12):
    tot = np.zeros(len(ell_), complex)
    L_ = ell_.astype(float)
    for kq in range(1, K + 1):
        zk = 4 * (1j * math.sqrt(H) / 4) ** kq
        w_ = zk ** L_
        tot += (-rs_ * w_) if kq % 2 else w_
    v_ = tot.real
    return float(v_.mean()), float(v_.std() / math.sqrt(len(v_)))


WW_law = lambda H: math.sqrt(H) * float(dFser(math.sqrt(H))) / Fp1
Nc = 20_000_000
gC = np.random.default_rng(7)
tau_c = gC.integers(ret_t[0] + 1, ret_t[-1] + 1, size=Nc)
lc = ell[np.searchsorted(ret_t, tau_c, side='left') - 1]
del tau_c
rowsW, rowsN = [], []
okW, okN = True, True
for Hs in (0.99997, 0.999, 0.99, 0.95, 0.9, 0.8, 0.7, 0.6, 0.5, 0.4):
    x_ = Hs ** (lc / 2.0)
    mW, sW = float(np.mean(x_)), float(np.std(x_) / math.sqrt(Nc))
    rowsW.append([Hs, mW, sW, WW_law(Hs)])
    okW &= abs(mW - WW_law(Hs)) < 5 * sW + 1e-7
    mN, sN = N_count(Hs, ell, rs)
    rowsN.append([Hs, mN, sN, N_law(Hs)])
    okN &= abs(mN - N_law(Hs)) < 5 * sN + 1e-7
table('sweepW.dat', ['H', 'counted', 'se', 'matrix'], rowsW)
table('sweepN.dat', ['H', 'counted', 'se', 'matrix'], rowsN)
check('a source at one step of a return, placed uniformly along the history: the counted norm follows that of the matrix over a sweep of H', okW)
check('the returns repeated at the phase of the own time: counted, they follow those of the matrix over the sweep', okN)
N_ex = N_law(H_ex)
WW_ex = WW_law(H_ex)
say('    at the fidelity of the system itself: N(H) = %.10f, W_W = %.10f' % (N_ex, WW_ex))
OUT.flush()

# ====================================================================================================================
say('')
say('PART 3. TWO SYSTEMS: THE CONFIGURATIONS THAT DEFINE THE CONSTANTS, COUNTED')
s_B, m_B, c_B, sp_B, mp_B = history(T, 2)
gA = gtab[m_A]
gB = gtab[m_B]
del c_B, sp_B, mp_B, s_B

# -------- Coulomb
say('')
say('3.1 Two charges at rest (Coulomb). Two histories; when both are on tensor states each takes its step; counted: how often')
say('    they are then in the same tensor state. With the share of the transitions along h and the return of the own history:')
both = (gA[:-1] == 2) & (gB[:-1] == 2)
hit = both & (m_A[1:] == m_B[1:]) & (gA[1:] == 2)
nmeet = int(both.sum())
f_meas = float(hit.sum() / nmeet)
stay = float(np.mean(gA[1:][gA[:-1] == 2] == 2))
bothstay = both & (gA[1:] == 2) & (gB[1:] == 2)
same_meas = float((hit & bothstay).sum() / bothstay.sum())
BLK = 100_000                                      # standard errors from 400 blocks: the events along one history are correlated
fb_ = [hit[b0:b0 + BLK].sum() / both[b0:b0 + BLK].sum() for b0 in range(0, len(both) - BLK + 1, BLK)]
sb_ = [(hit[b0:b0 + BLK] & bothstay[b0:b0 + BLK]).sum() / bothstay[b0:b0 + BLK].sum() for b0 in range(0, len(both) - BLK + 1, BLK)]
se_f = float(np.std(fb_, ddof=1) / math.sqrt(len(fb_)))
se_same = float(np.std(sb_, ddof=1) / math.sqrt(len(sb_)))
say('    meetings counted %d ; a system on tensor states stays on them with %.6f ; both in the same one with f = %.6f +- %.1e'
    % (nmeet, stay, f_meas, se_f))
say('    given that both stay: the same state %.6f, a different one %.6f' % (same_meas, 1 - same_meas))


def alpha_of(cL, f, M, N, nu, H):
    S = np.array([[1, math.sqrt(nu * H)], [math.sqrt(nu * H), 1 + M + N]])
    c_ = np.linalg.inv(S)[0, 0]
    return cL * f * c_, c_


def alpha_counted(n):
    """Everything counted in the first n steps of the two histories."""
    rec_n = rec_[:n]
    cL = float(np.count_nonzero(rec_n & (nxt[:n] == h_)) / np.count_nonzero(rec_n))
    f_ = float(np.count_nonzero(hit[:n]) / max(np.count_nonzero(both[:n]), 1))
    kq = int(np.searchsorted(ret_t, n)) - 1
    if kq < 5 or f_ <= 0:
        return None
    el, sg = ell[:kq], rs[:kq]
    Fp = float(el.mean())
    nu = f_ / Fp
    H_, _ = H_of(nu, Fp)
    Nn, _ = N_count(H_, el, sg)
    Mn = len(np.unique(code[:min(n, 2_000_000)][rec_[:min(n, 2_000_000)]]))
    a_, _ = alpha_of(cL, f_, Mn, Nn, nu, H_)
    return a_


a_meas = alpha_counted(T - 1)
blk = 1_000_000
ab = []
for b0 in range(0, T - blk, blk):
    rec_b = rec_[b0:b0 + blk]
    cLb = np.count_nonzero(rec_b & (nxt[b0:b0 + blk] == h_)) / np.count_nonzero(rec_b)
    fb = np.count_nonzero(hit[b0:b0 + blk]) / np.count_nonzero(both[b0:b0 + blk])
    ab.append(cLb * fb)
se_blk = float(np.std(ab) / np.mean(ab))                               # relative error of one block of 10^6 steps
se_a = se_blk * math.sqrt(blk / T)
a_ex, c_ex = alpha_of(cL_ex, f_ex_, M_ex, N_ex, nu_ex, H_ex)
say('    counted in the histories: 1/alpha = %.3f +- %.3f' % (1 / a_meas, se_a / a_meas))
say('    from the matrices:        1/alpha = %.10f   (return of the own history: 1 + %.5e)' % (1 / a_ex, c_ex - 1))
rows = []
for n in np.unique(np.round(np.logspace(4, math.log10(T - 1), 28)).astype(int)):
    a_n = alpha_counted(int(n))
    if a_n:
        rows.append([int(n), 1 / a_n, se_blk * math.sqrt(blk / n) / a_n])
table('alpha_run.dat', ['n', 'inv', 'se'], rows)
check('the counted value agrees with that of the matrices within three standard errors', abs(1 / a_meas - 1 / a_ex) < 3 * se_a / a_meas)
del both, hit, bothstay

# -------- colour
say('')
say('3.2 Two static colour sources. Each is returned on the three directions of colour with r_v, on the same one of the')
say('    eight generators; the pairing on an odd set gives the amplitude. The same number, counted: the signed returns.')
as_ex = math.sqrt(rv ** 2 / (3 * 3 - 1))
Phi1_meas = float(rs.mean())
as_cnt = math.sqrt(-Phi1_meas / (4 * (1 + Phi1_meas)))
se_phi = float(rs.std() / math.sqrt(len(rs)))
se_as = 0.5 * as_cnt * se_phi / abs(Phi1_meas) / (1 + Phi1_meas)
say('    from the solved step: alpha_s = (r_v^2/8)^(1/2) = %.10f ; counted from the signed returns: %.5f +- %.5f' % (as_ex, as_cnt, se_as))
check('the two agree within three standard errors, and with the signed returns of the matrix', abs(as_cnt - as_ex) < 3 * se_as
      and abs(math.sqrt(-Phi1 / (4 * (1 + Phi1))) - as_ex) < 1e-9)

# -------- Fermi
say('')
say('3.3 A contact of two currents (Fermi). One transition of each source; different tensor states; the norm of the return')
say('    in which the contact lies.')
WW_meas = float(np.mean(H_ex ** (lc / 2.0)))
gf_meas = (1 - same_meas) * WW_meas / M_count ** 2
gf_ex = (1 - same10) * WW_ex / M_ex ** 2
se_gf = se_same / (1 - same_meas)
GF = 1.1663787e-5
E_meas, E_ex = math.sqrt(gf_meas / GF), math.sqrt(gf_ex / GF)
say('    counted: G_F E^2 = %.6e +- %.1e ; from the matrices: %.10e' % (gf_meas, se_gf * gf_meas, gf_ex))
say('    with G_F = 1.1663787(6)e-5 GeV^-2: E = %.5f +- %.5f GeV counted ; %.9f GeV from the matrices' % (E_meas, 0.5 * se_gf * E_meas, E_ex))
check('the counted value agrees with that of the matrices within three standard errors', abs(gf_meas / gf_ex - 1) < 3 * se_gf)

# -------- Newton
say('')
say('3.4 Two masses at rest (Newton). The frame of each is transmitted through one return; the stiffness of the critical')
say('    zero against a transport that circulates is computed from the matrix of the sixteen states.')
links = sorted({tuple(sorted((ri[m], ri[m ^ gmove[s]]))) for m in rels for s in range(5)})
inc = np.zeros((len(links), 16))
for e_, (a, b) in enumerate(links):
    inc[e_, a] = -1
    inc[e_, b] = 1
cyc = np.linalg.svd(inc.T)[2][np.linalg.matrix_rank(inc.T):]
kap = []
for trial in range(6):
    th = cyc.T @ rng.normal(size=cyc.shape[0])
    th *= 1e-3 / np.linalg.norm(th)
    Ath = np.zeros((16, 16), complex)
    for e_, (a, b) in enumerate(links):
        Ath[b, a] = np.exp(1j * th[e_])
        Ath[a, b] = np.exp(-1j * th[e_])
    lam_ = float(np.max(np.linalg.eigvalsh(Ath)))
    ustar = (lam_ - math.sqrt(lam_ * lam_ - 16)) / 8
    kap.append(math.log(4 * ustar) / float(np.dot(th, th)))
kappa_fd = float(np.mean(kap))
wA, vA = np.linalg.eigh(A16)
v0 = vA[:, -1]
lam2 = []
for row in cyc:                                                          # second order of the largest eigenvalue, per unit |theta|^2
    A1 = np.zeros((16, 16), complex)
    A2 = np.zeros((16, 16), complex)
    for e_, (a, b) in enumerate(links):
        A1[b, a] += 1j * row[e_]
        A1[a, b] -= 1j * row[e_]
        A2[b, a] -= 0.5 * row[e_] ** 2
        A2[a, b] -= 0.5 * row[e_] ** 2
    first = vA[:, :-1].conj().T @ A1 @ v0
    lam2.append(float(np.real(np.vdot(v0, A2 @ v0) + np.sum(np.abs(first) ** 2 / (wA[-1] - wA[:-1])))))
dlogu_dlam = 1 / (8 * 0.25 - wA[-1])                                      # from 1 + 4u^2 - u lambda = 0 at the critical zero
kappa = float(np.mean(lam2)) * dlogu_dlam
say('    %d links, %d circulations; the largest eigenvalue falls by |theta|^2/%.6f, the zero moves by |theta|^2/%.8f (by differences: %.4f)'
    % (len(links), cyc.shape[0], -1 / np.mean(lam2), 1 / kappa, 1 / kappa_fd))
check('the stiffness is 48 = 3 x 16: three continuations that leave the plane, sixteen steps of the mean return',
      abs(1 / kappa - 48) < 1e-9 and abs(1 / kappa_fd - 48) < 0.01 and abs(3 * Fp1 - 48) < 1e-5 and max(lam2) - min(lam2) < 1e-12)
vb = []
for b0 in range(0, T - blk, blk):
    rec_b = rec_[b0:b0 + blk]
    qh_b = np.count_nonzero(rec_b & (nxt[b0:b0 + blk] == h_)) / blk
    cj_b = np.count_nonzero(rec_b & (nxt[b0:b0 + blk] == k_)) / np.count_nonzero(rec_b)
    vb.append(math.log(t0) + qh_b * math.log(5 * cj_b))
vbar_meas = math.log(t0) + qh_meas * math.log(5 * cj_meas)
se_v = float(np.std(vb) / math.sqrt(len(vb)))
vbar_ex = math.log(t0) + (C_h / 320) * math.log(eta_ex)
W_meas, W_ex = math.exp(vbar_meas / kappa), math.exp(vbar_ex / kappa)
se_g = 2 * se_v / kappa
say('    logarithm of the transmission per step and direction along one history: counted %.8f +- %.1e ; from the matrix %.8f' % (vbar_meas, se_v, vbar_ex))
say('    G E^2 = W^2: counted %.4e (relative error %.1f per cent) ; from the matrices %.10e' % (W_meas ** 2, 100 * se_g, W_ex ** 2))
check('the counted value agrees with that of the matrices within three standard errors', abs(W_meas ** 2 / W_ex ** 2 - 1) < 3 * se_g)

# ====================================================================================================================
say('')
say('PART 4. THE FOUR CONSTANTS: COUNTED, COMPUTED FROM THE MATRICES, MEASURED')
mp_GeV = 0.93827208943
sig_E = 0.5 * 0.0000006 / 1.1663787 * mp_GeV
gg_meas, gg_ex = W_meas ** 2 / gf_meas, W_ex ** 2 / gf_ex
se_gg = math.sqrt(se_g ** 2 + se_gf ** 2)
rowsT = [
    ('1/alpha(0)', '%.3f +- %.3f' % (1 / a_meas, se_a / a_meas), '%.10f' % (1 / a_ex), '137.035999177(21)'),
    ('alpha_s', '%.4f +- %.4f' % (as_cnt, se_as), '%.10f' % as_ex, '0.1180(9)'),
    ('E from G_F [GeV]', '%.5f +- %.5f' % (E_meas, 0.5 * se_gf * E_meas), '%.9f' % E_ex, 'm_p c^2 = 0.93827208943(29)'),
    ('G/G_F', '%.4e +- %.1e' % (gg_meas, se_gg * gg_meas), '%.7e' % gg_ex, '5.75185(13)e-34'),
]
say('  %-18s %-26s %-22s %s' % ('', 'counted in the histories', 'from the matrices', 'measured'))
for r_ in rowsT:
    say('  %-18s %-26s %-22s %s' % r_)
table('ladder.dat', ['row', 'computed', 'counted', 'measured'],
      [[1, as_ex, as_cnt, 0.1180], [2, a_ex, a_meas, 1 / 137.035999177], [3, gf_ex, gf_meas, GF * mp_GeV ** 2], [4, W_ex ** 2, W_meas ** 2, 5.90614943e-39]])
table('constants.dat', ['row', 'counted', 'se', 'matrix'],
      [[1, 1 / a_meas, se_a / a_meas, 1 / a_ex], [2, as_cnt, se_as, as_ex], [3, E_meas, 0.5 * se_gf * E_meas, E_ex], [4, gg_meas, se_gg * gg_meas, gg_ex]])
check('from the matrices: 1/alpha = 137.0359991771, alpha_s = 0.1178511302, E = 0.938272138 GeV, G/G_F = 5.7518485e-34',
      abs(1 / a_ex - 137.0359991771) < 2e-10 and abs(as_ex - 0.1178511302) < 1e-10 and abs(E_ex - 0.938272138) < 1e-9 and abs(gg_ex / 5.7518485e-34 - 1) < 1e-7)
check('E from G_F is the rest energy of the proton within %.2f standard uncertainties' % ((E_ex - mp_GeV) / sig_E), abs((E_ex - mp_GeV) / sig_E) < 0.3)
say('')
say('SUMMARY: %d of %d checks pass ; run time %.0f s' % (NCHK[1], NCHK[0], time.time() - T0))
OUT.close()
