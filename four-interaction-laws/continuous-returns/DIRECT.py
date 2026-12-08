# -*- coding: utf-8 -*-
"""DIRECT.py: walks of the one-system solution sampled and counted (Methods, 'Sampling').

The program builds the walk and samples its excursions independently of the numerical constraint solver and the
closed-form return and coupling calculations.

Given.  Equation (1) on C^n.  The requirement that A2 places on the role map Theta v = K conj(v), K unitary:
|<Theta v|v>| has the same value for every unit vector v.  The dimensions n = 2 to 6.  The outcome
P_v = |v><v| + |Theta v><Theta v| that tests for v, the other outcome of that measurement being of the same kind (A2),
I = P_v + P_v'.  For the frame factor q, equal to a off D and to b on D: |a| = |b| = 1, a^2 = 1,
b^2 = -1.  For the scattering matrix: the real form X = p I + q J_m (J_m the all-ones matrix on m edges), which
commutes with the permutations of the edges, with X^T X = I.  The rule of the walk: no step along the edge of
arrival, each of the four other edges with probability 1/4.  The arc (Omega, h) with the preceding edge k that
specifies a system (h, k and C are labels, Table 1).  The expressions of equations (24), (28) and (29) and of Methods
('Two systems') by which the counted fractions and returns compose the couplings.  The seeds 20261112 (PART 1 and
PART 2), 1 and 2 (the two sampled walks) and 7 (uniformly chosen steps of the first walk).

Not given.  No matrix: K, the five observables gamma_s, the pair states, Omega and the 80 x 80 matrix B are computed.
No closed form: the zeros of det(I - uB) (equation (13)), the first-return distributions F and Phi (equation (27)),
and N, M, M_h, M_k, f, H, N-cal, delta and W are computed from B or counted in the sampled walks.  No measured value
is used before PART 4.

Entered by hand: the pair (n', n) = (3, 8) at d = 3, which the article selects by statement
(iii) among 25 pairs (at d = 2 the program checks f = (3/5)^2/10 for the pair (5, 10) without that selection); n = 10
at d = 1, as the article states it; the position x = 3 + N, which the article fixes by the condition that the ten
separations have the mean N/2 (the program checks that condition afterwards).  At d = 3 the expression
-Phi(z)/[(5 - z^2)(1 + Phi(z))] has the value (1/3)^2/8 at each z = 4 u_d; the article writes it at z = i, and the
program counts it at z = 1, the sampled walk, through Phi(1), the mean sign of the first returns.  At d = 0 the
exponent is ell = 3N times the mean logarithm per step, with N = 1/sum_t psi(Omega, t) and psi the eigenvector of B/4
with eigenvalue one (Methods, 'Two systems'); the 400-term series F'(1) does not enter it.

Returned.  PART 1: the role map, the outcomes, the observables, the invariant operators of the pair, the frame factor
and the algebras that preserve a frame, solved by this program's own methods.  PART 2: the walk built from them; the
zeros of det(I - uB) and of the four sectors; the scattering matrix; one sampled walk of 4 x 10^7 steps with its first
returns to Omega and its transitions; the long-wavelength limit; the quantities s_d, f, H, N-cal and W of equations
(28) and (29), counted and computed from B.  PART 3: the couplings g_2, g_3, g_1 and g_0 composed from quantities
counted in two sampled walks, beside the values computed from B.  PART 4: counted, computed and measured values side
by side (Table 2); measured values enter only there.

Run:  python -I -B DIRECT.py      (numpy, scipy; about 90 s; writes DIRECT.out beside itself and no other file)
"""
import os, sys, time, math, itertools as it
import numpy as np
import scipy.linalg as sla
import scipy.optimize as sopt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, 'DIRECT.out'), 'w', encoding='utf-8', newline='\n')
T0 = time.time()
NCHK = [0, 0]


def say(s=''):
    print(s, flush=True)
    OUT.write(s + '\n')
    OUT.flush()


def check(ok, text):
    NCHK[0] += 1
    NCHK[1] += bool(ok)
    say('[%s] %s' % ('ok' if ok else 'FAIL', text))
    return ok


rng = np.random.default_rng(20261112)            # the generator of PART 1 and PART 2; its draws are made in this order
I4 = np.eye(4)

say('DIRECT.py: walks of the one-system solution sampled and counted (Methods, "Sampling")')
say('Receives: equation (1) on C^n; the requirement of A2 on the role map Theta v = K conj(v), |<Theta v|v>| the same for')
say('  every unit vector v; the dimensions 2 to 6; the outcome P_v that tests for v, with the other outcome of the same')
say('  kind (A2); the requirements on the frame factor and on a scattering matrix that commutes with the permutations of')
say('  the edges; the rule of the walk; the arc (Omega, h) with the preceding edge k that specifies a system; the')
say('  expressions of equations (24), (28), (29) for the couplings, with (n\', n) = (3, 8) at d = 3, n = 10 at d = 1 and')
say('  the position x = 3 + N entered; the seeds 20261112, 1, 2, 7.')
say('Does not receive: K, the five gamma_s, Omega, the pair states or B (all computed); the zeros of equation (13), F and Phi')
say('  of equation (27), N, M, M_h, M_k, f, H, N-cal, delta or W (computed from B or counted); any measured value (PART 4).')

# ==================================================================================================================
say('')
say('PART 1: ONE SYSTEM, SOLVED BY THIS PROGRAM\'S OWN METHODS')

# ------------------------------------------------------------------ the role map
say('')
say('Role map (equation (5); Table 1, row "Antiunitary")')
say('     Theta v = K conj(v) with K unitary.  A2 requires |<Theta v|v>|^2 to be the same for every unit vector v.  Solved by')
say('     minimizing its spread (the variance over 400 random unit vectors) with respect to K, by BFGS from four random')
say('     starts, in each dimension n = 2 to 6.')


def unit_vectors(n, m):
    V = rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n))
    return V / np.linalg.norm(V, axis=1)[:, None]


def unitary_from(x, n):
    """Polar factor U Vh (unitary) of the complex n x n matrix whose real and imaginary parts are listed in x."""
    Z = (x[:n * n] + 1j * x[n * n:]).reshape(n, n)
    U, s_, Vh = np.linalg.svd(Z)
    return U @ Vh


def p_self(K, V):
    """|<Theta v|v>|^2 = |v^T K^dagger v|^2 for every row v of V."""
    return np.abs(np.einsum('mi,ij,mj->m', V, K.conj().T, V)) ** 2


best = {}
for n in range(2, 7):
    V = unit_vectors(n, 400)
    spread = lambda x: float(np.var(p_self(unitary_from(x, n), V)))
    res_best = None
    for start in range(4):
        x0 = rng.normal(size=2 * n * n)
        r_ = sopt.minimize(spread, x0, method='BFGS', options={'gtol': 1e-14, 'maxiter': 600})
        if res_best is None or r_.fun < res_best[0]:
            res_best = (r_.fun, unitary_from(r_.x, n))
    best[n] = res_best
    Kn = res_best[1]
    say('     n = %d: least spread %.2e; mean of |<Theta v|v>|^2 %.2e; |K + K^T| = %.1e; |K conj(K) + I| = %.1e'
        % (n, res_best[0], float(np.mean(p_self(Kn, V))), np.linalg.norm(Kn + Kn.T), np.linalg.norm(Kn @ Kn.conj() + np.eye(n))))
check(all(best[n][0] < 1e-12 for n in (2, 4, 6)) and all(best[n][0] > 1e-4 for n in (3, 5)),
      'the spread vanishes in the even dimensions 2, 4, 6 and in neither odd dimension 3, 5 (Table 1, row "Antiunitary")')
check(all(np.linalg.norm(best[n][1] + best[n][1].T) < 1e-2 for n in (2, 4, 6)),
      'at each solution K is antisymmetric: Theta^2 = K conj(K) = -I and <Theta v|v> = 0 for every v (equation (5))')


def antisymmetric_polar(Kn):
    """Polar factor U Vh (unitary) of the antisymmetric part (K - K^T)/2."""
    A_ = (Kn - Kn.T) / 2
    U, s_, Vh = np.linalg.svd(A_)
    return U @ Vh


K_sol = {n: antisymmetric_polar(best[n][1]) for n in (2, 4, 6)}
check(all(np.linalg.norm(K_sol[n] @ K_sol[n].conj() + np.eye(n)) < 1e-12 for n in (2, 4, 6)),
      'with K replaced by the polar factor (unitary) of (K - K^T)/2, Theta^2 = -I to machine precision in dimensions 2, 4, 6')

# ------------------------------------------------------------------ the outcomes
say('')
say('Outcomes (equation (7); Table 1, row "Outcomes; dimension")')
say('     P_v = |v><v| + |Theta v><Theta v| is the smallest projector that contains v and commutes with Theta (v a random')
say('     unit vector); the other outcome of the measurement that tests for v is of the same kind (A2), I = P_v + P_v\', so')
say('     that I - P_v has the same rank.')
ranks = {}
for n in (2, 4, 6):
    Kn = K_sol[n]
    v = unit_vectors(n, 1)[0]
    w = Kn @ v.conj()
    Pv = np.outer(v, v.conj()) + np.outer(w, w.conj())
    ranks[n] = (np.linalg.matrix_rank(Pv, 1e-9), np.linalg.matrix_rank(np.eye(n) - Pv, 1e-9),
                np.linalg.norm(Pv @ Kn - Kn @ Pv.conj()))
    say('     n = %d: rank of P_v %d, rank of I - P_v %d' % (n, ranks[n][0], ranks[n][1]))
check(all(ranks[n][0] == 2 and ranks[n][2] < 1e-12 for n in ranks) and [n for n in ranks if ranks[n][1] == 2] == [4],
      'P_v has rank two and commutes with Theta; I - P_v has rank two in dimension four only: n = 4 (equation (7))')
K = K_sol[4]
Theta = lambda v: K @ v.conj()

# ------------------------------------------------------------------ the observables
say('')
say('Observables (equation (8))')
say('     The operators 2 P_v - I of 300 random unit vectors v span a real space; its dimension and an orthonormal basis')
say('     (Gram-Schmidt in the order of the vectors, inner product Tr(XY)/4) are computed.')
V300 = unit_vectors(4, 300)
obs = []
for v in V300:
    w = Theta(v)
    obs.append(2 * (np.outer(v, v.conj()) + np.outer(w, w.conj())) - I4)
stack = np.array([np.concatenate([q.real.ravel(), q.imag.ravel()]) for q in obs])
sv = np.linalg.svd(stack, compute_uv=False)
dim_obs = int(np.sum(sv > 1e-9 * sv[0]))
gam = []
for q in obs:
    x = q.copy()
    for g_ in gam:
        x = x - (np.trace(g_ @ x).real / 4) * g_
    nrm = math.sqrt(max(np.trace(x @ x).real / 4, 0))
    if nrm > 1e-6:
        gam.append(x / nrm)
    if len(gam) == dim_obs:
        break
check(dim_obs == 5 and len(gam) == 5, 'they span five real dimensions')
anti = max(np.linalg.norm(gam[a] @ gam[b] + gam[b] @ gam[a] - 2 * (a == b) * I4) for a in range(5) for b in range(5))
check(anti < 1e-10, 'the orthonormal basis is five anticommuting Hermitian matrices, gamma_s gamma_t + gamma_t gamma_s = '
      '2 delta_st I, equation (8) (largest residual %.1e)' % anti)
check(all(np.linalg.norm(g_ @ K - K @ g_.conj()) < 1e-10 for g_ in gam), 'each of the five commutes with Theta')
prod5 = gam[0] @ gam[1] @ gam[2] @ gam[3] @ gam[4]
if np.allclose(prod5, -I4):
    gam[4] = -gam[4]
check(np.allclose(gam[0] @ gam[1] @ gam[2] @ gam[3] @ gam[4], I4),
      'gamma_1 gamma_2 gamma_3 gamma_4 gamma_5 = I once the sign of gamma_5 is chosen')

# ------------------------------------------------------------------ the pair
say('')
say('The pair (pair states; Fig. 1a)')
say('     The operators on the pair that are invariant under g x g for every unitary g commuting with Theta, and under')
say('     Theta applied to one party, are computed as null spaces.')
antiherm = []
for a in range(4):
    for b in range(4):
        X_ = np.zeros((4, 4), complex)
        if a == b:
            X_[a, a] = 1j
        elif a < b:
            X_[a, b] = 1
            X_[b, a] = -1
        else:
            X_[a, b] = 1j
            X_[b, a] = 1j
        antiherm.append(X_)                                              # a real basis of the anti-Hermitian 4 x 4 matrices
commute_eqs = np.array([np.concatenate([(X_ @ K - K @ X_.conj()).real.ravel(), (X_ @ K - K @ X_.conj()).imag.ravel()])
                        for X_ in antiherm]).T
u_, s_, vt_ = np.linalg.svd(commute_eqs)
gens = [sum(c * X_ for c, X_ in zip(row, antiherm)) for row in vt_[np.sum(s_ > 1e-9):]]
check(len(gens) == 10, 'unitaries g that commute with Theta have ten generators')
g_samples = [sla.expm(sum(c * X_ for c, X_ in zip(rng.normal(size=10), gens))) for _ in range(5)]
big = []
for g_ in g_samples:
    G2 = np.kron(g_, g_)
    big.append(np.kron(G2, np.eye(16)) - np.kron(np.eye(16), G2.T))      # G Y - Y G on the row-major vector of Y
u_, s_, vt_ = np.linalg.svd(np.vstack(big))
inv_ops = [row.conj().reshape(16, 16) for row in vt_[np.sum(s_ > 1e-9):]]
inv_ops = [Y for Y in inv_ops if max(np.linalg.norm(np.kron(g_, g_) @ Y - Y @ np.kron(g_, g_)) for g_ in g_samples) < 1e-8]
check(len(inv_ops) == 3, 'the operators invariant under g x g form a space of dimension three')


def theta_on_second(Y):
    """Theta applied to the second party: partial transpose on that factor, conjugated by I x K."""
    T4 = Y.reshape(4, 4, 4, 4).transpose(0, 3, 2, 1).reshape(16, 16)
    IK = np.kron(I4, K)
    return IK @ T4 @ IK.conj().T


Cm = np.array([Y.ravel() for Y in inv_ops]).T
Tm = np.linalg.lstsq(Cm, np.array([theta_on_second(Y).ravel() for Y in inv_ops]).T, rcond=None)[0]
ev_T, vec_T = np.linalg.eig(Tm)
inv_two = [sum(vec_T[i_, j] * inv_ops[i_] for i_ in range(3)) for j in range(3) if abs(ev_T[j] - 1) < 1e-8]
check(sorted(np.round(ev_T.real, 8).tolist()) == [-1.0, 1.0, 1.0] and len(inv_two) == 2,
      'Theta applied to one party maps this space to itself with eigenvalues +1, +1, -1: two invariant operators')
L = np.kron(I4, I4) + sum(np.kron(g_, g_) for g_ in gam)
Sm = np.array([Y.ravel() for Y in inv_two]).T
resid = np.linalg.norm(Sm @ np.linalg.lstsq(Sm, L.ravel(), rcond=None)[0] - L.ravel()) / np.linalg.norm(L)
resid1 = np.linalg.norm(Sm @ np.linalg.lstsq(Sm, np.eye(16).ravel(), rcond=None)[0] - np.eye(16).ravel()) / 4
check(resid < 1e-8 and resid1 < 1e-8,
      'they span I and L = I x I + sum_s gamma_s x gamma_s (residuals %.1e, %.1e)' % (resid1, resid))
wL, vL = np.linalg.eigh(L)
levels = sorted({int(round(x)) for x in wL}, reverse=True)
mult = [int(np.sum(np.abs(wL - lv) < 1e-8)) for lv in levels]
say('     eigenvalues of L: %s with multiplicities %s' % (levels, mult))
check(levels == [6, 2, -2] and mult == [1, 10, 5], 'L has the eigenvalues 6, 2, -2 with multiplicities 1, 10, 5')
Omega = vL[:, np.argmax(wL)]
rho_one = Omega.reshape(4, 4) @ Omega.reshape(4, 4).conj().T
check(np.allclose(rho_one, I4 / 4),
      'the eigenvalue 6 belongs to one pair state Omega, maximally entangled: the reduced state of each party is I/4')
least_prod = min(float(np.real(np.vdot(np.kron(a_, b_), (6 * np.eye(16) - L) @ np.kron(a_, b_))))
                 for a_, b_ in zip(unit_vectors(4, 300), unit_vectors(4, 300)))
check(least_prod > 4 - 1e-9,
      'Omega is not a product state: on 300 random product states v x w, 6 - <L> is at least 4 (least value %.3f)' % least_prod)

pair_sets = [S for S in range(32) if bin(S).count('1') % 2 == 0]        # the even subsets S of the five edges, as bit masks
set_index = {S: i for i, S in enumerate(pair_sets)}
size = {S: bin(S).count('1') for S in pair_sets}


def gamma_word(S):
    """The ordered product gamma_S of the gamma_s with s in S, times i where it is not Hermitian."""
    w = I4.astype(complex)
    for a in range(5):
        if S >> a & 1:
            w = w @ gam[a]
    return w if np.allclose(w.conj().T, w) else 1j * w


pair_basis = np.array([np.kron(gamma_word(S), I4) @ Omega for S in pair_sets]).T
check(np.allclose(pair_basis.conj().T @ pair_basis, np.eye(16))
      and np.allclose(pair_basis.conj().T @ L @ pair_basis, np.diag([6 - 2 * size[S] for S in pair_sets])),
      'the sixteen pair states |S> = (gamma_S x I) Omega (times i where gamma_S is not Hermitian), S an even subset of the '
      'five edges, are orthonormal, with L = 6 - 2|S| on |S>')

# ------------------------------------------------------------------ the frame factor
say('')
say('Frames (equation (19))')
say('     The quadratic form Q on the six antisymmetric pair states is the polarized Pfaffian of a pair state written as an')
say('     antisymmetric 4 x 4 matrix, normalized to Q(Omega) = 1.  The frame factor is solved by least squares from 60')
say('     random starts.')


def pfaffian4(A_):
    return A_[0, 1] * A_[2, 3] - A_[0, 2] * A_[1, 3] + A_[0, 3] * A_[1, 2]


six = [Omega] + [np.kron(g_, I4) @ Omega for g_ in gam]
check(all(np.allclose(s6.reshape(4, 4), -s6.reshape(4, 4).T) for s6 in six),
      'the six pair states Omega and (gamma_t x I) Omega are antisymmetric under the exchange of the two parties')
pf_Omega = pfaffian4(Omega.reshape(4, 4))
form = np.array([[(pfaffian4((six[a] + six[b]).reshape(4, 4)) - pfaffian4(six[a].reshape(4, 4)) - pfaffian4(six[b].reshape(4, 4)))
                  / (2 * pf_Omega) for b in range(6)] for a in range(6)])
check(np.allclose(form, np.diag([1, -1, -1, -1, -1, -1])),
      'the form is diag(1, -1, -1, -1, -1, -1) on Omega, (gamma_t x I) Omega, that is Q(xi) = sum_a xi_a^2 on the basis '
      'e_0 = Omega, e_t = i (gamma_t x I) Omega')


def frame_equations(x):
    al, be = x[0] + 1j * x[1], x[2] + 1j * x[3]
    e1, e2 = al + be, al - be                                          # the values a of q off D and b of q on D
    return [abs(e1) ** 2 - 1, abs(e2) ** 2 - 1, (e1 * e1 - 1).real, (e1 * e1 - 1).imag, (e2 * e2 + 1).real, (e2 * e2 + 1).imag]


frame_sols = set()
for trial in range(60):
    r_ = sopt.least_squares(frame_equations, rng.normal(size=4), xtol=1e-15, ftol=1e-15, gtol=1e-15)
    if r_.cost < 1e-24:
        al, be = r_.x[0] + 1j * r_.x[1], r_.x[2] + 1j * r_.x[3]
        frame_sols.add((complex(np.round(al + be, 8)), complex(np.round(al - be, 8))))
say('     q equal to a off D and to b on D; |a| = |b| = 1 (q unitary), a^2 = 1 and b^2 = -1 (Q o q keeps Q off D and')
say('     reverses it on D: a real form different from Q).  Solutions (a, b): %s'
    % sorted(frame_sols, key=lambda z: (z[0].real, z[1].imag)))
check(frame_sols == {(1 + 0j, 1j), (1 + 0j, -1j), (-1 + 0j, 1j), (-1 + 0j, -1j)},
      'up to a common sign q_D = I - P_D + c P_D with c = +-i, and det q_D = i^d for c = i (equation (19); Table 1, row '
      '"Frame factor")')
division = []
for d in range(4):
    Dset = list(range(d))
    gens6 = [(a, b) for a in range(6) for b in range(a + 1, 6)]
    kept = [(a, b) for (a, b) in gens6 if (a in Dset) == (b in Dset)]
    centre = 0
    for (a, b) in kept:                                                # a generator that commutes with every preserving one
        Rab = np.zeros((6, 6))
        Rab[a, b], Rab[b, a] = 1, -1
        ok = True
        for (c, e) in kept:
            Rce = np.zeros((6, 6))
            Rce[c, e], Rce[e, c] = 1, -1
            ok &= np.allclose(Rab @ Rce, Rce @ Rab)
        centre += ok
    division.append((len(kept), 15 - len(kept), centre))
say('     divisions of the six basis vectors into d and 6 - d, d = 0..3: generators of so(6) that preserve the division,')
say('     that do not, and that commute with every preserving one: %s' % division)
check(division == [(15, 0, 0), (10, 5, 0), (7, 8, 1), (6, 9, 0)],
      'the algebras so(6-d) + so(d) that preserve the division have dimensions 15, 10, 7, 6; only for d = 2 is there a centre')

# ===== PART 2 ======================================================================================================
say('')
say('PART 2: THE WALK')

# ------------------------------------------------------------------ the step, B and det(I - uB)
say('')
say('The step (equations (11) to (13))')
G_pair = [pair_basis.conj().T @ np.kron(gam[s], I4) @ pair_basis for s in range(5)]
FULL = 31
comp = [FULL ^ (1 << s) for s in range(5)]                             # the complement s-bar of {s}, as a bit mask
check(all([pair_sets[i] for i in range(16) if abs(G_pair[s][i, set_index[S]]) > 1e-9] == [S ^ comp[s]]
          for s in range(5) for S in pair_sets),
      '(gamma_s x I) takes each pair state |S> to the single pair state of the symmetric difference of S and s-bar (s-bar '
      'the complement of {s}), with a factor')
factor = np.zeros((5, 32), complex)
for s in range(5):
    for S in pair_sets:
        factor[s, S] = G_pair[s][set_index[S ^ comp[s]], set_index[S]]
factor_pow = np.zeros((5, 32), np.int8)
for s in range(5):
    for S in pair_sets:
        factor_pow[s, S] = int(round(np.angle(factor[s, S]) / (np.pi / 2))) % 4
check(np.allclose(1j ** factor_pow[:, pair_sets].astype(float), factor[:, pair_sets]) and all(np.allclose(g_ @ g_, I4) for g_ in gam),
      'the factors are powers of i in this basis; gamma_s^2 = I, so a step back along the edge of arrival restores the pair '
      'state')
arcs = [(S, t) for S in pair_sets for t in range(5)]                   # an arc: a vertex S with the edge of arrival t
arc_index = {r: i for i, r in enumerate(arcs)}
B = np.zeros((80, 80))
B_signed = np.zeros((80, 80), complex)
for (S, t) in arcs:
    for s in range(5):
        if s != t:
            B[arc_index[(S ^ comp[s], s)], arc_index[(S, t)]] = 1
            B_signed[arc_index[(S ^ comp[s], s)], arc_index[(S, t)]] = factor[s, S]
evB = np.linalg.eigvals(B)
zeros = 1 / evB
crit = zeros[np.argmin(np.abs(zeros))]
say('     zeros of det(I - uB): the least in modulus is u = %.12f %+.1ei; the next have modulus %.6f'
    % (crit.real, crit.imag, np.sort(np.abs(zeros))[1]))
check(abs(crit - 0.25) < 1e-10 and np.sort(np.abs(zeros))[1] > 0.5 - 1e-6 and np.allclose(B.sum(axis=0), 4),
      'u = 1/4 is the zero of least modulus and the only one with |u| < 1/2; each column of B sums to four (equations (12), (13))')
u_test = 0.137
check(abs(np.linalg.slogdet(np.eye(80) - u_test * B)[1]
          - (24 * math.log(1 - u_test * u_test) + 16 * math.log(u_test)
             + np.linalg.slogdet(6 * np.eye(16) - np.diag([6 - 2 * size[S] for S in pair_sets])
                                 + ((1 - u_test) * (1 - 4 * u_test) / u_test) * np.eye(16))[1])) < 1e-9,
      'det(I - uB) = (1-u^2)^24 u^16 det[6 I - L + chi(u) I], chi(u) = (1-u)(1-4u)/u, L = 6 - 2|S|: the factorization of '
      'equation (13) (Ihara and Bass), at u = 0.137')

# ------------------------------------------------------------------ frames and sectors
say('')
say('Frames and sectors (equation (20); Table 1, row "Frame factor")')
h, k = 0, 1                                                            # the last edge h and the preceding edge k
say('     h = edge 1, k = edge 2, C = edges 3, 4, 5 (labels, Table 1)')
gh_gk = gam[h] @ gam[k]
check(np.allclose(gh_gk @ gh_gk, -I4) and np.allclose(gam[h] @ gam[k] @ gam[h] @ gam[k], -I4),
      'gamma_h gamma_k gamma_h gamma_k = -I: the signs multiply to -1 around every cycle of length four along h and k')


def leading_eigenvalue(Bm):
    w_ = np.linalg.eigvals(Bm)
    return w_[np.argmax(abs(w_))]


all_steps_ok, alongD_ok = True, True
for d, D in ((0, set()), (1, {0}), (2, {0, 1}), (3, {2, 3, 4})):
    B_D = np.zeros((80, 80), complex)
    for (S, t) in arcs:
        for s in range(5):
            if s != t:
                B_D[arc_index[(S ^ comp[s], s)], arc_index[(S, t)]] = 1j if s in D else 1
    lam_D, lam_all = leading_eigenvalue(B_D), leading_eigenvalue((1j ** d) * B)
    u_all = 1 / lam_all
    all_steps_ok &= abs(abs(u_all) - 0.25) < 1e-10
    alongD_ok &= (d == 0) or abs(lam_D) < 4 - 1e-3
    say('     d = %d: every step weighted by i^d: least zero u = %+.4f %+.4fi (modulus %.4f); factor i on the steps along D'
        ' only: spectral radius %.4f' % (d, u_all.real, u_all.imag, abs(u_all), abs(lam_D)))
check(all_steps_ok, 'with every step weighted by det q_D = i^d the least zero has modulus 1/4 for d = 0, 1, 2, 3, at the values '
      'printed, u_d = i^-d/4 (equation (20))')
check(alongD_ok, 'with the factor i on the steps along D only the spectral radius is below 4 for d = 1, 2, 3: psi = B_D psi/4 has '
      'no solution (Table 1, row "Frame factor")')

# ------------------------------------------------------------------ the scattering matrix
say('')
say('The scattering matrix (equation (11); Table 1, row "Step")')
say('     X = p I + q J_m on m edges (J_m the all-ones matrix, so that X commutes with the permutations of the edges), p, q')
say('     real, with X^T X = I (for a real symmetric X: unitary with X^2 = I); solved by least squares from 40 random starts.')
scattering = {}
for m in (5, 3):
    sols_pq = set()
    for trial in range(40):
        r_ = sopt.least_squares(lambda x: [x[0] ** 2 - 1, 2 * x[0] * x[1] + m * x[1] ** 2], rng.normal(size=2),
                                xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if r_.cost < 1e-24:
            sols_pq.add((round(float(r_.x[0]), 9), round(float(r_.x[1]), 9)))
    nonzero_q = sorted(s_ for s_ in sols_pq if abs(s_[1]) > 1e-6)
    p_, q_ = nonzero_q[0]
    for it_ in range(4):                                                # the same two equations, iterated to machine precision
        Fv = np.array([p_ * p_ - 1, 2 * p_ * q_ + m * q_ * q_])
        Jv = np.array([[2 * p_, 0], [2 * q_, 2 * p_ + 2 * m * q_]])
        p_, q_ = np.array([p_, q_]) - np.linalg.solve(Jv, Fv)
    scattering[m] = (abs(q_), abs(p_ + q_))
    say('     m = %d: solutions (p, q) = %s; the two with q != 0: transmitted amplitude |q| = %.6f, kept amplitude |p + q| = %.6f'
        % (m, sorted(sols_pq), abs(q_), abs(p_ + q_)))
trans5, kept5 = scattering[5]
trans3, kept3 = scattering[3]
check(abs(trans5 - 0.4) < 1e-9 and abs(kept5 - 0.6) < 1e-9 and abs(trans3 - 2 / 3) < 1e-9 and abs(kept3 - 1 / 3) < 1e-9,
      'the solutions with q != 0 are X = +-Xi_m, Xi_m = (2/m) J_m - I: transmitted amplitude 2/m and kept amplitude 1 - 2/m, '
      '(%.4f, %.4f) for m = 5 and (%.4f, %.4f) for m = 3' % (trans5, kept5, trans3, kept3))
R_back = np.zeros((80, 80))
for (S, t) in arcs:
    R_back[arc_index[(S ^ comp[t], t)], arc_index[(S, t)]] = 1
U = trans5 * B - kept5 * R_back
check(np.allclose(U.T @ U, np.eye(80)),
      'Xi_5 at every vertex, written on the 80 arcs as U = (2/5) B - (3/5) R (R takes each arc back along its edge of '
      'arrival), is unitary')

# ------------------------------------------------------------------ the sampled walk
say('')
say('The sampled walk (equations (12) and (27))')
arcs_into_Omega = [arc_index[(0, t)] for t in range(5)]


def sample_walk(T, seed):
    """A walk of T steps from a random arc.  Each step leaves along one of the four edges other than the edge of arrival,
    drawn with probability 1/4.  Returns, step by step: the edge of arrival, the vertex (bit mask S), the summed power
    of i of the factors, and the edge and the vertex one step earlier."""
    g = np.random.default_rng(seed)
    s0 = int(g.integers(5))
    S0 = int(pair_sets[g.integers(16)])
    jumps = (1 + g.integers(0, 4, size=T)).astype(np.int8)
    e = ((s0 + np.cumsum(jumps, dtype=np.int64)) % 5).astype(np.int8)
    del jumps
    gm = np.array(comp, np.int8)[e]
    vtx = np.bitwise_xor.accumulate(gm)
    vtx ^= np.int8(S0)
    del gm
    vprev = np.empty_like(vtx)
    vprev[0] = S0
    vprev[1:] = vtx[:-1]
    c = (np.cumsum(factor_pow[e, vprev], dtype=np.int64) % 4).astype(np.int8)
    eprev = np.empty_like(e)
    eprev[0] = s0
    eprev[1:] = e[:-1]
    return e, vtx, c, eprev, vprev


T = 40_000_000
edge_A, vert_A, phase_A, edge_prev_A, vert_prev_A = sample_walk(T, 1)
say('     one walk of %d steps from a random arc (seed 1; %.0f s)' % (T, time.time() - T0))
check(np.all(edge_A != edge_prev_A) and abs(np.mean(edge_A == (edge_prev_A + 1) % 5) - 0.25) < 1e-3,
      'no step repeats the edge of arrival; the four other edges are drawn with equal probability (the next edge in cyclic '
      'order has the frequency 1/4 within 1e-3)')
set_size = np.array([bin(x).count('1') for x in range(32)], np.int8)
t_ret = np.flatnonzero(vert_A == 0)
ret_len = np.diff(t_ret)
first_line = edge_A[t_ret[:-1] + 1]
last_line = edge_A[t_ret[1:]]
can_repeat = first_line != last_line
ret_pow = (phase_A[t_ret[1:]].astype(np.int64) - phase_A[t_ret[:-1]]) % 4
check(np.all(ret_pow % 2 == 0), 'the product of the factors along every first return to Omega is +1 or -1')
ret_sign = (1j ** ret_pow.astype(float)).real
Lmax = 400
fn_counted = np.bincount(ret_len, minlength=Lmax)[:Lmax] / len(ret_len)
arcs_other = [i for i in range(80) if i not in arcs_into_Omega]
P_step = B / 4
P_signed = B_signed / 4
P_tr = P_step[np.ix_(arcs_other, arcs_other)]
P_tr_signed = P_signed[np.ix_(arcs_other, arcs_other)]
# Average over the incoming arc. Each column now carries one first departure line.
departures = np.array([arcs[j][1] for j in arcs_other])[:, None] == np.arange(5)
start = P_step[np.ix_(arcs_other, arcs_into_Omega)].mean(axis=1)[:, None] * departures
start_signed = P_signed[np.ix_(arcs_other, arcs_into_Omega)].mean(axis=1)[:, None] * departures
exit_ = P_step[np.ix_(arcs_into_Omega, arcs_other)]
exit_signed = P_signed[np.ix_(arcs_into_Omega, arcs_other)]
different_lines = ~np.eye(5, dtype=bool)                               # last line indexes the rows
fn_B = np.zeros(Lmax)                                                  # f_n: first return to Omega after n steps, from B
phin_B = np.zeros(Lmax, complex)                                       # the same with the product of the signs
fn_join_B = np.zeros(Lmax)
phin_join_B = np.zeros(Lmax, complex)
vu, vs = start.copy(), start_signed.copy()
for Lq in range(2, Lmax):
    unsigned, signed = exit_ @ vu, exit_signed @ vs
    fn_B[Lq], phin_B[Lq] = unsigned.sum(), signed.sum()
    fn_join_B[Lq], phin_join_B[Lq] = unsigned[different_lines].sum(), signed[different_lines].sum()
    vu = P_tr @ vu
    vs = P_tr_signed @ vs
phin_B = phin_B.real
F_B = lambda z: sum(fn_B[Lq] * z ** Lq for Lq in range(Lmax))
dF_B = lambda z: sum(Lq * fn_B[Lq] * z ** (Lq - 1) for Lq in range(1, Lmax))
Phi_B = lambda z: sum(phin_B[Lq] * z ** Lq for Lq in range(Lmax))
F_join_B = lambda z: np.polynomial.polynomial.polyval(z, fn_join_B)
Phi_join_B = lambda z: np.polynomial.polynomial.polyval(z, phin_join_B.real)
N_B = float(dF_B(1.0))
say('     first returns to Omega counted: %d; mean length %.4f, from B %.6f; mean sign counted %.6f, from B Phi(1) = %.6f'
    % (len(ret_len), ret_len.mean(), N_B, ret_sign.mean(), Phi_B(1.0)))
check(abs(F_B(1.0) - 1) < 1e-9 and abs(N_B - 16) < 1e-6 and abs(ret_len.mean() - 16) < 0.016,
      'from B every walk returns (F(1) = %.9f) with the mean length N = F\'(1) = 16; the counted mean length is within 0.1 '
      'per cent of N (equation (27))' % F_B(1.0))
check(np.max(np.abs(fn_counted[:60] - fn_B[:60])) < 5e-4,
      'the counted distribution of the lengths of first returns follows f_n computed from B (largest difference %.1e for '
      'n < 60; equation (27))' % np.max(np.abs(fn_counted[:60] - fn_B[:60])))

# ------------------------------------------------------------------ own arcs and the transitions that do not start from them
say('')
say('The own arcs of a system and the M transitions that do not start from them (two systems; equation (28))')
say('     A system is the arc (Omega, h) with the preceding edge k; its own arcs are the five arcs into Omega and the arc at')
say('     the other end of h.  The transitions that do not start from an own arc are counted in the sampled walk.')
on_own = (vert_A[:-1] == 0) | ((vert_A[:-1] == comp[h]) & (edge_A[:-1] == h))
off_own = ~on_own
edge_next = edge_A[1:]
transition_code = (vert_A[:-1].astype(np.int64) * 5 + edge_A[:-1]) * 5 + edge_next
codes, counts = np.unique(transition_code[off_own], return_counts=True)
M_counted = len(codes)
frac_h_counted = float(np.mean(edge_next[off_own] == h))
frac_k_counted = float(np.mean(edge_next[off_own] == k))
q_h_counted = float(np.mean(off_own & (edge_next == h)))
weights = counts / counts.sum() * M_counted
own_arcs = set([(0, t) for t in range(5)] + [(comp[h], h)])
other_arcs = [r for r in arcs if r not in own_arcs]
other_index = {r: i for i, r in enumerate(other_arcs)}
transitions = [(a, s) for a in other_arcs for s in range(5) if s != a[1]]
transition_index = {tr: i for i, tr in enumerate(transitions)}


def arrivals(arc):
    """The arcs that are not own arcs at which a walk that enters `arc` next arrives, with their probabilities."""
    if arc in other_index:
        return {arc: 1.0}
    out = {}
    S, t = arc
    for s in range(5):
        if s != t:
            for c_, p_ in arrivals((S ^ comp[s], s)).items():
                out[c_] = out.get(c_, 0.0) + p_ / 4
    return out


M_B = len(transitions)
arr_of = [arrivals((a[0] ^ comp[s], s)) for (a, s) in transitions]


def reduced_walk(factors=None):
    """The walk reduced to the 74 arcs that are not own arcs (the passages through own arcs summed), with an optional
    factor on each of the M transitions."""
    Wm = np.zeros((len(other_arcs), len(other_arcs)))
    for i, (a, s) in enumerate(transitions):
        w_ = 0.25 * (1.0 if factors is None else factors[i])
        for c_, p_ in arr_of[i].items():
            Wm[other_index[c_], other_index[a]] += w_ * p_
    return Wm


W_red = reduced_walk()
M_h_B = sum(1 for (a, s) in transitions if s == h)
M_k_B = sum(1 for (a, s) in transitions if s == k)
s2_B, eta_B = M_h_B / M_B, 5 * M_k_B / M_B
say('     counted: %d distinct transitions; fraction along h %.6f, along k %.6f; weights between %.4f/M and %.4f/M'
    % (M_counted, frac_h_counted, frac_k_counted, weights.min(), weights.max()))
say('     from B: %d arcs that are not own arcs, M = %d transitions, M_h = %d along h, M_k = %d along k'
    % (len(other_arcs), M_B, M_h_B, M_k_B))
check((len(other_arcs), M_B, M_h_B, M_k_B) == (74, 296, 60, 59) and np.allclose(W_red.sum(axis=0), 1)
      and np.allclose(W_red.sum(axis=1), 1),
      'the walk reduced to the 74 arcs is doubly stochastic: each of the M = 296 transitions has the weight 1/M')
check(M_counted == 296 and abs(weights - 1).max() < 0.02 and abs(frac_h_counted - s2_B) < 4e-4,
      'counted in the walk: 296 transitions of equal weight within 2 per cent, the fraction along h within 4e-4 of '
      'M_h/M = 60/296')

# ------------------------------------------------------------------ the long-wavelength limit
say('')
say('Long-wavelength limit (Methods, "Long-wavelength limit")')
say('     A step along the edge t displaces by +eps v_t from one of two kinds of vertex and by -eps v_t from the other, with')
say('     v_t = e_t - (1/5) sum_s e_s.  By the factorization of det(I - uB) the factor of a plane wave of wave vector p is')
say('     u^2 [(chi(u) + 5)^2 - |a(p)|^2], a(p) = sum_t exp(i eps v_t.p), chi(u) = (1-u)(1-4u)/u.')
v_disp = np.eye(5) - 1 / 5                                             # rows: the displacements v_t
eps_, mu_ = 1e-3, 0.6
u_mu = 0.25 - eps_ ** 2 * mu_ ** 2 / 24
chi_mu = (1 - u_mu) * (1 - 4 * u_mu) / u_mu
p_dir = v_disp @ rng.normal(size=5)
p_dir /= np.linalg.norm(p_dir)
a_p = np.sum(np.exp(1j * eps_ * (v_disp @ p_dir)))
pw = ((chi_mu + 5) ** 2 - abs(a_p) ** 2) / (5 * eps_ ** 2)
check(abs(pw - (mu_ ** 2 + 1)) < 1e-4,
      'at u = 1/4 - eps^2 mu^2/24, [(chi(u) + 5)^2 - |a(p)|^2]/(5 eps^2) = mu^2 + p^2, the form (mu^2 - nabla^2) (value %.6f '
      'for mu = 0.6, |p| = 1, eps = 1e-3)' % pw)
say('     The static response at u = 1/4 between two vertices at rest, on a torus of 80^3 cells: the displacements are')
say('     projected on the three directions orthogonal to v_h (a distribution constant along v_h; a step along h does not')
say('     displace).  The sum of the entries of (I - B(p)/4)^-1 over the ten arcs of a cell, p != 0, is transformed back to')
say('     the cells and fitted, for 4 <= r <= 20 along four lattice directions, by C/(4 pi r) + c_0 + c_2 r^2 (the torus')
say('     adds the last two terms).')
disp3 = {1: np.array([1, 0, 0]), 2: np.array([0, 1, 0]), 3: np.array([0, 0, 1]), 4: np.array([-1, -1, -1]), 0: np.array([0, 0, 0])}
proj3 = np.array([[0, .75, -.25, -.25, -.25], [0, -.25, .75, -.25, -.25], [0, -.25, -.25, .75, -.25]])
position = lambda n: np.asarray(n) @ proj3
Lc = 80
kf = 2 * np.pi * np.fft.fftfreq(Lc)
K1, K2, K3 = np.meshgrid(kf, kf, kf, indexing='ij')
kv = np.stack([K1, K2, K3], -1).reshape(-1, 3)
del K1, K2, K3
cell_arcs = [(sh, t) for sh in range(2) for t in range(5)]
cell_index = {a_: i for i, a_ in enumerate(cell_arcs)}
Gsum = np.zeros(kv.shape[0], complex)
for c0 in range(0, kv.shape[0], 32768):
    kc = kv[c0:c0 + 32768]
    Bk = np.zeros((kc.shape[0], 10, 10), complex)
    for (sh, t) in cell_arcs:
        for s in range(5):
            if s == t:
                continue
            dvec = disp3[s] if sh == 0 else -disp3[s]
            Bk[:, cell_index[(1 - sh, s)], cell_index[(sh, t)]] = np.exp(-1j * kc @ dvec)
    Kk = np.eye(10)[None] - 0.25 * Bk
    zero = np.all(np.abs(kc) < 1e-12, axis=1)
    Kk[zero] = np.eye(10)
    Gi = np.linalg.inv(Kk)
    Gi[zero] = 0
    Gsum[c0:c0 + 32768] = Gi.sum(axis=(1, 2))
    del Bk, Kk, Gi
Gr = np.fft.ifftn(Gsum.reshape(Lc, Lc, Lc)).real
del Gsum, kv
coef = []
for dn in ([1, 0, 0], [1, 1, 0], [2, -1, 0], [1, 2, 3]):
    dn = np.array(dn)
    pts_ = []
    for mstep in range(1, 60):
        nvec = mstep * dn
        rr_ = float(np.linalg.norm(position(nvec)))
        if rr_ > 20:
            break
        if rr_ >= 4:
            pts_.append((rr_, Gr[nvec[0] % Lc, nvec[1] % Lc, nvec[2] % Lc]))
    rr = np.array([q[0] for q in pts_])
    Xf = np.stack([1 / (4 * math.pi * rr), np.ones_like(rr), rr ** 2], 1)
    sol = np.linalg.lstsq(Xf, np.array([q[1] for q in pts_]), rcond=None)[0]
    coef.append(sol[0])
say('     coefficient C of 1/(4 pi r) in four lattice directions: %s' % ', '.join('%.3f' % c_ for c_ in coef))
check(max(coef) / min(coef) - 1 < 0.03, 'the static response is C/(4 pi r), the same in every direction (spread %.1f per cent)'
      % (100 * (max(coef) / min(coef) - 1)))

# ------------------------------------------------------------------ the fractions s_d
say('')
say('The fractions s_d of equation (28): the fraction of transitions on which the detection takes place')
largest_eig = lambda Wm: float(np.max(np.linalg.eigvals(Wm).real))


def dlog_lambda(sel):
    """d log(lambda)/dj at j = 0 by a central difference (j = +-1e-5), lambda the largest eigenvalue of the reduced walk
    with the factor e^j on the selected transitions."""
    e_ = 1e-5
    fp_ = np.array([math.exp(e_) if sel(i) else 1.0 for i in range(M_B)])
    fm_ = np.array([math.exp(-e_) if sel(i) else 1.0 for i in range(M_B)])
    return (math.log(largest_eig(reduced_walk(fp_))) - math.log(largest_eig(reduced_walk(fm_)))) / (2 * e_)


s2_factor = dlog_lambda(lambda i: transitions[i][1] == h)
s_one = dlog_lambda(lambda i: i == 17)
check(abs(s2_factor - 60 / 296) < 1e-7 and abs(s_one - 1 / 296) < 1e-7,
      's_2 = M_h/M: with the factor e^j on the transitions along h, d log(lambda)/dj = %.6f = 60/296; on one transition '
      '%.6f = 1/296 (lambda the largest eigenvalue of the reduced walk)' % (s2_factor, s_one))
P_trans = np.zeros((M_B, M_B))                                         # the step from transition to transition
for i, (a, s) in enumerate(transitions):
    for c_, p_ in arr_of[i].items():
        for s2 in range(5):
            if s2 != c_[1]:
                P_trans[transition_index[(c_, s2)], i] += p_ / 4
X_h = np.array([1.0 if s == h else 0.0 for (a, s) in transitions])
X_h /= np.linalg.norm(X_h)
zc = 1 - 1e-7
residue_h = (1 - zc) * (X_h @ np.linalg.solve(np.eye(M_B) - zc * P_trans, X_h))
check(abs(residue_h - 60 / 296) < 1e-5,
      'the same fraction from the pole at z = 1: (1 - z) X_h.(I - z P)^-1 X_h at z = 1 - 1e-7, X_h the normalized indicator '
      'of the transitions along h and P the step from transition to transition, is %.6f = 60/296' % residue_h)
tr_a, tr_b = 17, 203                                                   # one transition of each system


def mixed_pole(dl):
    def logdet(ja, jb):
        mk = np.ones(M_B)
        mk[tr_a] = math.exp(ja)
        mk[tr_b] = math.exp(jb)
        return -np.linalg.slogdet(np.eye(len(other_arcs)) - (1 - dl) * reduced_walk(mk))[1]
    hh = dl * 4
    return dl * dl * (logdet(hh, hh) - logdet(hh, -hh) - logdet(-hh, hh) + logdet(-hh, -hh)) / (4 * hh * hh)


s1_value = 2 * mixed_pole(1e-4) - mixed_pole(2e-4)
check(abs(s1_value * M_B ** 2 - 1) < 0.01,
      's_1 = 1/M^2: for factors on one transition of each system, (1 - z)^2 times the mixed second derivative of '
      '-log det(I - zW) at the pole z -> 1 is the product of their fractions (%.4e, 1/M^2 = %.4e)' % (s1_value, 1 / M_B ** 2))
visits = np.linalg.solve(np.eye(M_B - 1) - np.delete(np.delete(P_trans, tr_a, 0), tr_a, 1), np.delete(P_trans[:, tr_a], tr_a))
check(np.allclose(visits, 1), 'between two recurrences of one transition the walk passes each other transition once on average '
      '(the M of 1 + M + N-cal, equation (29))')

# ------------------------------------------------------------------ f, n equivalent states, positions, H, N-cal, W
say('')
say('f, n equivalent states, the positions, H, N-cal and W (equations (28) and (29))')
arcs_dist2 = [i for i, (S, t) in enumerate(arcs) if size[S] == 2]      # the fifty arcs of the ten vertices at distance two
arr16 = np.zeros(16)
for i in arcs_dist2:
    for j in np.flatnonzero(B[:, i]):
        arr16[set_index[arcs[j][0]]] += 0.25 / len(arcs_dist2)
w_dist2 = np.array([arr16[set_index[S]] if size[S] == 2 else 0 for S in pair_sets])
f_B = float(np.sum(w_dist2 ** 2))
p_dist2 = float(w_dist2.sum())
check(abs(p_dist2 - kept5) < 1e-12 and abs(f_B - kept5 ** 2 / 10) < 1e-12,
      'started uniformly on the fifty arcs of the ten vertices at distance two from Omega, the walk is on these vertices after '
      'one step with probability %.6f = 1 - 2/5, on each alike; two such walks coincide with f = %.6f = (3/5)^2/10'
      % (p_dist2, f_B))
rho10 = np.eye(10) / 10
same_label = np.diag(np.eye(10).ravel())
same10 = float(np.trace(same_label @ np.kron(rho10, rho10)))
check(abs(same10 - 0.1) < 1e-12,
      'two independent uniform recorded labels: the positive same-label effect gives 1/n, '
      'and its complement gives 1 - 1/n (n = 10: %.2f and %.2f)' % (same10, 1 - same10))
Phi1_B = float(Phi_B(1.0))


def H_of(nu, Fp):
    """H of equation (29) for the positions 0, 1, 2, 3 and x = 3 + Fp, counted in steps; they enter divided by 4, so
    that the ten separations D_ are tau/4."""
    tau_ = [0, 0.25, 0.5, 0.75, 0.75 + Fp / 4]
    D_ = [abs(a - b) for a, b in it.combinations(tau_, 2)]
    Mp_ = sum(math.exp(-nu * d) for d in D_) / 10
    Mm_ = sum(math.exp(nu * d) for d in D_) / 10
    return (Mp_ * Mm_) ** -1.5, D_


nu_B = f_B / N_B
H_B, sep_B = H_of(nu_B, N_B)
say('     positions 0, 1, 2, 3, x in steps, with x = 3 + N = 19 (x/4 = %.4f); 1/|Phi(1)| = %.4f' % (0.75 + N_B / 4, -1 / Phi1_B))
say('     the ten separations tau: mean N/2 = 8 steps; tau/4: mean %.4f, variance %.6f; H = %.11f (equation (29), nu = f/N)'
    % (np.mean(sep_B), np.var(sep_B), H_B))
check(abs(3 + N_B - 19) < 1e-6 and abs(-1 / Phi1_B - 19) < 1e-6 and abs(np.mean(sep_B) - 2) < 1e-9 and abs(np.var(sep_B) - 61 / 16) < 1e-9,
      'x = 3 + N = 19 = 1/|Phi(1)|; the ten separations have the mean N/2 (equation (29)); tau/4 has the mean 2 and the '
      'variance 61/16')


def Ncal_of_H_B(H, jmax=40):
    """Take every first return once; higher powers use only unequal first and last lines."""
    tot = -Phi_B(1j * math.sqrt(H))
    for kq in range(2, jmax + 1):
        zk = 4 * (1j * math.sqrt(H) / 4) ** kq
        tot += (-Phi_join_B(zk) if kq % 2 else F_join_B(zk))
    return tot.real


def Ncal_counted(H, counts, signed_counts, join_counts, join_signed, jmax=12):
    """Average over all sampled words, applying the join condition only to powers j >= 2."""
    lengths = np.arange(counts.shape[-1])
    first = -signed_counts @ ((1j * math.sqrt(H)) ** lengths).real
    unsigned_weights = np.zeros(len(lengths))
    signed_weights = np.zeros(len(lengths))
    for kq in range(2, jmax + 1):
        zk = 4 * (1j * math.sqrt(H) / 4) ** kq
        if kq % 2:
            signed_weights -= (zk ** lengths).real
        else:
            unsigned_weights += (zk ** lengths).real
    return (first + join_counts @ unsigned_weights + join_signed @ signed_weights) / counts.sum(axis=-1)


def batch_standard_error(values):
    """Monte Carlo standard error from the sample variance of adjacent time blocks."""
    return float(np.std(values, ddof=1) / math.sqrt(len(values)))


W_of_H_B = lambda H: math.sqrt(H) * float(dF_B(math.sqrt(H))) / N_B
block_size = 1_000_000
block_starts = range(0, len(off_own), block_size)
block_count = len(block_starts)
# A return ending at vertex index t closes on transition t-1. A return crossing
# a boundary is assigned once to its closing transition, with its full length.
return_block = (t_ret[1:] - 1) // block_size
length_bins = int(ret_len.max()) + 1
lengths = np.arange(length_bins)
block_length = return_block * length_bins + ret_len
hist_size = block_count * length_bins
return_hist = np.bincount(block_length, minlength=hist_size).reshape(block_count, length_bins)
sign_hist = np.bincount(block_length, weights=ret_sign, minlength=hist_size).reshape(block_count, length_bins)
join_hist = np.bincount(block_length[can_repeat], minlength=hist_size).reshape(block_count, length_bins)
join_sign_hist = np.bincount(block_length[can_repeat], weights=ret_sign[can_repeat],
                            minlength=hist_size).reshape(block_count, length_bins)
del block_length
total_return_hist = return_hist.sum(axis=0)
total_sign_hist = sign_hist.sum(axis=0)
total_join_hist = join_hist.sum(axis=0)
total_join_sign_hist = join_sign_hist.sum(axis=0)
same_count = len(ret_len) - int(can_repeat.sum())
same_rate = same_count / len(ret_len)
same_from_B = F_B(1.0) - F_join_B(1.0)
same_error = batch_standard_error(1 - join_hist.sum(axis=1) / return_hist.sum(axis=1))
check(abs(same_rate - same_from_B) < 5 * same_error and abs(same_from_B - 21 / 121) < 1e-10,
      'equal first and last lines: %d/%d sampled (%.7f +/- %.7f); from B %.9f = 21/121. '
      'These words enter only at j=1.' % (same_count, len(ret_len), same_rate, same_error, same_from_B))
Nc = 20_000_000
rng_steps = np.random.default_rng(7)
t_sample = rng_steps.integers(t_ret[0] + 1, t_ret[-1] + 1, size=Nc)
sample_hist = np.zeros_like(return_hist)
for start in range(0, Nc, block_size):
    sampled_arrivals = t_sample[start:start + block_size]
    containing = ret_len[np.searchsorted(t_ret, sampled_arrivals, side='left') - 1]
    sample_bins = ((sampled_arrivals - 1) // block_size) * length_bins + containing
    sample_hist += np.bincount(sample_bins, minlength=hist_size).reshape(block_count, length_bins)
del t_sample, sampled_arrivals, containing, sample_bins
total_sample_hist = sample_hist.sum(axis=0)
sample_count_by_block = sample_hist.sum(axis=1)
assert total_return_hist.sum() == len(ret_len) and total_sample_hist.sum() == Nc
assert np.all(return_hist.sum(axis=1) > 0) and np.all(sample_count_by_block > 0)
okW, okN = True, True
for Hs in (0.99997, 0.999, 0.99, 0.95, 0.9, 0.8, 0.7, 0.6, 0.5, 0.4):
    length_weights = Hs ** (lengths / 2.0)
    mW = (total_sample_hist @ length_weights) / Nc
    sW = batch_standard_error((sample_hist @ length_weights) / sample_count_by_block)
    okW &= abs(mW - W_of_H_B(Hs)) < 5 * sW + 1e-7
    mN = Ncal_counted(Hs, total_return_hist, total_sign_hist, total_join_hist, total_join_sign_hist)
    sN = batch_standard_error(Ncal_counted(Hs, return_hist, sign_hist, join_hist, join_sign_hist))
    okN &= abs(mN - Ncal_of_H_B(Hs)) < 5 * sN + 1e-7
check(okW, 'W(H) = sqrt(H) F\'(sqrt(H))/N: the mean of H^(l/2), l the length of the first return that contains a uniformly '
      'chosen step (2 x 10^7 steps, seed 7), agrees with W(H) from B within five standard errors for H = 0.99997, 0.999, '
      '0.99, 0.95, 0.9, 0.8, 0.7, 0.6, 0.5, 0.4')
check(okN, 'N-cal(H), with the repeated joins tested on sampled first and last lines, agrees with the labelled graph within five standard '
      'errors for the same ten values of H')
Ncal_at_H = Ncal_of_H_B(H_B)
W_at_H = W_of_H_B(H_B)
say('     at H of equation (29): N-cal = %.10f, W = %.10f' % (Ncal_at_H, W_at_H))
OUT.flush()

# ==================================================================================================================
say('')
say('PART 3: TWO SYSTEMS, COUNTED')
edge_B, vert_B, phase_B, edge_prev_B, vert_prev_B = sample_walk(T, 2)
sizeA = set_size[vert_A]
sizeB = set_size[vert_B]
del phase_B, edge_prev_B, vert_prev_B, edge_B
say('     a second walk of %d steps from a random arc (seed 2)' % T)

# ------------------------------------------------------------------ d = 2
say('')
say('d = 2')
both = (sizeA[:-1] == 2) & (sizeB[:-1] == 2)
coincide = both & (vert_A[1:] == vert_B[1:]) & (sizeA[1:] == 2)
n_both = int(both.sum())
f_cnt = float(coincide.sum() / n_both)
stay_dist2 = float(np.mean(sizeA[1:][sizeA[:-1] == 2] == 2))
both_after = both & (sizeA[1:] == 2) & (sizeB[1:] == 2)
same_cnt = float((coincide & both_after).sum() / both_after.sum())
def g2_of(s2, f, M, Ncal, nu, H):
    """g_2 = s_2 f/(1 - delta), delta = nu H/(1 + M + N-cal) (equations (24), (29)); 1/(1 - delta) is evaluated as the
    (0, 0) entry of the inverse of [[1, (nu H)^(1/2)], [(nu H)^(1/2), 1 + M + N-cal]]."""
    Sm2 = np.array([[1, math.sqrt(nu * H)], [math.sqrt(nu * H), 1 + M + Ncal]])
    c_ = np.linalg.inv(Sm2)[0, 0]
    return s2 * f * c_, c_


def g2_counted(s2, f, turn_count, counts, signed_counts, join_counts, join_signed):
    """Recompute the mean return length and the full repeat factor on the same time interval."""
    mean_length = (counts @ lengths) / counts.sum()
    nu = f / mean_length
    H_, _ = H_of(nu, mean_length)
    ncal = Ncal_counted(H_, counts, signed_counts, join_counts, join_signed)
    g_, _ = g2_of(s2, f, turn_count, ncal, nu, H_)
    return g_


length_weights = H_B ** (lengths / 2.0)
W_cnt = (total_sample_hist @ length_weights) / Nc
W_by_block = (sample_hist @ length_weights) / sample_count_by_block
f_by_block, g2_by_block, g1_by_block, log_step_by_block = [], [], [], []
for j, start in enumerate(block_starts):
    steps = slice(start, start + block_size)
    retained = off_own[steps]
    departures = edge_next[steps]
    num_retained = np.count_nonzero(retained)
    num_h = np.count_nonzero(retained & (departures == h))
    num_k = np.count_nonzero(retained & (departures == k))
    turn_count = np.count_nonzero(np.bincount(transition_code[steps][retained]))
    num_same = np.count_nonzero(coincide[steps])
    f = num_same / np.count_nonzero(both[steps])
    same_given_after = num_same / np.count_nonzero(both_after[steps])
    f_by_block.append(f)
    g2_by_block.append(g2_counted(num_h / num_retained, f, turn_count, return_hist[j], sign_hist[j],
                                  join_hist[j], join_sign_hist[j]))
    g1_by_block.append((1 - same_given_after) * W_by_block[j] / turn_count ** 2)
    log_step_by_block.append(math.log(trans5) + num_h / len(retained) * math.log(5 * num_k / num_retained))
se_f = batch_standard_error(f_by_block)
g2_cnt = g2_counted(frac_h_counted, f_cnt, M_counted, total_return_hist, total_sign_hist, total_join_hist, total_join_sign_hist)
se_g2 = batch_standard_error(np.log(g2_by_block))
g2_B, c2_B = g2_of(s2_B, f_B, M_B, Ncal_at_H, nu_B, H_B)
say('     paired time blocks: %d, covering %d adjacent transitions (last block %d); complete returns are assigned'
    ' to the block of their closing step' % (block_count, len(both), len(both) - block_starts[-1]))
say('     steps with both walks on the ten vertices at distance two from Omega: %d; a walk on them is on them after the step'
    ' with probability %.6f; both on the same one: f = %.6f +- %.1e' % (n_both, stay_dist2, f_cnt, se_f))
say('     given that both are on the ten after the step: the same vertex %.6f (1/n), a different one %.6f (1 - 1/n), n = 10'
    % (same_cnt, 1 - same_cnt))
say('     g_2 = s_2 f/(1 - delta): s_2, f, M, N and N-cal counted, and H from the counted N and f (equations (24), (29))')
say('     counted in the sampled walks: 1/g_2 = %.3f +- %.3f' % (1 / g2_cnt, se_g2 / g2_cnt))
say('     computed from B:              1/g_2 = %.10f   (1/(1 - delta) = 1 + %.5e)' % (1 / g2_B, c2_B - 1))
check(abs(1 / g2_cnt - 1 / g2_B) < 3 * se_g2 / g2_cnt,
      'the counted 1/g_2 agrees with the computed one within three standard errors (equation (24); Table 2, row d = 2)')
del both, coincide, both_after

# ------------------------------------------------------------------ d = 3
say('')
say('d = 3')
g3_B = math.sqrt(kept3 ** 2 / (3 * 3 - 1))
Phi1_cnt = float(ret_sign.mean())
g3_cnt = math.sqrt(-Phi1_cnt / (4 * (1 + Phi1_cnt)))
phi_by_block = sign_hist.sum(axis=1) / return_hist.sum(axis=1)
se_g3 = batch_standard_error(np.sqrt(-phi_by_block / (4 * (1 + phi_by_block))))
say('     The expression -Phi(z)/[(5 - z^2)(1 + Phi(z))] has the value 1/72 = (1/3)^2/8 at each of the four values')
say('     z = 4 u_d, z^4 = 1 (Supplementary Information, Section S6).  The article writes it at z = i, where 5 - z^2 = 6')
say('     and s = -Phi(i); the sampled walk is the walk at z = 1, where 5 - z^2 = 4, so the program counts Phi(1).')
say('     from the kept amplitude 1/3 of Xi_3 and n = 8: g_3 = ((1/3)^2/8)^(1/2) = %.10f; counted from the signed first'
    ' returns, g_3^2 = -Phi(1)/(4 (1 + Phi(1))) with Phi(1) the mean sign: g_3 = %.5f +- %.5f' % (g3_B, g3_cnt, se_g3))
# The other reading labels five arrivals at the origin and its departure on h.
# A completed excursion with that departure supplies both its arrival mark and
# its departure mark. A crossing between two size-two vertices is a stop.
starts_at_origin = t_ret[:-1]
origin_span = slice(t_ret[0], t_ret[-1])
after_origin_span = slice(t_ret[0] + 1, t_ret[-1] + 1)
crossing = (sizeA[origin_span] == 2) & (sizeA[after_origin_span] == 2)
stopped = np.logical_or.reduceat(crossing, starts_at_origin - t_ret[0])
del crossing
departure_mark = edge_A[starts_at_origin + 1] == h
marks_per_excursion = 1 + departure_mark.astype(np.int8)
successful = ~stopped
marked_successes = np.append(np.bincount(edge_A[starts_at_origin[successful]], minlength=5),
                             np.count_nonzero(successful & departure_mark))
stop_by_block = np.bincount(return_block, weights=stopped * marks_per_excursion, minlength=block_count)
success_by_block = np.bincount(return_block, weights=successful * marks_per_excursion, minlength=block_count)
stop_count = int(stop_by_block.sum())
assert marked_successes.sum() == int(success_by_block.sum())
assert stop_count + marked_successes.sum() == len(stopped) + np.count_nonzero(departure_mark)
per_mark = marked_successes.sum() / (6 * stop_count)
se_per_mark = batch_standard_error(success_by_block / (6 * stop_by_block))
say('     separate crossing-free reading of the same walk: successes at the five arrival marks and the h departure %s;'
    ' stops %d (terminal line summed)' % (marked_successes.tolist(), stop_count))
say('     mean successes per mark per stop = %.8f +- %.8f; analytic 1/72. The counted g_3 above uses signed returns at z = 1.'
    % (per_mark, se_per_mark))
Phii_B = Phi_B(1j)                                    # Phi(i) from the signed matrix, by the same series that gives Phi(1)
check(abs(g3_cnt - g3_B) < 3 * se_g3 and abs(math.sqrt(-Phi1_B / (4 * (1 + Phi1_B))) - g3_B) < 1e-9
      and abs(-Phii_B / (6 * (1 + Phii_B)) - kept3 ** 2 / (3 * 3 - 1)) < 1e-9
      and abs(per_mark - 1 / 72) < 3 * se_per_mark,
      'the two agree within three standard errors; with Phi computed from B, -Phi(1)/(4 (1 + Phi(1))) at z = 1 and '
      '-Phi(i)/(6 (1 + Phi(i))) at z = i both equal (1/3)^2/8; per-mark successes per stop agree with 1/72 within three '
      'standard errors (equation (24); Table 2, row d = 3)')

# ------------------------------------------------------------------ d = 1
say('')
say('d = 1')
g1_cnt = (1 - same_cnt) * W_cnt / M_counted ** 2
g1_B = (1 - same10) * W_at_H / M_B ** 2
log_g1_by_block = np.log(g1_by_block)
se_g1 = batch_standard_error(log_g1_by_block)
say('     g_1 = (1 - 1/n) W/M^2 with n = 10 (equation (24)); 1 - 1/n, M and W counted (W at H computed from B); a pure number')
say('     that multiplies E-cal^-2')
say('     counted: g_1 = %.6e +- %.1e ; computed from B: %.10e' % (g1_cnt, se_g1 * g1_cnt, g1_B))
check(abs(g1_cnt / g1_B - 1) < 3 * se_g1,
      'the counted g_1 agrees with the computed one within three standard errors (equation (24); Table 2, row d = 1)')
say('     E-cal, the rest energy of the system, from the measured G_F: PART 4')

# ------------------------------------------------------------------ d = 0
say('')
say('d = 0')
wB, VB = np.linalg.eig(B / 4)                                          # psi = B psi/4, equation (12): the eigenvalue one
psi = VB[:, int(np.argmin(np.abs(wB - 1)))].real
psi = psi / psi.sum()                                                  # the stationary distribution on the 80 arcs
N_psi = 1 / sum(psi[arc_index[(0, t)]] for t in range(5))             # N = 1/sum_t psi(Omega, t) (Methods, 'Two systems')
say('     ell = 3N [ln(2/5) + q_h ln(5 c_k)] (Methods, "Two systems"), 3 the number of edges of C and')
say('     N = 1/sum_t psi(Omega, t) = %.6f, psi the eigenvector of B/4 with eigenvalue one, normalized to sum one (the'
    % N_psi)
say('     400-term series F\'(1) does not enter ell); q_h is the fraction of all steps that are transitions along h not')
say('     starting from an own arc, c_k the fraction of the transitions not starting from an own arc that go along k;')
say('     g_0 = e^(2 ell).')
mlog_cnt = math.log(trans5) + q_h_counted * math.log(5 * frac_k_counted)
se_mlog = batch_standard_error(log_step_by_block)
mlog_B = math.log(trans5) + (M_h_B / 320) * math.log(eta_B)
ell_cnt, ell_B = 3 * N_psi * mlog_cnt, 3 * N_psi * mlog_B             # ell = 3N times the mean logarithm per step
eell_cnt, eell_B = math.exp(ell_cnt), math.exp(ell_B)
se_g0 = 2 * se_mlog * 3 * N_psi
say('     mean logarithm per step, ln(2/5) + q_h ln(5 c_k): counted %.8f +- %.1e ; from B (q_h = M_h/320, c_k = M_k/M) %.8f'
    % (mlog_cnt, se_mlog, mlog_B))
say('     g_0 = e^(2 ell), a pure number that multiplies E-cal^-2: counted %.4e (relative error %.1f per cent) ; computed from B'
    ' %.10e' % (eell_cnt ** 2, 100 * se_g0, eell_B ** 2))
check(abs(eell_cnt ** 2 / eell_B ** 2 - 1) < 3 * se_g0,
      'the counted g_0 agrees with the computed one within three standard errors (equation (24); Table 2, row d = 0)')

# ==================================================================================================================
say('')
say('PART 4: COUNTED, COMPUTED, MEASURED (Table 2; measured values enter here only, Methods "Comparison with measurement")')
GF = 1.1663785e-5                                                     # G_F/(hbar c)^3 in GeV^-2 (measured)
Ecal_cnt, Ecal_B = math.sqrt(g1_cnt / GF), math.sqrt(g1_B / GF)
say('     with the measured G_F/(hbar c)^3 = 1.1663785(6)e-5 GeV^-2 and g_1 = G_F E-cal^2/(hbar c)^3: E-cal = %.5f +- %.5f GeV'
    ' counted ; %.9f GeV computed from B' % (Ecal_cnt, 0.5 * se_g1 * Ecal_cnt, Ecal_B))
mp_GeV = 0.93827208943                                                # m_p c^2 in GeV (measured)
sig_E = 0.5 * 0.0000006 / 1.1663785 * mp_GeV                          # the uncertainty of E-cal, that of G_F
g0g1_cnt, g0g1_B = eell_cnt ** 2 / g1_cnt, eell_B ** 2 / g1_B
log_g0_by_block = 6 * N_psi * np.asarray(log_step_by_block)
se_g0g1 = batch_standard_error(log_g0_by_block - log_g1_by_block)
say('     paired log-ratio of g_0/g_1: %d blocks, relative Monte Carlo standard error %.8f. Counted uncertainties hold'
    ' measured inputs fixed.' % (block_count, se_g0g1))
rowsT = [
    ('3', 'g_3', '%.4f +- %.4f' % (g3_cnt, se_g3), '%.10f' % g3_B, 'alpha_s(M_Z) = 0.1180(9)'),
    ('2', '1/g_2', '%.3f +- %.3f' % (1 / g2_cnt, se_g2 / g2_cnt), '%.10f' % (1 / g2_B), '1/alpha = 137.035999177(21)'),
    ('1', 'E-cal [GeV]', '%.5f +- %.5f' % (Ecal_cnt, 0.5 * se_g1 * Ecal_cnt), '%.9f' % Ecal_B, 'm_p c^2 = 0.93827208943(29)'),
    ('0', 'g_0/g_1', '%.4e +- %.1e' % (g0g1_cnt, se_g0g1 * g0g1_cnt), '%.7e' % g0g1_B, 'G hbar^2/(G_F c^2) = 5.751847(130)e-34'),
]
say('     %-3s %-13s %-30s %-18s %s' % ('d', '', 'counted in the sampled walks', 'computed from B', 'measured'))
for r_ in rowsT:
    say('     %-3s %-13s %-30s %-18s %s' % r_)
check(abs(1 / g2_B - 137.0359991771) < 2e-10 and abs(g3_B - 0.1178511302) < 1e-10 and abs(Ecal_B - 0.938272218) < 1e-9
      and abs(g0g1_B / 5.7518485e-34 - 1) < 1e-7,
      'computed from B, as in Table 2: g_3 = 0.1178511302, 1/g_2 = 137.0359991771, E-cal = 0.938272218 GeV, '
      'g_0/g_1 = 5.7518485e-34')
check(abs((Ecal_B - mp_GeV) / sig_E) < 1.0,
      'E-cal from the measured G_F equals m_p c^2 within %.2f standard uncertainties (Table 2, row d = 1)' % ((Ecal_B - mp_GeV) / sig_E))
say('')
say('%d statements checked: %d [ok], %d [FAIL]; run time %.0f s' % (NCHK[0], NCHK[1], NCHK[0] - NCHK[1], time.time() - T0))
OUT.close()
sys.exit(int(NCHK[0] != NCHK[1]))
