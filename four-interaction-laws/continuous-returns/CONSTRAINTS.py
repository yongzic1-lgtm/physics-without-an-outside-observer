# -*- coding: utf-8 -*-
"""CONSTRAINTS.py: the constraint problem of the article, solved by general-purpose numerical solvers.

GIVEN TO THE PROGRAM
  The setting of the article: a system has the Hilbert space H = C^n (n is tried from 2 to 6), a pair of systems has
  H x H, and an outcome probability is the pairing Tr(rho E) of equation (1), with its normalization (the
  probabilities of the outcomes of one measurement sum to one).  The form of one step: at a vertex the system leaves
  on the edge s after arriving on the edge t with the entry Xi_st of a scattering matrix, and the move along the
  edge s is the observable gamma_s of one party, (gamma_s x I).  Two constraint functions, through which the
  constraints are passed:
      A1(parts)   operational identity: the components of an unknown along `parts`, which must vanish, because no
                  outcome probability may depend on them (with squared=True: the components of its square);
                  A1_remove(rho, F) removes such a component from a distribution and normalizes the rest;
      A2(maps)    covariance: g(x) - x for maps g that preserve all outcome probabilities, which must vanish;
                  A2_residual(r) the same where g is not linear in the unknown.
  For two systems: the 75 equations of statements (i) to (iii) and of equations (24), (28), (29), written as
  residuals whose coefficients are computed from the solution for one system.

NOT GIVEN
  The dimension n, the role map Theta, the observables gamma_s, the scattering matrix Xi, the weight u of a step, the
  distribution psi, the frame factor c and the couplings g_d. The solver uses the finite equations directly.
  The last check in Part 3 compares the numerical results with the analytic expressions for odd numbers of lines.
  Solver domain: step_table fits real reciprocal reflections whose square is a multiple of I. In the joint fit the
  tested degrees are 1 through 5 and the endpoint counts are 1, 3, 6, 8 and 10. The unit modulus at degree one
  is fixed by single-channel normalization. The supplementary program CLOSURE.py checks the unrestricted permutation-invariant
  scattering phase at the two specified endpoints and solves the resulting reflection equations in positive integers.
  The g3 variable in this fit is the positive coherent octet amplitude. A fit of the separate static energy
  coefficient would require a matter-phase input.

SOLVED
  Linear constraints as null spaces by singular-value decomposition (solve); nonlinear constraints by least squares
  from random starts (solve, two_systems); the stationarity condition (12) as an eigenvector problem (stationary)
  and, as a check, as a null space. The unconditioned stationary statistic is unchanged by one step.
  Prepared records and returns conditioned on a particular mark have their own propagation equations.

RETURNED (printed, and written to CONSTRAINTS.out beside this file)
  Part 1, one system, in the rows of Table 1: n = 4 among 2 to 6; Theta^2 = -I; five anticommuting observables; the
    sixteen pair states and their graph; Xi_5; psi uniform and u = 1/4; the frame factor c = +-i on the six
    antisymmetric pair states; the four sets D, their algebras and signatures; u_d = i^(-d)/4; the alternative
    with the factor on the steps along D only.
  Part 2, two systems: the own arcs; equal/unequal recorded labels and the separate signed exchange witness;
    the charge Q and the factor 4/3; the sets R_d, the
    edges that they leave unchanged, one event or two, the marked edges on which the two systems meet; the 68 unknowns and the 75
    equations solved jointly from eight random starts; the four couplings; the forty choices of h, k and the sign
    of c.
  Part 3, the independent test on the graphs with m = 3, 5, 7, 9 edges per vertex.
  Part 4, the long-wavelength form of the stationarity condition.
Runs in about two minutes with one thread (OMP_NUM_THREADS = OPENBLAS_NUM_THREADS = MKL_NUM_THREADS = 1).  Three
printed numbers depend on the linear-algebra library and its threads, not on the constraints: the rounding residues
of u_d (below 1e-16), the agreement of the starts that reach the joint solution, and the number of A2 calls.
Usage: python CONSTRAINTS.py
"""
import os, sys, time, itertools
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import least_squares

T_START = time.time()
OUT = []
STATEMENTS = [0, 0]                                   # statements checked; statements that fail
CALLS = {"A1": 0, "A2": 0}                            # calls of the two constraint functions
LOG_PATH = os.path.splitext(os.path.abspath(__file__))[0] + ".out"


def say(text=""):
    print(text); sys.stdout.flush(); OUT.append(text)


def check(cond, text):
    STATEMENTS[0] += 1
    if not cond:
        STATEMENTS[1] += 1
    say(("[ok] " if cond else "[FAIL] ") + text)


def write_log():
    with open(LOG_PATH, "wb") as fh:
        fh.write(("\n".join(OUT) + "\n").encode("utf-8"))


def progress(text):
    sys.stderr.write("   %7.1f s  %s\n" % (time.time() - T_START, text)); sys.stderr.flush()


# ------------------------------------------------------------------------------------------------ numerical tools
def null_space(A, tol=1e-9, tall=False):
    u_, s_, vh = np.linalg.svd(np.atleast_2d(A), full_matrices=not tall)   # tall: many more equations than unknowns
    return vh[int((s_ > tol).sum()):].conj().T


def real_imag(r):
    r = np.asarray(r)
    return np.concatenate([r.real.ravel(), r.imag.ravel()])


def matrix_unit(m, a, b):
    E = np.zeros((m, m), dtype=complex); E[a, b] = 1.0
    return E


def complex_matrix_basis(m):
    """a real basis of the complex m x m matrices: E_ab and i E_ab"""
    return [x for a in range(m) for b in range(m) for x in (matrix_unit(m, a, b), 1j * matrix_unit(m, a, b))]


# ------------------------------------------------------------------------------------------------ equation (1)
def probability(rho, E):
    """the pairing Tr(rho E) of equation (1), written entrywise: sum of rho_ij E_ij (real part)"""
    return float(np.real(np.sum(np.asarray(rho) * np.asarray(E))))


def normalized(x):
    """the normalization of equation (1): the probabilities sum to one"""
    return np.asarray(x) / probability(x, np.ones_like(x))


# ------------------------------------------------------------------------------------------------ A1: operational identity
def A1(parts, squared=False):
    """<p, x> = 0 for every p in `parts`: no outcome probability may depend on the components of the unknown x along
    them (squared=True: the components of x x)"""
    CALLS["A1"] += 1
    if squared:
        return ("solve", lambda x: np.array([np.vdot(n_, x @ x) for n_ in parts]))
    return ("linear", lambda x: np.array([np.vdot(n_, x) for n_ in parts]))


def A1_remove(rho, F_none):
    """the distribution rho without its part on F_none (on which no probability may depend), normalized"""
    CALLS["A1"] += 1
    return normalized(np.asarray(rho) * (1 - np.asarray(F_none)))


# ------------------------------------------------------------------------------------------------ A2: covariance
def A2(maps):
    """g(x) - x = 0 for every map g that preserves all outcome probabilities"""
    CALLS["A2"] += 1
    return ("linear", lambda x: np.concatenate([np.ravel(g(x) - x) for g in maps]))


def A2_residual(residual):
    """the same where g is not linear in the unknown: the residual g(x) - x"""
    CALLS["A2"] += 1
    return ("solve", residual)


def A2_repeated(first, j):
    """The j-th power of a first-return word, with each join on the original walk."""
    CALLS["A2"] += 1
    return first(j)


# ------------------------------------------------------------------------------------------------ the solvers
def solve(basis, equations, over=float, starts=8, on_sphere=None, tall=False):
    """the unknowns x = sum c_i basis_i (c real, or complex with over=complex) that satisfy the equations: the linear
    ones as a null space by singular-value decomposition, then the nonlinear ones by least squares from random
    starts.  With on_sphere the solutions are looked for at sum |x|^2 = on_sphere (where the constraints leave the
    size of the unknown free)"""
    flatten = real_imag if over is float else (lambda r: np.asarray(r).ravel())
    vecs = [np.asarray(b) for b in basis]
    lin = [e[1] for e in equations if e[0] == "linear"]
    if lin and vecs:
        A = np.array([np.concatenate([flatten(f(b)) for f in lin]) for b in vecs]).T
        Nn = null_space(A, tall=tall)
        vecs = [sum(c * b for c, b in zip(Nn[:, i], vecs)) for i in range(Nn.shape[1])]
    non = [e[1] for e in equations if e[0] == "solve"]
    if not non or not vecs:
        return vecs

    member = lambda c: sum(ci * b for ci, b in zip(c, vecs))

    def res(c):
        x = member(c)
        r = [real_imag(f(x)) for f in non]
        if on_sphere is not None:
            r.append(np.array([np.sum(np.abs(x) ** 2) - on_sphere]))
        return np.concatenate(r)

    out, rng = [], np.random.default_rng(7)
    first = [rng.standard_normal(len(vecs)) * (1 + 3 * (k_ % 4)) for k_ in range(starts)]
    if len(vecs) <= 3:                                                      # few unknowns: every vector of signs is a
        first += [np.array(c_, dtype=float) * s_ for s_ in (1.0, 3.0)        # start as well
                  for c_ in itertools.product((-1, 0, 1), repeat=len(vecs)) if any(c_)]
    for c0 in first:
        r_ = least_squares(res, c0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if np.max(np.abs(r_.fun)) < 1e-9:
            x = member(r_.x)
            if not any(np.allclose(x, y, atol=1e-6) for y in out):
                out.append(x)
    return out


def stationary(step, source=None):
    """the stationarity condition (12), passed through A2 with the step as the map: every weight u and distribution
    psi >= 0 with psi = u (step) psi, as an eigenvector problem (psi scaled to largest entry 1).  With a source s
    put in at every step: phi = s + (step) phi, as a linear system"""
    CALLS["A2"] += 1
    if source is not None:
        return np.linalg.solve(np.eye(step.shape[0]) - step, source.astype(complex))
    ev, evec = np.linalg.eig(step)
    out = []
    for k_ in range(len(ev)):
        if abs(ev[k_]) < 1e-9:
            continue
        v = evec[:, k_]
        v = v / v[np.argmax(np.abs(v))]
        if np.max(np.abs(v.imag)) < 1e-9 and np.min(v.real) > -1e-9:
            out.append((complex(1 / ev[k_]), np.real(v)))
    return out


def stationary_by_null_space(step, source=None):
    """the same condition handed to the A2 function and solved as a null space.  With a source the unknown is
    (phi, c) and the map is (phi, c) -> (c s + step phi, c)"""
    n_ = step.shape[0]
    if source is None:
        return solve(list(np.eye(n_)), [A2([lambda v: step @ v])])
    ext = np.zeros((n_ + 1, n_ + 1), dtype=complex)
    ext[:n_, :n_] = step; ext[:n_, n_] = source; ext[n_, n_] = 1.0
    ys = solve(list(np.eye(n_ + 1, dtype=complex)), [A2([lambda v: ext @ v])], over=complex)
    return [y[:n_] / y[n_] for y in ys]


# ================================================================================================ PART 1: ONE SYSTEM
# --- the role map and the dimension (equations (5), (7), (8)) --------------------------------------------------------
def role_map(n):
    """Theta v = K conj(v).  K unitary: for every orthonormal basis of detector states the probabilities
    |<Theta w_b|v>|^2 sum to one (normalization of (1); passed as an A2 residual).  A2: no state is distinguished by
    its response to itself, |<Theta v|v>|^2 is the same for every state v (3 n^2 random states)"""
    rng = np.random.default_rng(3)
    vs = rng.standard_normal((3 * n * n, n)) + 1j * rng.standard_normal((3 * n * n, n))
    vs = vs / np.linalg.norm(vs, axis=1)[:, None]
    # the states taken decide a condition that is linear in v v^T for every state: their squares span all the symmetric matrices
    spans_all = bool(np.linalg.matrix_rank(np.array([np.outer(v_, v_).ravel() for v_ in vs])) == n * (n + 1) // 2)
    self_response = lambda Km: np.abs(np.einsum("ki,ij,kj->k", vs, Km.conj().T, vs)) ** 2
    unitary = A2_residual(lambda Km: Km.conj().T @ Km - np.eye(n))
    sols = solve(complex_matrix_basis(n), [unitary, A2_residual(lambda Km: self_response(Km)[1:] - self_response(Km)[0])],
                 starts=6)
    if not sols:
        return None, None
    # the solver returns the common value as zero (the residual has a double zero there, so K comes back to about 1e-8).
    # The same constraint then reads <Theta v|v> = 0 for every v, which is linear in K: handed to the solver in that
    # form, it returns a K with K^T = -K to rounding; and the states taken span every state
    if float(np.max(self_response(sols[0]))) < 1e-9 and spans_all:
        CALLS["A2"] += 1
        zero_self_amplitude = ("linear", lambda Km: np.einsum("ki,ij,kj->k", vs, Km.conj().T, vs))
        exact = solve(complex_matrix_basis(n), [zero_self_amplitude, unitary], starts=6)
        if exact:
            return exact[0], float(np.max(np.abs(exact[0] + exact[0].T)))
    return sols[0], float(np.max(np.abs(sols[0] + sols[0].T)))


def observables(n, Km):
    """the observables a of one system.  A2: a = a^+ (Hermitian) and K conj(a) K^-1 = a (a commutes with Theta).
    A1: no part along I, Tr a = 0.  Their size is left free; taken at Tr(a a) = n, orthonormalized"""
    Ki = np.linalg.inv(Km)
    Qn = solve(complex_matrix_basis(n), [A2([lambda a: a.conj().T, lambda a: Km @ a.conj() @ Ki]), A1([np.eye(n)])])
    out = []
    for a in Qn:
        for g in out:
            a = a - np.real(np.trace(a @ g)) / n * g
        out.append(a / np.sqrt(np.real(np.trace(a @ a)) / n))
    return out


def squares_are_multiples_of_I(Qn, n):
    """A1 on the square: a a has no part other than a multiple of I, for each observable and each sum of two"""
    parts = [matrix_unit(n, a, b) for a in range(n) for b in range(n) if a != b] \
        + [matrix_unit(n, a, a) - matrix_unit(n, a + 1, a + 1) for a in range(n - 1)]
    eq = A1(parts, squared=True)
    # the square of a real combination is a quadratic form in its coefficients: each observable and each sum of two decide it
    combos = list(Qn) + [Qn[s_] + Qn[t_] for s_, t_ in itertools.combinations(range(len(Qn)), 2)]
    return bool(all(np.max(np.abs(eq[1](c_))) < 1e-9 for c_ in combos))


progress("part 1: the dimension n = 2 to 6")
by_dimension = {}
for n_try in range(2, 7):
    K_try, asym_try = role_map(n_try)
    Q_try = observables(n_try, K_try) if K_try is not None else []
    by_dimension[n_try] = (K_try is not None, len(Q_try), squares_are_multiples_of_I(Q_try, n_try) if Q_try else None,
                           K_try, Q_try, asym_try)
n = [n_ for n_ in by_dimension if by_dimension[n_][2]][0]
K, gamma = by_dimension[n][3], by_dimension[n][4]
n_obs = len(gamma)                                    # the five observables; the five edges at a vertex
I_n = np.eye(n)
n_pair = n * n

# --- pair states and their graph -------------------------------------------------------------------------------------
progress("part 1: pair states")
Omega_solutions = solve(list(np.eye(n_pair, dtype=complex)), [A2([lambda v, G=np.kron(g, g): G @ v for g in gamma])],
                        over=complex)
n_Omega = len(Omega_solutions)
Omega = Omega_solutions[0] / np.linalg.norm(Omega_solutions[0])
# an observable L on pair states, used to tell Omega and the ten vertices at distance two from Omega from the rest:
# invariant (A2) under the common rotations exp(0.7 gamma_s gamma_t) of both parties and under the exchange of the
# detector role of the second party (its partial transpose followed by K), with no part along I (A1)
common_rotations = [np.cos(0.7) * I_n + np.sin(0.7) * gamma[s] @ gamma[t] for s, t in itertools.combinations(range(n_obs), 2)]
KK = np.kron(I_n, K); KK_inv = np.linalg.inv(KK)
role_exchange = lambda Mx: KK @ Mx.reshape(n, n, n, n).transpose(0, 3, 2, 1).reshape(n_pair, n_pair) @ KK_inv
L_solutions = solve([matrix_unit(n_pair, a, b) for a in range(n_pair) for b in range(n_pair)],
                    [A2([lambda Mx, G=np.kron(r_, r_): G @ Mx @ G.conj().T for r_ in common_rotations] + [role_exchange]),
                     A1([np.eye(n_pair)])], over=complex)
n_L = len(L_solutions)
L = L_solutions[0] / np.vdot(Omega, L_solutions[0] @ Omega)
P_swap = np.zeros((n_pair, n_pair))                   # the exchange of the two parties
for i in range(n):
    for j in range(n):
        P_swap[i * n + j, j * n + i] = 1
pair_states, neighbour, i = [Omega], {}, 0            # (gamma_s x I)|S> = +-|S'>: the vertices and edges with their signs
while i < len(pair_states):
    for s in range(n_obs):
        v = np.kron(gamma[s], I_n) @ pair_states[i]
        for j, w in enumerate(pair_states):
            ov = np.vdot(w, v)
            if abs(abs(ov) - 1) < 1e-9:
                neighbour[(i, s)] = (j, int(round(ov.real))); break
        else:
            pair_states.append(v); neighbour[(i, s)] = (len(pair_states) - 1, 1)
    i += 1
n_vertices = len(pair_states)
occupation = np.array([[(1 - np.real(np.vdot(st, np.kron(g, g) @ st))) / 2 for g in gamma] for st in pair_states])   # n_s
L_value = np.array([np.real(np.vdot(st, L @ st)) for st in pair_states])
v_Omega = int(np.argmax(L_value))                     # the vertex Omega

# --- one step at a vertex (equation (11)) -----------------------------------------------------------------------------
BOTH_SIGNS = {}   # for each m: the solutions that pass amplitude between edges; their probabilities; whether both signs came back


def step_table(m, kind):
    """the table at a vertex of m equivalent edges.  A2: every exchange of two edges leaves it unchanged.  A1: a step
    repeated at once changes no probability: for kind 'probability' the return along the edge of arrival has
    probability zero (the diagonal); for kind 'amplitude' the square of the table has no part other than a multiple
    of I.  The size of the table is then free; the stationarity condition (12) on the table returns it"""
    swaps = [np.eye(m)[list(p)] for p in itertools.permutations(range(m)) if sum(i != j for i, j in enumerate(p)) == 2]
    tables = [matrix_unit(m, a, b).real for a in range(m) for b in range(m)]
    symmetric = A2([lambda X, g=g: g @ X @ g.T for g in swaps])
    if kind == "probability":
        family = solve(tables, [symmetric, A1([matrix_unit(m, t, t).real for t in range(m)])])
        D = family[0] / family[0][0, 1]                                     # entry 1 for each allowed transition
        (u_, psi_), = stationary(D)
        return u_.real * D, D, len(family)
    parts = [matrix_unit(m, a, b).real for a in range(m) for b in range(m) if a != b] \
        + [(matrix_unit(m, a, a) - matrix_unit(m, a + 1, a + 1)).real for a in range(m - 1)]
    out, members = [], []
    for D in solve(tables, [symmetric, A1(parts, squared=True)], on_sphere=float(m)):
        members.append(D)
        X = (lambda ex_: (ex_[0][0].real if ex_ else 1.0))(stationary(D)) * D     # the sign fixed by the stationary constant vector
        if not any(np.allclose(X, Y, atol=1e-7) for Y in out):
            out.append(X)
    passing = [X for X in out if abs(X[0, 1]) > 1e-9]                       # amplitude passes between different edges
    assert len(passing) == 1, "the table among %d equivalent edges: %d solutions pass amplitude" % (m, len(passing))
    # the constraints return the table up to a common sign: both signs come back, with the same probabilities
    both_ = [D for D in members if abs(D[0, 1]) > 1e-9]
    BOTH_SIGNS[m] = (len(both_), len({tuple(np.round(np.abs(D) ** 2, 9).ravel()) for D in both_}),
                     bool(any(np.allclose(D, passing[0], atol=1e-7) for D in both_)
                          and any(np.allclose(D, -passing[0], atol=1e-7) for D in both_)))
    return passing[0]


progress("part 1: one step")
step_probabilities_5, D5, n_free_5 = step_table(n_obs, "probability")
step_probabilities_2, D2, n_free_2 = step_table(2, "probability")
Xi5, Xi3, Xi2 = step_table(n_obs, "amplitude"), step_table(n_obs - 2, "amplitude"), step_table(2, "amplitude")
XI = {m_: step_table(m_, "amplitude") for m_ in range(2, n_obs + 1)}      # Xi_m for m = 2 to 5


def step_operator(obs, X):
    """one step on H x H x C^m: the table X at the vertex, then the move along the edge of departure (gamma_s x I)"""
    m_ = len(obs)
    R_ = sum(np.kron(np.kron(obs[s], I_n), matrix_unit(m_, s, s)) for s in range(m_))
    C_ = np.kron(np.eye(n_pair), X)
    return R_ @ C_


n_arcs = n_vertices * n_obs                           # an arc: a vertex with the edge of arrival
arc = lambda x, t: x * n_obs + t
vertex_of = lambda a: a // n_obs
edge_of = lambda a: a % n_obs
vertex_basis = np.kron(np.array(pair_states).T, np.eye(n_obs))
B_signed_raw = vertex_basis.conj().T @ step_operator(gamma, D5) @ vertex_basis    # the step, its size left free
real_entries = bool(np.max(np.abs(B_signed_raw.imag)) < 1e-9)
B_signed = np.round(B_signed_raw.real, 12)            # with the signs of the edges
B = np.abs(B_signed) ** 2                             # the probabilities: entry 1 for each allowed transition
edge_maps = vertex_basis.conj().T @ sum(np.kron(np.kron(gamma[s], I_n), matrix_unit(n_obs, s, s)) for s in range(n_obs)) @ vertex_basis
edges_have_two_ends = bool(np.allclose(edge_maps @ edge_maps, np.eye(n_arcs)))

# --- the stationarity condition (12), (13) ----------------------------------------------------------------------------
progress("part 1: the stationarity condition")
stationary_solutions = stationary(B)
u, psi = stationary_solutions[0][0].real, stationary_solutions[0][1]
zero_moduli = np.sort(np.abs(1 / np.array([lam for lam in np.linalg.eigvals(B) if abs(lam) > 1e-9])))   # zeros of det(I - uB)
U, U_signed = u * B, u * B_signed
psi_dual = normalized(stationary(B.T)[0][1])          # the stationary distribution of the transposed step, normalized
transitions = [(a, b) for a in range(n_arcs) for b in range(n_arcs) if abs(U[b, a]) > 1e-12]   # from the arc a to the arc b
n_transitions = len(transitions)
rho_all = np.array([psi_dual[a] * U[b, a] for (a, b) in transitions])    # the stationary probability of each transition

# the same condition handed to the A2 function as an invariance and solved as a null space; with a source
psi_null = stationary_by_null_space(U)
source = np.zeros(n_arcs); source[0] = 1.0
phi_linear = stationary(0.5j * U_signed, source=source)
phi_null = stationary_by_null_space(0.5j * U_signed, source=source)
stationarity_as_null_space = bool(len(psi_null) == 1 and np.allclose(psi_null[0] / psi_null[0][0], psi / psi[0])
                                  and len(phi_null) == 1 and np.allclose(phi_linear, phi_null[0], atol=1e-10))

# u from the normalization of (1): the transitions out of each arc carry probability one; the remainder 1 - u (their
# number), on which no probability may depend, is removed by A1.  The unknown is (u, 1)
normalization_rows = [np.array([-B[:, a].sum(), 1.0]) for a in range(n_arcs)]
u_solutions = solve(list(np.eye(2)), [A1(normalization_rows)])
u_normalization = float(u_solutions[0][0] / u_solutions[0][1]) if len(u_solutions) == 1 else float("nan")

# psi from the relabellings of the graph (A2): the move of every vertex along one edge s; the exchange of two edge labels
label_of = {x: tuple(int(round(v)) for v in occupation[x]) for x in range(n_vertices)}    # the set S of a vertex |S>
vertex_with_label = {v: x for x, v in label_of.items()}


def arc_permutation(vertex_to, edge_to):
    Pm = np.zeros((n_arcs, n_arcs))
    for x in range(n_vertices):
        for t in range(n_obs):
            Pm[arc(vertex_to(x), edge_to(t)), arc(x, t)] = 1.0
    return Pm


graph_relabellings = [arc_permutation(lambda x, s=s: neighbour[(x, s)][0], lambda t: t) for s in range(n_obs)]
for s_, t_ in itertools.combinations(range(n_obs), 2):
    pi_ = list(range(n_obs)); pi_[s_], pi_[t_] = t_, s_
    graph_relabellings.append(arc_permutation(lambda x, pi_=pi_: vertex_with_label[tuple(label_of[x][pi_[j]] for j in range(n_obs))],
                                              lambda t, pi_=pi_: pi_[t]))
relabellings_commute_with_B = all(np.allclose(g @ B, B @ g) for g in graph_relabellings)
psi_relabel = solve(list(np.eye(n_arcs)), [A2([lambda p_, g=g: g @ p_ for g in graph_relabellings])])
psi_from_relabellings = bool(relabellings_commute_with_B and len(psi_relabel) == 1
                             and np.allclose(psi_relabel[0] / psi_relabel[0][0], psi / psi[0]))


# one table at every vertex: an unknown table X_x at each vertex x; A2 under the same relabellings of the graph and A1
# (no return along the edge of arrival) leave one solution
def table_relabelling(vertex_to, edge_to):
    to_v = [vertex_to(x) for x in range(n_vertices)]
    to_e = [edge_to(t) for t in range(n_obs)]

    def g(Xs):
        out = np.zeros_like(Xs)
        for x in range(n_vertices):
            for a_, b_ in itertools.product(range(n_obs), repeat=2):
                out[to_v[x], to_e[a_], to_e[b_]] = Xs[x, a_, b_]
        return out
    return g


table_relabellings = [table_relabelling(lambda x, s=s: neighbour[(x, s)][0], lambda t: t) for s in range(n_obs)]
for s_, t_ in itertools.combinations(range(n_obs), 2):
    pi_ = list(range(n_obs)); pi_[s_], pi_[t_] = t_, s_
    table_relabellings.append(table_relabelling(lambda x, pi_=pi_: vertex_with_label[tuple(label_of[x][pi_[j]] for j in range(n_obs))],
                                                lambda t, pi_=pi_: pi_[t]))
tables_basis, return_parts = [], []
for x in range(n_vertices):
    for a_, b_ in itertools.product(range(n_obs), repeat=2):
        E_ = np.zeros((n_vertices, n_obs, n_obs)); E_[x, a_, b_] = 1.0
        tables_basis.append(E_)
        if a_ == b_:
            return_parts.append(E_)
tables_solution = solve(tables_basis, [A2(table_relabellings), A1(return_parts)], tall=True)
one_table = bool(len(tables_solution) == 1
                 and all(np.allclose(tables_solution[0][x] / tables_solution[0][0, 0, 1], D5) for x in range(n_vertices)))

# --- frames and sectors (equations (19), (20)) --------------------------------------------------------------------------
progress("part 1: frames and sectors")
# the six antisymmetric pair states (a null space): Omega and (gamma_t x I) Omega
antisymmetric_space = null_space(P_swap + np.eye(n_pair))
e_basis = [Omega] + [1j * (np.kron(gamma[t], I_n) @ Omega) for t in range(n_obs)]
n6 = n_obs + 1
six_ok = bool(antisymmetric_space.shape[1] == n6 and np.linalg.matrix_rank(np.array(e_basis).T) == n6
              and all(np.linalg.norm(P_swap @ e_ + e_) < 1e-9 for e_ in e_basis))
# on them the overlap Tr(rho_1 rho_2) of the reduced states of the two parties is 1/2 - |sum xi^2|^2 / 4
rng_form = np.random.default_rng(17)
overlap_form = True
for _ in range(24):
    xi = rng_form.standard_normal(n6) + 1j * rng_form.standard_normal(n6)
    xi = xi / np.linalg.norm(xi)
    Psi = sum(c_ * e_ for c_, e_ in zip(xi, e_basis)).reshape(n, n)
    rhoA, rhoB = Psi @ Psi.conj().T, Psi.T @ Psi.conj()
    overlap_form = overlap_form and bool(abs(probability(rhoA.T, rhoB) - (0.5 - abs(np.sum(xi * xi)) ** 2 / 4)) < 1e-9)
# the frame factor c of q_D = I - P_D + c P_D: q_D unitary, |c|^2 = 1; Q o q_D a real form, c c real (A2 residual);
# Q o q_D different from Q, c c not 1 (A1: otherwise no probability depends on the marking)
factor_solutions = solve([np.array([1.0 + 0j]), np.array([1j])],
                         [A2_residual(lambda qv: np.array([abs(qv[0]) ** 2 - 1.0, (qv[0] * qv[0]).imag]))])
CALLS["A1"] += 1
c_roots = sorted([qv for qv in factor_solutions if abs(qv[0] * qv[0] - 1) > 1e-9], key=lambda qv: -qv[0].imag)
# the four sets D: empty; the last edge h; h and the preceding edge k; the set C of the three others
h6, k6 = 0, 1
D_sets = [[], [1 + h6], [1 + h6, 1 + k6], [1 + t for t in range(n_obs) if t not in (h6, k6)]]
real_basis_6 = [matrix_unit(n6, a, b).real for a in range(n6) for b in range(n6)]
algebra_dims, centres, signatures, cone_signatures = [], [], [], []
for D_ in D_sets:
    PD = np.zeros((n6, n6))
    for a in D_:
        PD[a, a] = 1.0
    qD = np.eye(n6) - PD + complex(c_roots[0][0]) * PD
    GD = (qD.T @ qD).real                                                   # the form Q o q_D on the six
    # the real antisymmetric matrices on the six that preserve the division into D and the rest; those that commute with all
    keep6 = solve(real_basis_6, [A2([lambda T: -T.T, lambda T, PD=PD: PD @ T @ PD + (np.eye(n6) - PD) @ T @ (np.eye(n6) - PD)])])
    cen6 = solve(keep6, [A2([lambda c, b=b: c + (c @ b - b @ c) for b in keep6])])
    algebra_dims.append(len(keep6)); centres.append(cen6)
    wG = np.linalg.eigvalsh(GD)
    signatures.append((int((wG > 0.5).sum()), int((wG < -0.5).sum())))
    if D_:
        n0 = np.zeros(n6); n0[0] = 1.0; n0[D_[0]] = 1.0                    # a null vector of the form
        Wn = null_space(np.array([GD @ n0, n0])).real                       # the directions orthogonal to G_D n0 and to n0
        wN = np.linalg.eigvalsh(Wn.T @ GD @ Wn)
        cone_signatures.append((abs(float(n0 @ GD @ n0)) < 1e-12, int((wN < -0.5).sum()), int((wN > 0.5).sum())))
    else:
        cone_signatures.append(None)
# the sectors: each step weighted by det q_D = c^d; the stationarity condition returns u_d.  With the factor on the steps
# along D only, the spectral radius of the weighted step falls below that of B
c_frame = complex(c_roots[0][0])
u_sector, radius_along_D = [], []
for D_ in D_sets:
    got_ = stationary(c_frame ** len(D_) * B)
    u_sector.append(complex(got_[0][0]) if len(got_) == 1 else None)
    if D_:
        along_D = np.array([c_frame if (edge_of(b_) + 1) in D_ else 1.0 for b_ in range(n_arcs)])
        radius_along_D.append(float(np.max(np.abs(np.linalg.eigvals(along_D[:, None] * B)))))
sectors_ok = bool(all(z_ is not None and abs(z_ - u / c_frame ** len(D_)) < 1e-9 for z_, D_ in zip(u_sector, D_sets))
                  and all(r_ < 1 / u - 1e-3 for r_ in radius_along_D))
# the centre at d = 2 is the rotation of the plane of e_h and e_k; on the pair states it is generated by gamma_h gamma_k
plane_hk = matrix_unit(n6, 1 + h6, 1 + k6).real - matrix_unit(n6, 1 + k6, 1 + h6).real
P_hk6 = matrix_unit(n6, 1 + h6, 1 + h6).real + matrix_unit(n6, 1 + k6, 1 + k6).real
g_hk = np.cos(0.3) * I_n + np.sin(0.3) * gamma[h6] @ gamma[k6]
E6 = np.array(e_basis).T
R6 = np.linalg.lstsq(E6, np.kron(g_hk, g_hk) @ E6, rcond=None)[0]
plane_rotated = bool(np.allclose(E6 @ R6, np.kron(g_hk, g_hk) @ E6) and np.allclose(R6 - np.eye(n6), P_hk6 @ (R6 - np.eye(n6)) @ P_hk6)
                     and not np.allclose(R6, np.eye(n6)))
centre_from_gamma_hk = bool(len(centres[2]) == 1
                            and np.allclose(np.abs(centres[2][0]) / np.max(np.abs(centres[2][0])), np.abs(plane_hk))
                            and plane_rotated)

say("CONSTRAINTS.py: the constraints A1 and A2 of the article, solved by general-purpose numerical solvers")
say("receives:  the setting (H = C^n with n = 2 to 6, pairs on H x H, outcome probabilities by equation (1) with its")
say("           normalization); the form of one step (the scattering matrix Xi at a vertex, then the move (gamma_s x I)")
say("           along the edge of departure); the function A1 (the components of an unknown on which no outcome")
say("           probability may depend) and the function A2 (g(x) - x for maps g that preserve all outcome probabilities);")
say("           for two systems, the 75 equations of statements (i) to (iii) and of equations (24), (28), (29), with")
say("           coefficients computed from the solution for one system")
say("does not receive:  n, Theta, the observables, Xi, u, psi, c or the couplings; no closed form and no measured value")
say("solver domain:  reciprocal reflections; degrees 1 to 5 and label counts 1, 3, 6, 8, 10 in the joint fit.")
say("           The one-channel modulus is 1. CLOSURE.py checks phase saturation and the positive-integer endpoint equations.")
say("solvers:   null spaces by singular-value decomposition; least squares from random starts; the eigenvectors of (6)")
say("")
say("PART 1: ONE SYSTEM (the rows of Table 1)")
say("Role map Theta and dimension n (equations (5) to (8); Table 1, rows 1 and 2)")
for n_ in sorted(by_dimension):
    ok_, nq_, sq_, K_, Q_, asym_ = by_dimension[n_]
    if not ok_:
        say("     n = %d: no unitary K with |<Theta v|v>| the same for every v" % n_)
    elif nq_ == 0:
        say("     n = %d: K exists (largest |K + K^T| %.0e); no observable commutes with Theta and has no part along I"
            % (n_, asym_))
    else:
        say("     n = %d: K exists (largest |K + K^T| %.0e); %d observables commute with Theta and have no part along I;"
            " their squares %s" % (n_, asym_, nq_, "are multiples of I" if sq_ else "are not all multiples of I"))
check([n_ for n_ in by_dimension if by_dimension[n_][2]] == [n],
      "(3) a solution for n = %d only among n = 2 to 6: a role map exists and every observable that commutes with Theta"
      " and has no part along I squares to a multiple of I (a measurement with two outcomes)" % n)
check(by_dimension[n][5] < 1e-9,
      "(2) n = %d: K unitary and |<Theta v|v>| the same for every v give <Theta v|v> = 0 and K^T = -K (largest"
      " |K + K^T| %.0e); with K unitary, Theta^2 = K conj(K) = -I" % (n, by_dimension[n][5]))
check(n_obs == 5 and by_dimension[n][2],
      "(4) %d orthonormal observables (Tr gamma_s gamma_t = %d delta_st) commute with Theta and have no part along I;"
      " each and each sum of two squares to a multiple of I, so gamma_s gamma_t + gamma_t gamma_s = 2 delta_st I"
      % (n_obs, n))
say("Pair states and their graph (Fig. 1a)")
check(n_Omega == 1, "one pair state Omega with (gamma_s x gamma_s) Omega = Omega for every s (A2; a null space of"
      " dimension one)")
check(n_vertices == 16 and real_entries and edges_have_two_ends,
      "the observables (gamma_t x I) of one party take Omega to %d pair states (the vertices), each with %d edges,"
      " (gamma_t x I)|S> = +-|S'>; the step on the %d arcs has real entries with these signs, and (gamma_t x I)^2 = I"
      " on them: every edge has two ends" % (n_vertices, n_obs, n_vertices * n_obs))
check(n_L == 1 and v_Omega == 0,
      "one observable L on pair states (up to a factor) invariant under the common rotations of both parties and under"
      " the exchange of the detector role of the second, with no part along I; its value is largest on Omega (used"
      " in Part 2 to find the ten vertices at distance two from Omega)")
say("One step (equation (11); Table 1, row 4)")
check(n_free_5 == 1 and n_free_2 == 1,
      "transition probabilities at a vertex: invariant under the exchange of two edges (A2), zero for the return along"
      " the edge of arrival (A1): one solution up to a factor, for m = 5 and for m = 2")
say("     the stationarity condition on this table at one vertex: each of the four other edges with probability %.12f"
    % step_probabilities_5[0, 1])
check(bool(BOTH_SIGNS) and all(v_ == (2, 1, True) for v_ in BOTH_SIGNS.values()),
      "(5) the scattering matrix at a vertex of m edges: invariant under the exchange of two edges (A2), its square with"
      " no part other than a multiple of I (A1), at Tr(Xi^T Xi) = m; the solutions that pass amplitude between edges"
      " are +Xi and -Xi, with the same probabilities |Xi_st|^2 (m = %s); the sign is fixed by the eigenvalue +1 on"
      " the constant vector" % ", ".join(str(m_) for m_ in sorted(BOTH_SIGNS)))
say("     Xi_m off the diagonal | on the diagonal:  %s"
    % ";  ".join("m = %d  %.12f | %.12f" % (m_, round(XI[m_][0, 1], 12) + 0.0, round(XI[m_][0, 0], 12) + 0.0)
                 for m_ in sorted(XI)))
say("     Xi_5: %.12f off the diagonal, %.12f on the diagonal" % (Xi5[0, 1], Xi5[0, 0]))
check(one_table, "one table at every vertex: with an unknown table at each of the %d vertices, invariance under the"
      " relabellings of the graph (A2) and no return along the edge of arrival (A1) leave one solution, the same table"
      " at every vertex" % n_vertices)
say("Stationarity (equations (12), (13); Table 1, row 5)")
check(len(stationary_solutions) == 1 and np.allclose(psi, 1),
      "(6) psi = u B psi with psi >= 0 on the %d arcs (%d transitions), as an eigenvector problem: one solution, psi"
      " uniform, u = %.12f" % (n_arcs, n_transitions, u))
check(stationarity_as_null_space,
      "(6) the same condition as the invariance of psi under the step (A2), solved as a null space: one solution, the"
      " same psi; with a source s, phi = s + (i/2) u B_signed phi by a linear solve and as a null space: the same phi")
check(abs(u_normalization - u) < 1e-12,
      "u from the normalization of (1): the four transitions out of an arc carry probability one, and A1 removes the"
      " remainder 1 - 4u on each of the %d arcs: u = %.12f" % (n_arcs, u_normalization))
check(abs(abs(Xi5[0, 1]) / (1 + abs(Xi5[0, 0])) - u) < 1e-9,
      "u from Xi_5: |Xi_st| / (1 + |Xi_tt|) = %.12f, the probability of each of the four other edges given a change of"
      " edge" % (abs(Xi5[0, 1]) / (1 + abs(Xi5[0, 0]))))
check(psi_from_relabellings,
      "psi from the relabellings of the graph: the %d moves of every vertex along one edge and the %d exchanges of two"
      " edge labels commute with B, and the one distribution invariant under them (A2) is psi"
      % (n_obs, n_obs * (n_obs - 1) // 2))
zero_moduli_set = sorted({round(float(z_), 6) for z_ in zero_moduli})
check(zero_moduli_set == [0.25, 0.5, 1.0] and int(np.sum(np.abs(zero_moduli - u) < 1e-9)) == 1,
      "(7) the zeros of det(I - uB), the inverse eigenvalues of B: the least, u = %.12f, is simple; the moduli are %s"
      % (zero_moduli[0], ", ".join("%g" % z_ for z_ in zero_moduli_set)))
say("Frames and sectors (equations (19), (20); Table 1, row 6)")
check(six_ok, "the pair states that change sign under the exchange of the two parties span %d dimensions, with the"
      " basis e_0 = Omega, e_t = i (gamma_t x I) Omega" % n6)
check(overlap_form, "the overlap Tr(rho_1 rho_2) of the reduced states of the two parties on sum_a xi_a e_a is"
      " 1/2 - |Q(xi)|^2 / 4, Q(xi) = sum_a xi_a^2 (24 random states)")
check(len(factor_solutions) == 4 and len(c_roots) == 2 and abs(c_roots[0][0] - np.conj(c_roots[1][0])) < 1e-9,
      "(8) the frame factor c of q_D = I - P_D + c P_D: q_D unitary and Q o q_D real give %d solutions; Q o q_D"
      " different from Q leaves %d: c = %s" % (len(factor_solutions), len(c_roots),
                                               ", ".join("%+.0f i" % qv[0].imag for qv in c_roots)))
say("     the four sets D (empty; h; h, k; C): the real rotations of the six that preserve the form and the division,"
    " so(6-d) + so(d), have dimensions %s" % ", ".join(str(n_) for n_ in algebra_dims))
check([len(c_) for c_ in centres] == [0, 0, 1, 0] and centre_from_gamma_hk,
      "a centre exists for d = 2 only (D = {h, k}); it is the rotation of the plane of e_h and e_k, and"
      " exp(0.3 gamma_h gamma_k) on both parties rotates that plane only: the centre is generated by gamma_h gamma_k")
say("     signature of Q o q_D (positive | negative) for d = 0, 1, 2, 3:  %s"
    % ",  ".join("%d | %d" % fs_ for fs_ in signatures))
check(all(cs_ is None or cs_[0] for cs_ in cone_signatures),
      "e_0 + e_a (a in D) is a null vector of Q o q_D; on the directions orthogonal to it and to its image under the"
      " form, the form has (negative | positive)  %s  for d = 1, 2, 3; at d = 2 that of Minkowski space"
      % ",  ".join("%d | %d" % cs_[1:] for cs_ in cone_signatures if cs_ is not None))
check(sectors_ok, "(9) with each step weighted by det q_D = c^d, the stationarity condition returns u_d = c^(-d) u;"
      " with the factor c on the steps along D only, the spectral radius of the weighted step is below that of B")
say("     u_d for d = 0, 1, 2, 3:  %s" % ",  ".join("%.4g%+.4gi" % (z_.real + 0.0, z_.imag + 0.0) for z_ in u_sector))
say("     the factor c on the steps along D only, d = 1, 2, 3: spectral radius %s (that of B: %.0f)"
    % (", ".join("%.4f" % r_ for r_ in radius_along_D), 1 / u))
say("     labels: here h = gamma_%d, k = gamma_%d and c = %+.0f i; the 40 choices of h, k and the sign of c are solved"
    " in Part 2" % (h6 + 1, k6 + 1, c_frame.imag))
write_log()

# ================================================================================================ PART 2: TWO SYSTEMS
def invariant_by_iteration(maps, d_):
    """the operators X on d_ dimensions that every map X -> G X G^+ leaves unchanged (A2), where the unknown is too
    large for the null space of solve: the same null space by iteration.  C(X) = sum over G of (2 X - G X G^+ -
    G^+ X G) is zero exactly on the invariant operators and positive on every other; a block of four matrices is
    multiplied by 1 - C / (the largest value of C) again and again and kept orthonormal, until each member either is
    left unchanged by C (to 1e-12) or has a value of C that is clearly not zero and has stopped falling"""
    CALLS["A2"] += 1
    C_of = lambda Xm: sum(2 * Xm - G_ @ Xm @ G_.conj().T - G_.conj().T @ Xm @ G_ for G_ in maps)
    top = 4.0 * len(maps)
    rg = np.random.default_rng(13)
    block = [rg.standard_normal((d_, d_)) + 1j * rg.standard_normal((d_, d_)) for _ in range(4)]
    left, value, before = None, None, None
    for it_ in range(1, 40001):
        fresh = []
        for Xm in block:
            Xm = Xm - C_of(Xm) / top
            for Ym in fresh:
                Xm = Xm - np.vdot(Ym, Xm) * Ym
            fresh.append(Xm / np.linalg.norm(Xm))
        block = fresh
        if it_ % 20 == 0:
            images = [C_of(Xm) for Xm in block]
            left = [float(np.linalg.norm(Im_)) for Im_ in images]
            value = [float(np.vdot(Xm, Im_).real) for Xm, Im_ in zip(block, images)]
            if before is not None and all(l_ < 1e-12 or (v_ > 1e-2 and abs(v_ - b_) < 1e-3 * v_)
                                          for l_, v_, b_ in zip(left, value, before)):
                break
            before = value
    else:
        raise ValueError("the null space by iteration did not settle")
    assert max(value) > 1e-2                                               # the block is larger than the null space
    return [Xm for Xm, l_ in zip(block, left) if l_ < 1e-12]


def exchange_witnesses(n_):
    """Coefficients of the common-unitary invariant witnesses P and I-P.

    Their diagonal matrix elements on product labels agree with equal and
    unequal labels. P itself has eigenvalue -1 on an antisymmetric pair.
    """
    d2_ = n_ * n_
    Pn = np.zeros((d2_, d2_))
    for i_ in range(n_):
        for j_ in range(n_):
            Pn[i_ * n_ + j_, j_ * n_ + i_] = 1
    rg = np.random.default_rng(11)
    gs = []
    for _ in range(6):
        Q_, _r = np.linalg.qr(rg.standard_normal((n_, n_)) + 1j * rg.standard_normal((n_, n_)))
        gs.append(np.kron(Q_, Q_))
    if n_ <= 3:
        span = solve([matrix_unit(d2_, a_, b_) for a_ in range(d2_) for b_ in range(d2_)],
                     [A2([lambda Mx, G_=G_: G_ @ Mx @ G_.conj().T for G_ in gs] + [lambda Mx: Pn @ Mx @ Pn])], over=complex)
    else:
        span = invariant_by_iteration(gs + [Pn], d2_)
    expected = [np.eye(d2_)] + ([Pn] if n_ > 1 else [])                    # the solutions span I and P
    cols = np.array([np.asarray(S_).reshape(-1) for S_ in span]).T
    assert len(span) == len(expected), "two systems on %d states: %d solutions" % (n_, len(span))
    for N_ in expected:
        fit_ = np.linalg.lstsq(cols, N_.reshape(-1).astype(complex), rcond=None)[0]
        assert np.linalg.norm(cols @ fit_ - N_.reshape(-1)) < 1e-9
    e0 = np.eye(n_)[0]
    probes = [np.kron(e0, e0)] + ([np.kron(e0, np.eye(n_)[1])] if n_ > 1 else [])    # the same state; different states
    val = lambda probe: [float(np.vdot(probe, N_ @ probe).real) for N_ in expected]
    k_ = len(expected)
    rows_, rhs_ = [], []
    if n_ > 1:
        rows_.append(val(probes[1]) + [0.0] * k_); rhs_.append(0.0)        # Pi_+: probability zero in different states
    rows_.append([0.0] * k_ + val(probes[0])); rhs_.append(0.0)            # Pi_-: probability zero in the same state
    for probe in probes:                                                   # Pi_+ + Pi_- = I
        rows_.append(val(probe) + val(probe)); rhs_.append(1.0)
    c_ = np.linalg.solve(np.array(rows_), np.array(rhs_))
    part = lambda cc: (float(cc[0]), float(cc[1]) if k_ > 1 else 0.0)
    return {1: part(c_[:k_]), -1: part(c_[k_:])}


EXCHANGE = {}


def exchange_coefficients(n_):
    if n_ not in EXCHANGE:
        EXCHANGE[n_] = exchange_witnesses(n_)
    return EXCHANGE[n_]


def trace_Pi(rA, rB, e):
    """Positive same/unequal-label effect on two diagonal endpoint records."""
    same = probability(rA, rB)
    both = probability(rA, np.ones_like(rA)) * probability(rB, np.ones_like(rB))
    recorded = same if e == 1 else both - same
    on_I, on_P = exchange_coefficients(int(np.size(rA)))[e]
    assert np.isclose(recorded, on_P * same + on_I * both)
    return recorded


def same_or_different(n_, e):
    """Equal or unequal labels on two independent uniform endpoint records."""
    rho_ = normalized(np.ones(n_))
    return trace_Pi(rho_, rho_, e)


def pair_state_of(S):
    """(gamma_S x I) Omega for the ordered edges S"""
    r = Omega.copy()
    for t in reversed(S):
        r = np.kron(gamma[t], I_n) @ r
    return r


JOINT_SOLVER = dict(method="trf", max_nfev=2000)     # least squares in a trust region; a start that has not reached the
                                                     # solution after 2000 evaluations is left (those that reach it need about 100)

UNKNOWNS = ["M, the transitions that do not start from an own arc",
            "N = 1 / sum_t psi(Omega, t)",
            "f, the probability that two walks from the ten vertices at distance two coincide after one step",
            "nu = f / N",
            "x - N, the offset of the position x of the fifth edge",
            "H",
            "N-cal, the repeated returns",
            "Z = 1 + M + N-cal, the norm between two recurrences of a transition",
            "1/(1 - delta)",
            "W",
            "5 M_k / M",
            "the mean logarithm per step",
            "ell",
            "s / [6 (1 - s)], the repeated signed returns per own arc"]
SYMBOLS = ["M", "N", "f", "nu", "x - N", "H", "N-cal", "Z", "1/(1 - delta)", "W", "5 M_k/M",
           "mean log per step", "ell", "s/[6(1 - s)]"]


def two_systems(h, k, c_root, tried=8, first_only=False):
    """two systems: the arc (Omega, h) with the preceding edge k; the frame of the second differs from that of the first
    by a transformation from the set R_d of the sector d.  A1 and A2 return the structures (sets of transitions,
    operators, signs); every number, the four couplings among them, is an unknown of one system of 75 equations,
    solved jointly by least squares from random starts"""
    C = [t for t in range(n_obs) if t not in (h, k)]
    # ---- the own arcs: those that the relabellings exchanging two arcs into Omega, and the two ends of h, do not
    #      distinguish from (Omega, h) (A2: the invariant vectors; the one that contains the arc (Omega, h))
    v_h = neighbour[(v_Omega, h)][0]
    own_relabellings = []
    for s_, t_ in itertools.combinations(range(n_obs), 2):
        Pm = np.eye(n_arcs); a_, b_ = arc(v_Omega, s_), arc(v_Omega, t_)
        Pm[[a_, b_]] = Pm[[b_, a_]]; own_relabellings.append(Pm)
    Pm = np.eye(n_arcs); a_, b_ = arc(v_Omega, h), arc(v_h, h)
    Pm[[a_, b_]] = Pm[[b_, a_]]; own_relabellings.append(Pm)
    invariant_vectors = solve(list(np.eye(n_arcs)), [A2([lambda F, g=g: g @ F for g in own_relabellings])])
    Vn = np.array(invariant_vectors).T
    e_sys = np.zeros(n_arcs); e_sys[arc(v_Omega, h)] = 1.0
    own = set(int(a_) for a_ in np.nonzero(np.abs(Vn @ np.linalg.lstsq(Vn, e_sys, rcond=None)[0]) > 1e-9)[0])
    own_by_definition = set(arc(x, t) for x in range(n_vertices) for t in range(n_obs) if x == v_Omega or (t == h and x == v_h))
    from_own = np.array([1.0 if a in own else 0.0 for (a, b) in transitions])
    rho = A1_remove(rho_all, from_own)                                     # the transitions that do not start from an own arc
    at_Omega = np.array([1.0 if vertex_of(a) == v_Omega else 0.0 for a in range(n_arcs)])
    # ---- the mode mixings that preserve the split {h, k} | C and leave h unchanged; their centre: the charge Q
    P_hk = np.zeros((n_obs, n_obs), dtype=complex); P_hk[h, h] = P_hk[k, k] = 1.0
    P_C = np.eye(n_obs) - P_hk
    keep_h = solve(complex_matrix_basis(n_obs), [A2([lambda T: -T.conj().T, lambda T: P_hk @ T @ P_hk + P_C @ T @ P_C]),
                                                 A1([matrix_unit(n_obs, a, h) for a in range(n_obs)])])
    centre = solve(keep_h, [A2([lambda c_, b=b: c_ + (c_ @ b - b @ c_) for b in keep_h]), A1([np.eye(n_obs)])])
    q = np.diag(centre[0]).imag
    q = q / q[k]
    Q_vertex = occupation @ q
    CALLS["A2"] += 1
    Q_reversed = np.array([1.0 if abs(Q_vertex[vertex_of(b)] + Q_vertex[vertex_of(a)]) < 1e-9 else 0.0 for (a, b) in transitions])
    # ---- one event or two: the sign of (gamma_D x I) Omega under the exchange of the two parties, D the marked edges
    CALLS["A2"] += 1
    D_edges = [(), (h,), (h, k), (h, k, C[0])]
    e = [int(round(np.real(np.vdot(pair_state_of(S), P_swap @ pair_state_of(S)) / np.vdot(pair_state_of(S), pair_state_of(S)))))
         for S in D_edges]
    e_three = {int(round(np.real(np.vdot(pair_state_of((h, k, c_)), P_swap @ pair_state_of((h, k, c_)))
                                 / np.vdot(pair_state_of((h, k, c_)), pair_state_of((h, k, c_)))))) for c_ in C}
    assert e_three == {e[3]}                                               # the same with each edge of C
    c2_power = [int(round(((c_root ** d) ** 2).real)) for d in range(4)]  # (c^2)^d
    exponent = lambda meet: (3 + c2_power[meet]) / 4                      # g_d = pi_d for an even number of marked edges met, pi_d^(1/2) for an odd
    s_power = lambda e_: (3 - e_) / 2                                      # s_d once for one event, twice for two
    # ---- the ten vertices at distance two from Omega (the value of L on (gamma_h gamma_k x I) Omega); one step from them
    L_two = np.real(np.vdot(pair_state_of(D_edges[2]), L @ pair_state_of(D_edges[2])))
    at_ten = np.array([1.0 if abs(L_value[vertex_of(a)] - L_two) < 1e-9 else 0.0 for a in range(n_arcs)])
    start = normalized(psi_dual * at_ten)
    after = (U @ start) * at_ten
    ten = sorted(set(vertex_of(a) for a in range(n_arcs) if at_ten[a]))
    w_ten = np.array([probability(after, np.array([1.0 if vertex_of(a) == x else 0.0 for a in range(n_arcs)])) for x in ten])
    # ---- the positions 0, 1, 2, 3 of four edges at Omega: the phases of c^d, d = 0 to 3, in units of the first nonzero one
    phases = sorted((np.angle(c_root ** d) / (2 * np.pi)) % 1 for d in range(len(D_edges)))
    positions = [t_ / phases[1] for t_ in phases]
    # ---- first returns to Omega: G(z) = v^T (I - z U)^-1 v for the uniform v on the five arcs into Omega, F = 1 - 1/G
    v_O = at_Omega / np.sqrt(probability(at_Omega, at_Omega))
    G_return = lambda z, Um: v_O @ stationary(z * Um, source=v_O)
    first_return = lambda z, Um: 1 - 1 / G_return(z, Um)
    origin = np.flatnonzero(at_Omega)
    outside = np.flatnonzero(1 - at_Omega)
    labels = np.arange(n_obs)
    first_lines = edge_of(outside)[:, None] == labels
    different_lines = edge_of(origin)[:, None] != labels
    interior_identity = np.eye(len(outside))

    def labelled_kernel(transfer):
        # Average over the incoming arc at Omega; preserve the first departure line as a column.
        start = transfer[np.ix_(outside, origin)].mean(axis=1)[:, None] * first_lines
        interior = transfer[np.ix_(outside, outside)]
        finish = transfer[np.ix_(origin, outside)]
        return start, interior, finish

    unsigned_kernel, signed_kernel = labelled_kernel(U), labelled_kernel(U_signed)

    def repeatable_return(z, kernel):
        start, interior, finish = kernel
        entries = finish @ np.linalg.solve(interior_identity - z * interior, start)
        return z ** 2 * entries[different_lines].sum()
    others = [n_ for n_ in range(n_transitions) if not from_own[n_]]
    one = np.zeros(n_transitions); one[others[0]] = 1.0                   # one particular transition
    every_transition = np.ones(n_transitions)
    along = [np.array([1.0 if edge_of(b) == j else 0.0 for (a, b) in transitions]) for j in range(n_obs)]
    along_h = np.array([1.0 if (edge_of(b) == h and a not in own) else 0.0 for (a, b) in transitions])
    # ---- R_3, the eight mixings within C: the real matrices that commute with their adjoint action are multiples of I
    su3 = solve(keep_h, [A1([matrix_unit(n_obs, a, k) for a in range(n_obs)] + [np.eye(n_obs)])])
    vecs = np.array([g.reshape(-1) for g in su3]).T
    ads = [np.array([np.linalg.lstsq(vecs, (Xg @ Y - Y @ Xg).reshape(-1), rcond=None)[0].real for Y in su3]).T for Xg in su3]
    n_R3 = len(su3)
    commutant = solve([matrix_unit(n_R3, a, b).real for a in range(n_R3) for b in range(n_R3)],
                      [A2([lambda Mx, A=A: Mx + (A @ Mx - Mx @ A) for A in ads])])
    w_eight = np.diag(abs(Xi3[0, 0]) / n_R3 * (commutant[0] / commutant[0][0, 0]))    # the amplitude 1/3 over the eight
    # ---- the sets R_d of the four sectors
    anti = lambda T: -T.conj().T
    split = lambda T: P_hk @ T @ P_hk + P_C @ T @ P_C
    twelve = solve(complex_matrix_basis(n_obs), [A2([anti, split]), A1([np.eye(n_obs)])])   # the mixings that preserve the split
    leave_h = solve(twelve, [A1([matrix_unit(n_obs, a, h) for a in range(n_obs)])])         # those that leave h unchanged
    move_h = solve(twelve, [A1(leave_h)])                                                   # the three that change h: R_1
    leave_hk = solve(leave_h, [A1([matrix_unit(n_obs, a, k) for a in range(n_obs)])])       # the eight within C: R_3
    move_k = solve(leave_h, [A1(leave_hk)])                                                 # the charge Q: R_2
    rotations = solve(complex_matrix_basis(n_obs), [A2([anti, lambda T: T.conj()])])        # the ten rotations of the five: R_0
    R_d = [rotations, move_h, move_k, leave_hk]
    hv, kv = np.eye(n_obs)[:, h], np.eye(n_obs)[:, k]
    amplitude = {m_: abs(XI[m_][0, 0]) for m_ in XI}                       # a = |(Xi_n')_tt| for n' equivalent edges
    amplitude[1] = 1.0                                                     # n' = 1: entered as 1 (no table is solved for one edge)
    n_options = sorted({1, len(ten), len(leave_hk), len(list(itertools.combinations(C, 2))),
                        len(solve(rotations, [A1([matrix_unit(n_obs, a, h) for a in range(n_obs)])]))})

    def sector(d):
        """what A1 and A2 return for the sector d: sets and signs, no number"""
        T_ = R_d[d]
        # A1: a transformation that leaves an edge unchanged changes no probability on a
        # transition along that edge (h; k; the edges of C only as a set)
        CALLS["A1"] += 1
        split_kept = all(np.linalg.norm(P_hk @ X @ P_C) + np.linalg.norm(P_C @ X @ P_hk) < 1e-9 for X in T_)
        invariant = ([h] if all(np.linalg.norm(X @ hv) < 1e-9 for X in T_) else []) \
            + ([k] if all(np.linalg.norm(X @ kv) < 1e-9 for X in T_) else []) \
            + (list(C) if split_kept and all(abs(np.trace(P_C @ X)) < 1e-9 for X in T_) else [])
        F_invariant = np.array([1.0 if edge_of(b) in invariant else 0.0 for (a, b) in transitions])
        e_ = e[d]
        D_ = [[], [h], [h, k], list(C)][d]                                  # the marked edges of the sector
        h_marked = hv if h in D_ else 0 * hv
        acts_on_h = bool(any(np.linalg.norm(X @ h_marked) > 1e-9 for X in T_))   # R_d acts on the marked edge h
        # the marked edges on which the two systems meet: the span of D under R_d
        span_ = np.eye(n_obs, dtype=complex)[:, D_]
        while span_.shape[1]:
            grown = np.concatenate([span_] + [X @ span_ for X in T_], axis=1)
            u_g, s_g, _ = np.linalg.svd(grown, full_matrices=False)
            r_g = int((s_g > 1e-9).sum())
            if r_g == span_.shape[1]:
                break
            span_ = u_g[:, :r_g]
        meet = span_.shape[1]
        on_each = [float(sum(X.conj().T @ X for X in T_)[c_, c_].real) for c_ in C]
        return dict(d=d, size=len(T_), invariant=len(invariant), F_invariant=F_invariant, every=bool(len(invariant) == n_obs),
                    e=e_, acts_on_h=acts_on_h, meet=meet, agrees=bool((len(invariant) > 0) == (e_ == 1)),
                    on_C=float(np.mean(on_each)), on_C_equal=bool(max(on_each) - min(on_each) < 1e-12))

    sectors = [sector(d) for d in range(4)]
    one_event = [d for d in range(4) if sectors[d]["e"] == 1]              # the sectors with one event
    pairs = [(m_, n_) for m_ in sorted(amplitude) for n_ in n_options]     # the 25 pairs (n', n)
    n_pairs = len(pairs)

    # ---- the joint system: 14 scalar unknowns, the four log g_d, a weight on each pair in each sector with one event
    n_scalar = len(UNKNOWNS)
    i_offset, i_ell = 4, 12
    c3 = c_root ** 3
    kept_ = {}

    def on_the_return(H_):
        """N-cal and sqrt(H) F'(sqrt(H)) for a value of H (kept for a value already asked)"""
        key = float(H_)
        if key not in kept_:
            zh_ = c_root * np.sqrt(abs(key))

            def word_power(j):
                z = (zh_ * u) ** j / u
                if j == 1:
                    return -first_return(z, U_signed)
                if j % 2:
                    return -repeatable_return(z, signed_kernel)
                return repeatable_return(z, unsigned_kernel)

            tot = 0j
            for j in range(1, 40):
                term = A2_repeated(word_power, j)
                tot += term
                if abs(term) < 1e-18:
                    break
            zs = np.sqrt(abs(key))
            pR = stationary(zs * U, source=v_O)
            pL = stationary(zs * U.T, source=v_O)
            kept_[key] = (tot.real, (zs * (pL @ U @ pR) / (v_O @ pR) ** 2).real)
        return kept_[key]

    def signed_return():
        """s = -Phi(c^3), the signed first-return weight at u_3"""
        if "s" not in kept_:
            kept_["s"] = -first_return(c3, U_signed).real
        return kept_["s"]

    coef = {}

    def coefficients():
        """the coefficients of the equations, computed from the solution for one system once, at the first call"""
        if not coef:
            coef["M"] = probability(every_transition, 1 - from_own)
            coef["psi at Omega"] = probability(psi_dual, at_Omega)
            coef["f"] = trace_Pi(w_ten, w_ten, 1)
            coef["along s, all"] = [probability(rho_all, along[j]) for j in range(n_obs) if j != h]
            coef["along s, M"] = [probability(rho, along[j]) for j in range(n_obs) if j != h]
            coef["s"] = signed_return()
            coef["a2/n"] = np.array([amplitude[m_] ** 2 * same_or_different(n_, 1) for (m_, n_) in pairs])
            coef["invariant"] = [probability(rho, l_["F_invariant"]) for l_ in sectors]
            coef["one transition"] = probability(rho, one)
            coef["every transition"] = probability(rho, every_transition)
            coef["n'=1, different of ten"] = amplitude[1] ** 2 * same_or_different(len(ten), -1)
            coef["one state"] = same_or_different(1, 1) + same_or_different(1, -1)
            coef["along h by Q"] = probability(rho, Q_reversed)
            coef["eight"] = trace_Pi(w_eight, w_eight, e[3])
        return coef

    def residual(y):
        M_, N_, f_, nu_, x_off_, H_, Ncal_, Z_, b_, W_, eta_, vbar_, ell_, o_ = y[:n_scalar]
        log_g = y[n_scalar:n_scalar + 4]
        w_ = y[n_scalar + 4:].reshape(len(one_event), n_pairs)
        a_ = coefficients()
        out = [M_ - a_["M"],                                                           # E1
               N_ * a_["psi at Omega"] - 1.0,                                          # E2
               f_ - a_["f"],                                                           # E3
               nu_ * N_ - f_]                                                          # E4
        sep = np.array(sorted(abs(a - b) for a, b in itertools.combinations(positions + [float(x_off_) + N_], 2)))
        out.append(np.mean(sep) - N_ / 2)                                              # E5
        wg = lambda pS: normalized(np.ones(len(sep)) / len(sep) * np.exp(-pS * nu_ * u * sep))
        out.append(H_ - probability(np.sqrt(wg(c2_power[2])), np.sqrt(wg(c2_power[1]))) ** len(C))   # E6
        again_, step_ = on_the_return(H_)
        out += [Ncal_ - again_,                                                        # E7
                Z_ - (1 + M_ + Ncal_),                                                 # E8
                b_ * (Z_ - nu_ * H_) - Z_,                                             # E9
                W_ * N_ - step_]                                                       # E10
        out += [eta_ * all_ - rest_ for all_, rest_ in zip(a_["along s, all"], a_["along s, M"])]   # E11 to E14
        out.append(vbar_ - probability(rho_all, np.log(Xi5[0, 1]) + along_h * np.log(abs(eta_) + 1e-300)))   # E15
        out.append(ell_ - len(C) * N_ * vbar_)                                         # E16
        s_ = a_["s"]
        out.append(o_ * (n_obs - (c3 * c3).real) * (1 - s_) - s_)                      # E17
        for i_d, d in enumerate(one_event):                                            # E18 to E69
            side = o_ if sectors[d]["every"] else f_
            out.append(np.sum(w_[i_d]) - 1)
            out += list((a_["a2/n"] - side) * w_[i_d])
        a2n_of = {}
        for d in range(4):                                                             # E70 to E73
            l_ = sectors[d]
            if d in one_event:
                a2n_of[d] = float(np.dot(w_[one_event.index(d)], a_["a2/n"]))
                log_s = np.log(a_["invariant"][d])
                log_a2n = np.log(abs(a2n_of[d]) + 1e-300)
                log_c = 0.0 if l_["every"] else np.log(abs(b_) + 1e-300)
            elif l_["acts_on_h"]:
                log_s = np.log(a_["one transition"])
                log_a2n = np.log(a_["n'=1, different of ten"])
                log_c = np.log(abs(W_) + 1e-300)
            else:
                log_s = np.log(a_["every transition"])
                log_a2n = 2 * ell_ + np.log(a_["one state"])
                log_c = 0.0
            out.append(log_g[d] / exponent(l_["meet"]) - (s_power(l_["e"]) * log_s + log_a2n + log_c))
        out.append(a_["invariant"][2] - a_["along h by Q"])                           # E74
        out.append(a2n_of[3] - a_["eight"])                                            # E75
        return np.array(out, dtype=float)

    n_unknown = n_scalar + 4 + len(one_event) * n_pairs
    saved_calls = dict(CALLS)
    best, reached, n_run, per_start = None, [], 0, []
    for seed in range(tried):
        n_run += 1
        rg = np.random.default_rng(100 + seed)
        y0 = np.concatenate([rg.uniform(0.05, 1.5, n_scalar), -rg.uniform(0.5, 20, 4), rg.uniform(0, 1, len(one_event) * n_pairs)])
        y0[i_offset] = rg.uniform(-5, 25)                                              # where the offset of x is looked for
        y0[i_ell] = -rg.uniform(1, 60)
        sol = least_squares(residual, y0, xtol=1e-15, ftol=1e-15, gtol=1e-15, **JOINT_SOLVER)
        worst_r = float(np.max(np.abs(sol.fun)))
        per_start.append((seed + 1, worst_r, int(sol.nfev)))
        if not first_only:
            progress("start %d of %d: largest residual %.1e after %d evaluations" % (seed + 1, tried, worst_r, sol.nfev))
        if worst_r < 1e-9:
            reached.append((seed + 1, sol.x, sol.jac))
        if best is None or (worst_r < best[0] and best[0] >= 1e-9):                    # the first start that reaches the solution is shown
            best = (worst_r, sol.x, seed + 1)
        if first_only and reached:
            break
    CALLS.clear(); CALLS.update(saved_calls); CALLS["A2"] += 1                         # the joint solve counts as one call
    worst_r, ys, n_start = best
    n_eq = len(residual(ys))
    # the starts that reach the solution return the same values (all but the offset of x); the Jacobian has full rank there
    agree_ = float(max(np.max(np.abs(np.delete(x_ - ys, i_offset) / np.maximum(1.0, np.abs(np.delete(ys, i_offset)))))
                       for _, x_, _ in reached)) if reached else float("nan")
    offsets = sorted({round(float(x_[i_offset]), 6) for _, x_, _ in reached})
    if reached:
        Jc = reached[0][2]
        Jc = Jc / np.maximum(1e-300, np.linalg.norm(Jc, axis=0))                       # each unknown in its own scale
        sv_ = np.linalg.svd(Jc, compute_uv=False)
        rank_ = int(np.linalg.matrix_rank(reached[0][2]))
    else:
        sv_, rank_ = np.array([1.0, 0.0]), 0
    log_g = ys[n_scalar:n_scalar + 4]
    w_ = ys[n_scalar + 4:].reshape(len(one_event), n_pairs)
    kept_pairs = []
    for i_d, d in enumerate(one_event):
        alive = [pairs[i_c] for i_c in range(n_pairs) if abs(w_[i_d, i_c]) > 1e-6]
        kept_pairs.append((d, alive, float(np.max(w_[i_d]))))
    for d in range(4):                                                                 # n' and n in each sector
        if d in one_event:
            al_ = kept_pairs[one_event.index(d)][1]
            sectors[d]["n'"], sectors[d]["n"] = (al_[0] if len(al_) == 1 else (0, 0))
        elif sectors[d]["acts_on_h"]:
            sectors[d]["n'"], sectors[d]["n"] = 1, len(ten)
        else:
            sectors[d]["n'"], sectors[d]["n"] = n_obs, 1
    g_ = [float(np.exp(v_)) for v_ in log_g]
    sectors_hold = bool(all(l_["agrees"] for l_ in sectors) and sectors[3]["on_C_equal"])
    J_ = dict(holds=bool(worst_r < 1e-9 and reached and agree_ < 1e-6 and rank_ == n_unknown
                         and all(len(al) == 1 for _, al, _ in kept_pairs)),
              n_unknown=n_unknown, n_eq=n_eq, residual=worst_r, start=n_start, kept_pairs=kept_pairs, n_pairs=n_pairs,
              reached=[r_[0] for r_ in reached], tried=n_run, per_start=per_start,
              agree=agree_, offsets=offsets, rank=rank_, least_sv=float(sv_[-1] / sv_[0]), y=ys)
    return dict(g3=g_[3], inv_g2=1 / g_[2], g1=g_[1], g0=g_[0], sectors=sectors, sectors_hold=sectors_hold, joint=J_,
                n_own=len(own), q=q, e=e, own_returned=bool(own == own_by_definition), n_ten=len(ten), w_ten=w_ten,
                same_values=bool(reached and agree_ < 1e-6), n_R3=n_R3, n_commutant=len(commutant),
                n_keep_h=len(keep_h), n_centre=len(centre), n_twelve=len(twelve), n_options=n_options, pairs=pairs)


progress("part 2: the joint system for h = gamma_1, k = gamma_2, c = %+.0f i" % c_frame.imag)
R = two_systems(0, 1, complex(c_roots[0][0]))

# the logarithm of the least zero of det(I - uB) moves by the mean over the transitions: the entries of a random set T
# of transitions are multiplied by exp(j); -d(log u)/dj equals the fraction of the stationary transitions in T
rng_sets = np.random.default_rng(11)
worst_shift = 0.0
for trial in range(5):
    FT = (rng_sets.random(n_transitions) < rng_sets.uniform(0.1, 0.6)).astype(float)
    direct = probability(rho_all, FT)
    j_ = 1e-6
    Bj = B.copy()
    for n_, (a_, b_) in enumerate(transitions):
        if FT[n_]:
            Bj[b_, a_] *= np.exp(j_)
    exj = stationary(Bj)
    through = -(np.log(exj[0][0].real) - np.log(u)) / j_
    worst_shift = max(worst_shift, abs(through - direct))
log_zero_moves_by_mean = bool(worst_shift < 1e-5)

# the labels: every edge as h, every other edge as k, either sign of c, each solved anew from the first start
progress("part 2: the forty choices of h, k and the sign of c")
keys = ("g3", "inv_g2", "g1", "g0")
worst_choice, n_choices = 0.0, 0
for hh in range(n_obs):
    for kk in range(n_obs):
        if kk == hh:
            continue
        for cf in c_roots:
            Rc = two_systems(hh, kk, complex(cf[0]), first_only=True)
            worst_choice = max(worst_choice, max(abs(Rc[key] / R[key] - 1) for key in keys))
            n_choices += 1
labels_free = bool(worst_choice < 1e-9)

EQUATIONS = [
    "E1        M = the number of transitions that do not start from an own arc (A1 removes the own arcs)",
    "E2        N psi(Omega) = 1, psi(Omega) = sum_t psi(Omega, t)",
    "E3        f = Tr(Pi_+ w x w), w the probabilities on the ten vertices at distance two after one step from their 50 arcs",
    "E4        nu N = f",
    "E5        (1/10) sum_tau tau = N/2, tau the ten separations of the positions 0, 1, 2, 3, x (counted in steps)",
    "E6        H = [sum_tau (p+_tau p-_tau)^(1/2)]^|C|, p+-_tau proportional to exp(-+ nu tau/4)",
    "E7        N-cal = -Phi(z_1) + sum_(even j >= 2) F_join(z_j) - sum_(odd j >= 3) Phi_join(z_j); "
    "join means unequal first and last lines, z_j = 4 (c sqrt(H)/4)^j, cutoff |term| < 1e-18",
    "E8        Z = 1 + M + N-cal",
    "E9        [1/(1 - delta)] (Z - nu H) = Z",
    "E10       W N = sqrt(H) F'(sqrt(H))",
    "E11-E14   (5 M_k/M) (fraction of the 320 transitions along s) = (fraction of the M transitions along s), s != h",
    "E15       mean log per step = (1/320) sum over the 320 transitions of [log Xi_st + log(5 M_k/M) on the M_h along h]",
    "E16       ell = |C| N (mean log per step)",
    "E17       [s/(6(1 - s))] (5 - Re c^6) (1 - s) = s,  s = -Phi(c^3)",
    "E18-E43   at d = 2: sum of the 25 weights = 1;  (a^2/n - f) w(n', n) = 0 for each pair",
    "E44-E69   at d = 3: sum of the 25 weights = 1;  (a^2/n - s/[6(1 - s)]) w(n', n) = 0 for each pair",
    "E70       log g_0 = 2 log s_0 + 2 ell + log Tr(Pi_+ + Pi_-) at n = 1;  s_0 = 1 (every transition)",
    "E71       log g_1 = 2 log(1/M) + log Tr(Pi_- T x T) at n' = 1, n = 10 + log W",
    "E72       log g_2 = log(M_h/M) + log(sum w(n', n) a^2/n) + log(1/(1 - delta))",
    "E73       2 log g_3 = log s_3 + log(sum w(n', n) a^2/n);  g_3 is the coherent octet amplitude; s_3 = 1",
    "E74       M_h/M = the fraction of the M transitions with Q(S) + Q(S') = 0",
    "E75       sum w(n', n) a^2/n at d = 3 = Tr(E_same t x t), t = (1/3)/8 on each of the eight elements of R_3"]

say("")
say("PART 2: TWO SYSTEMS (statements (i) to (iii); equations (24), (28), (29); Table 2)")
say("Structures returned by A1 and A2 (h = gamma_1, k = gamma_2, c = %+.0f i)" % c_frame.imag)
check(R["own_returned"] and R["n_own"] == 6,
      "own arcs: the relabellings that exchange two arcs into Omega, or the two ends of h, do not distinguish from"
      " (Omega, h) %d arcs (A2): the five arcs into Omega and the arc at the other end of h" % R["n_own"])
check(bool(EXCHANGE) and all((v_[1], v_[-1]) == (((0.0, 1.0), (1.0, -1.0)) if n_ > 1 else ((1.0, 0.0), (0.0, 0.0)))
                             for n_, v_ in EXCHANGE.items()),
      "For n = %s the invariant witnesses belong to span(I,P). On recorded product labels their diagonals"
      " agree with the positive effects E_same = sum_j |jj><jj| and I-E_same used in the fit."
      % ", ".join(str(n_) for n_ in sorted(EXCHANGE)))
check(R["n_centre"] == 1,
      "the charge Q: the %d mode mixings that preserve the split {h, k} | C and leave h unchanged have a centre with"
      " no part along I of dimension %d; with q_k = 1, q = (%s) on the modes h, k and C"
      % (R["n_keep_h"], R["n_centre"], ", ".join("%+.4f" % (q_ + 0.0) for q_ in np.round(R["q"], 9))))
S_ = R["sectors"]
casimir = Fraction(S_[3]["on_C"] / 2).limit_denominator(1000)
check(R["n_commutant"] == 1 and S_[3]["on_C_equal"],
      "R_3, the %d mixings within C: the real matrices that commute with their adjoint action are the multiples of I"
      " (the %d are equivalent); the sum over R_3 of X^+ X is %.12f on each edge of C, twice %d/%d, the quadratic"
      " Casimir invariant of the triplet" % (R["n_R3"], R["n_R3"], S_[3]["on_C"], casimir.numerator, casimir.denominator))
say("     the sets R_d (d = 0, 1, 2, 3): %s transformations; edges that they leave unchanged: %s"
    % (", ".join(str(l_["size"]) for l_ in S_), ", ".join(str(l_["invariant"]) for l_ in S_)))
check(all(l_["agrees"] for l_ in S_),
      "(i), (ii) the sign of (gamma_D x I) Omega under the exchange of the two parties, d = 0, 1, 2, 3: %s; one event"
      " (+1) exactly in the sectors whose R_d leaves an edge unchanged, two events (-1) in the"
      " others" % ", ".join("%+d" % l_["e"] for l_ in S_))
say("     R_d acts on the marked edge h (the contact at d = 1): %s;  marked edges on which the two systems meet: %s"
    % (", ".join("yes" if l_["acts_on_h"] else "no" for l_ in S_), ", ".join(str(l_["meet"]) for l_ in S_)))
J = R["joint"]
say("The joint system (Methods, 'Numerical solution of the constraints')")
say("     unknowns 1 to 14:   " + ";  ".join(SYMBOLS))
say("     unknowns 15 to 18:  log g_0, log g_1, log g_2, log g_3")
say("     unknowns 19 to %d:  a weight w(n', n) on each of the %d pairs, n' = 1 to 5 and n = %s, at d = 2 and at d = 3"
    % (J["n_unknown"], J["n_pairs"], ", ".join(str(n_) for n_ in R["n_options"])))
for eq_ in EQUATIONS:
    say("     " + eq_)
for (st_, r_, nf_) in J["per_start"]:
    say("     start %d: largest residual %.1e after %d evaluations" % (st_, r_, nf_))
check(J["holds"],
      "%d unknowns and %d equations solved jointly by least squares from %d random starts: largest residual %.1e"
      " (start %d); the starts %s reach the solution (largest component difference scaled by max(1, |y_i|): %.0e); x - N = %s at"
      " each; the Jacobian there has rank %d, the number of unknowns (least singular value %.0e of the largest, each"
      " unknown in its own scale)"
      % (J["n_unknown"], J["n_eq"], J["tried"], J["residual"], J["start"], ", ".join(str(r_) for r_ in J["reached"]),
         J["agree"], " or ".join("%.6g" % c_ for c_ in J["offsets"]), J["rank"], J["least_sv"]))
y_ = J["y"]
say("     the solution:  " + ";  ".join("%s = %.12g" % (SYMBOLS[i_], y_[i_]) for i_ in range(0, 5))
    + ";  x = %.12g" % (y_[1] + y_[4]))
say("                    " + ";  ".join("%s = %.12g" % (SYMBOLS[i_], y_[i_]) for i_ in range(5, 10)))
say("                    " + ";  ".join("%s = %.12g" % (SYMBOLS[i_], y_[i_]) for i_ in range(10, 14)))
check(all(len(al) == 1 for _, al, _ in J["kept_pairs"]),
      "(iii) the pairs (n', n) that keep their weight: %s; one pair in each of the two sectors with one event"
      % ";  ".join("d = %d: %s" % (d_, ", ".join("(%d, %d)" % c_ for c_ in al_)) for d_, al_, _ in J["kept_pairs"]))
say("     n' in the sectors d = 0, 1, 2, 3: %s;  n: %s  (for d = 0 and d = 1 set by the form of E70 and E71)"
    % (", ".join(str(l_["n'"]) for l_ in S_), ", ".join(str(l_["n"]) for l_ in S_)))
say("The four calculated response coefficients (Methods M9 and M10)")
say("     d = 3:  normalized coherent octet return, Casimir %d/%d: g_3   = %.15f" % (casimir.numerator, casimir.denominator, R["g3"]))
say("     d = 2:  V = g_2 Q_1 Q_2 hbar c/r               1/g_2 = %.12f" % R["inv_g2"])
say("     d = 1:  contact, strength g_1 (hbar c)^3/E^2   g_1   = %.11e" % R["g1"])
say("     d = 0:  V = -g_0 (hbar c/E^2) m_1 m_2 c^4/r    g_0   = %.11e" % R["g0"])
say("     (g_1 and g_0 are pure numbers that multiply E^-2, with E the rest energy of the system)")
check(log_zero_moves_by_mean,
      "the logarithm of the least zero of det(I - uB) moves by the mean over the transitions: with the entries of a"
      " random set T of transitions multiplied by exp(j), -d(log u)/dj is the fraction of the stationary transitions"
      " in T (five random sets; largest difference %.0e)" % worst_shift)
check(labels_free and n_choices == 40,
      "labels (Table 1, row 9): solved anew for each of the %d choices of h, of k and of the sign of c, the system"
      " returns the same four couplings (largest relative difference %.0e)" % (n_choices, worst_choice))
write_log()

# ================================================================================================ PART 3: THE INDEPENDENT TEST
# Six quantities, each through the walk of one system and directly at a vertex, on the graphs of the even subsets of m
# edge labels (m = 3, 5, 7, 9), computed by the same functions as above.
def clifford_generators(m):
    """m anticommuting Hermitian matrices of square I (they give the signs of the edges of the graph with m edges per vertex)"""
    k = (m - 1) // 2
    Xp = np.array([[0, 1], [1, 0]], dtype=complex); Yp = np.array([[0, -1j], [1j, 0]]); Zp = np.diag([1.0 + 0j, -1.0])
    I2 = np.eye(2, dtype=complex)

    def kr(ms):
        out = np.array([[1.0 + 0j]])
        for a_ in ms:
            out = np.kron(out, a_)
        return out
    g = []
    for j in range(k):
        g.append(kr([Zp] * j + [Xp] + [I2] * (k - j - 1)))
        g.append(kr([Zp] * j + [Yp] + [I2] * (k - j - 1)))
    g.append(kr([Zp] * k))
    return g


def scattering_matrix(n):
    """Xi_n as in step_table(n, 'amplitude'), with more starts"""
    swaps = [np.eye(n)[list(p_)] for p_ in itertools.permutations(range(n)) if sum(i != j for i, j in enumerate(p_)) == 2] \
        if n <= 5 else [np.eye(n)[[b_ if i == a_ else a_ if i == b_ else i for i in range(n)]] for a_ in range(n) for b_ in range(a_ + 1, n)]
    tables = [matrix_unit(n, a_, b_).real for a_ in range(n) for b_ in range(n)]
    symmetric = A2([lambda X, g=g: g @ X @ g.T for g in swaps])
    parts = [matrix_unit(n, a_, b_).real for a_ in range(n) for b_ in range(n) if a_ != b_] \
        + [(matrix_unit(n, a_, a_) - matrix_unit(n, a_ + 1, a_ + 1)).real for a_ in range(n - 1)]
    for D in solve(tables, [symmetric, A1(parts, squared=True)], on_sphere=float(n), starts=48):
        X = (lambda ex_: (ex_[0][0].real if ex_ else 1.0))(stationary(D)) * D
        if abs(X[0, 1]) > 1e-9:
            return X
    raise ValueError("no scattering matrix among %d edges that passes amplitude" % n)


def independent_test(m):
    full = (1 << m) - 1
    vertices_m = [x for x in range(1 << m) if bin(x).count("1") % 2 == 0]
    idx = dict((x, i) for i, x in enumerate(vertices_m))
    g = clifford_generators(m); dim = g[0].shape[0]
    G = {}
    for x in vertices_m:
        out = np.eye(dim, dtype=complex)
        for t in range(m):
            if (x >> t) & 1:
                out = out @ g[t]
        G[x] = out
    to = {(x, s): x ^ (full ^ (1 << s)) for x in vertices_m for s in range(m)}      # along the edge s: S -> S ^ complement(s)
    sign = {(x, s): np.trace(G[to[(x, s)]].conj().T @ g[s] @ G[x]) / dim for x in vertices_m for s in range(m)}
    nv = len(vertices_m); na = nv * m
    arc_m = lambda x, t: idx[x] * m + t
    Bm = np.zeros((na, na)); Bsm = np.zeros((na, na), dtype=complex); Am = np.zeros((nv, nv))
    for x in vertices_m:
        for s in range(m):
            y = to[(x, s)]
            Am[idx[y], idx[x]] = 1.0
            for t in range(m):
                if s != t:
                    Bm[arc_m(y, s), arc_m(x, t)] = 1.0
                    Bsm[arc_m(y, s), arc_m(x, t)] = sign[(x, s)]
    at0 = np.array([vertices_m[f_ // m] == 0 for f_ in range(na)])

    def first_return_m(z, signed):
        """the first return to the vertex 0 (with a source, as in the stationarity condition) and its derivative in z"""
        Wm = (Bsm if signed else Bm.astype(complex)) / (m - 1)
        v1 = np.zeros(na, dtype=complex)
        for s in range(m):
            v1[arc_m(to[(0, s)], s)] = (sign[(0, s)] if signed else 1.0) / m
        out_ = ~at0
        Q = Wm[np.ix_(out_, out_)]; a_ = Wm[np.ix_(at0, out_)].sum(axis=0)
        phi = stationary(z * Q, source=v1[out_])
        dphi = stationary(z * Q, source=Q @ phi)
        return z * z * (a_ @ phi), 2 * z * (a_ @ phi) + z * z * (a_ @ dphi)

    # through the walk of one system
    roots_m = sorted(set(np.round(np.linalg.eigvalsh(Am), 9)), reverse=True)
    u2 = -1.0 / (m - 1)                                                     # the weight at which the two parties are exchanged
    kq = [1 + (m - 1) * u2 * u2 - a_ * u2 for a_ in roots_m]
    F1, dF1 = first_return_m(1.0, False)
    P1, _ = first_return_m(1.0, True)
    two = np.array([bin(x).count("1") == 2 for x in vertices_m])
    f2 = np.array([two[f_ // m] for f_ in range(na)])
    out_all = float(Bm[:, f2].sum())
    arrive = np.array([Bm[np.ix_([arc_m(y, s) for s in range(m)], np.where(f2)[0])].sum() for y in vertices_m if bin(y).count("1") == 2])
    walk = dict(passed=1 / kq[0], kept=kq[1] / kq[0],
                kept_other=(kq[2] / kq[1]) if len(kq) > 2 else None,
                coincidence=float(np.sum((arrive / out_all) ** 2)),
                signed_returns=float((-P1 / ((m - 1) * (1 + P1))).real),
                position=float((-1 / P1).real))
    # directly at a vertex: the scattering matrix among n equivalent edges; the same one of n equivalent states
    Tm = scattering_matrix(m)
    n_two = int(two.sum())
    vertex = dict(passed=abs(Tm[0, 1]), kept=abs(Tm[0, 0]), kept_other=None, coincidence=abs(Tm[0, 0]) ** 2 / n_two,
                  signed_returns=None, position=float((m - 2) + dF1.real))
    if m - 2 >= 2:
        Tc = scattering_matrix(m - 2)
        # the mixings of the m modes that leave two of them unchanged, with no part along I
        mix_c = solve(complex_matrix_basis(m), [A2([lambda T: -T.conj().T]),
                                                 A1([matrix_unit(m, a_, 0) for a_ in range(m)] + [matrix_unit(m, a_, 1) for a_ in range(m)] + [np.eye(m)])])
        vertex["kept_other"] = abs(Tc[0, 0])
        vertex["signed_returns"] = abs(Tc[0, 0]) ** 2 / len(mix_c)
        vertex["n_mix"] = len(mix_c)
    same = {k_: (walk[k_] is not None and vertex[k_] is not None and abs(walk[k_] - vertex[k_]) < 1e-10) for k_ in walk}
    # every number n' of equivalent edges with every number n of equivalent states of this graph: the pairs whose a^2/n
    # gives the value of the walk
    rotations_m = solve(complex_matrix_basis(m), [A2([lambda T: -T.conj().T, lambda T: T.conj()])])
    n_states = sorted({1, n_two, vertex.get("n_mix", 0), len(list(itertools.combinations(range(m - 2), 2))),
                       len(solve(rotations_m, [A1([matrix_unit(m, a_, 0) for a_ in range(m)])]))} - {0})
    kept_of = {n_: abs(scattering_matrix(n_)[0, 0]) for n_ in range(2, m + 1)}
    pairs_for = lambda side: [(n_, k_) for n_ in sorted(kept_of) for k_ in n_states
                              if side > 1e-12 and abs(kept_of[n_] ** 2 / k_ - side) < 1e-12]
    return dict(m=m, nv=nv, walk=walk, vertex=vertex, same=same, F1=float(F1.real), dF1=float(dF1.real), n_two=n_two,
                n_states=n_states, pairs_signed=pairs_for(walk["signed_returns"]), pairs_coincidence=pairs_for(walk["coincidence"]))


progress("part 3: the independent test")
TEST = {m_: independent_test(m_) for m_ in (3, 5, 7, 9)}
QUANTITIES = ["passed", "kept", "kept_other", "coincidence", "signed_returns", "position"]
only_five = bool(all(TEST[n_obs]["same"][k_] for k_ in QUANTITIES)
                 and all(not all(TEST[m_]["same"][k_] for k_ in QUANTITIES) for m_ in TEST if m_ != n_obs)
                 and all((len(TEST[m_]["pairs_signed"]), len(TEST[m_]["pairs_coincidence"])) == ((1, 1) if m_ == n_obs else (0, 0))
                         for m_ in TEST))
# the repeated signed returns as an equation in m, 1/((m-1)(m+1)(m-2)) = (1 - 2/(m-2))^2 / ((m-2)^2 - 1), and the weight transmitted
m_sym = sp.symbols("m")
walk_form = 1 / ((m_sym - 1) * (m_sym + 1) * (m_sym - 2))
vertex_form = (1 - sp.Integer(2) / (m_sym - 2)) ** 2 / ((m_sym - 2) ** 2 - 1)
cubic = sp.Poly(sp.numer(sp.cancel(walk_form - vertex_form)), m_sym)
passed_poly = sp.Poly(sp.numer(sp.cancel(sp.Integer(2) / m_sym - (m_sym - 1) / (2 * m_sym))), m_sym)
integer_roots_cubic = sorted(int(r_) for r_ in sp.roots(cubic) if r_.is_integer)
integer_roots_passed = sorted(int(r_) for r_ in sp.roots(passed_poly) if r_.is_integer)
closed_forms_ok = bool(all(abs(TEST[m_]["walk"]["signed_returns"] - 1.0 / ((m_ - 1) * (m_ + 1) * (m_ - 2))) < 1e-12 for m_ in TEST)
                       and all(abs(TEST[m_]["walk"]["passed"] - (m_ - 1) / (2.0 * m_)) < 1e-12 for m_ in TEST)
                       and all(abs(TEST[m_]["vertex"]["signed_returns"] - ((m_ - 4.0) / (m_ - 2)) ** 2 / ((m_ - 2) ** 2 - 1)) < 1e-12
                               for m_ in TEST if m_ > 3)
                       and all(abs(TEST[m_]["vertex"]["passed"] - 2.0 / m_) < 1e-12 for m_ in TEST)
                       and cubic.degree() == 3
                       and sp.expand(cubic.as_expr() / cubic.LC() + (m_sym - 2) * (m_sym - 3) - (m_sym + 1) * (m_sym - 4) ** 2) == 0)

say("")
say("PART 3: THE INDEPENDENT TEST (Methods, 'Solution in closed form'; Table 1, row 7; Supplementary Section S8)")
say("     the graphs of the even subsets of m edge labels, step weight 1/(m - 1); each quantity through the walk of one"
    " system | directly at a vertex")
QUANTITY_TEXT = [("passed", "the weight transmitted at a vertex"), ("kept", "the weight kept"),
                 ("kept_other", "the weight kept among the edges other than h and k"),
                 ("coincidence", "the coincidence after one step"), ("signed_returns", "the repeated signed returns"),
                 ("position", "the position x, in steps")]
as_fraction = lambda v: "-" if v is None else str(Fraction(v).limit_denominator(100000))
for key_, text_ in QUANTITY_TEXT:
    say("     %-52s %s" % (text_ + ":", ";  ".join("m = %d  %s | %s" % (m_, as_fraction(TEST[m_]["walk"][key_]),
                                                                       as_fraction(TEST[m_]["vertex"][key_]))
                                                  for m_ in sorted(TEST))))
pairs_text = lambda ps: ", ".join("(%d, %d)" % p_ for p_ in ps) if ps else "none"
say("     the pairs (n', n), n' = 2 to m and n among the numbers of equivalent states of the graph, with a^2/n equal to"
    " the value of the walk")
say("     (repeated signed returns | coincidence):  %s"
    % ";  ".join("m = %d  %s | %s" % (m_, pairs_text(TEST[m_]["pairs_signed"]), pairs_text(TEST[m_]["pairs_coincidence"]))
                 for m_ in sorted(TEST)))
check(only_five,
      "the six pairs agree for m = %s only among m = 3, 5, 7, 9, and only there do pairs (n', n) exist for both values"
      % ", ".join(str(m_) for m_ in sorted(TEST) if all(TEST[m_]["same"][k_] for k_ in QUANTITIES)))
check(integer_roots_cubic == [n_obs] and integer_roots_passed == [n_obs] and closed_forms_ok,
      "the equations in m: (m - 1)/(2m) = 2/m has the single integer solution m = %s, and (m - 2)(m - 3) ="
      " (m + 1)(m - 4)^2 the single integer solution m = %s; the walk and vertex values above equal the closed forms"
      " of Supplementary Section S8" % (", ".join(str(w_) for w_ in integer_roots_passed), ", ".join(str(w_) for w_ in integer_roots_cubic)))
write_log()

# ================================================================================================ PART 4: LONG WAVELENGTH
progress("part 4: the long-wavelength form")
# a step along the edge t displaces the system by v_t.  A2: the five edges are equivalent (the Gram matrix of the v_t is
# invariant under the exchange of two edges); A1: the five steps once each return to the same vertex, sum_t v_t = 0
swaps5 = [np.eye(n_obs)[list(p)] for p in itertools.permutations(range(n_obs)) if sum(i != j for i, j in enumerate(p)) == 2]
displacements = solve([matrix_unit(n_obs, a, b).real for a in range(n_obs) for b in range(n_obs)],
                      [A2([lambda X, g=g: g @ X @ g.T for g in swaps5]),
                       A1([np.outer(np.eye(n_obs)[a], np.ones(n_obs)) for a in range(n_obs)])])
ev_m = np.linalg.eigvalsh(displacements[0])
w_disp, E_disp = np.linalg.eigh(displacements[0] / ev_m[np.argmax(np.abs(ev_m))])    # lengths in units of the displacement
Vm = E_disp[:, w_disp > 0.5]                                                 # the five v_t, in the dimensions that they span
n_dim = Vm.shape[1]
# on a plane wave: a step back along its edge undoes the displacement, so the arcs come in two layers (a step along t
# moves by -v_t into the first and by +v_t into the second), and the wave puts on a step the phase of its displacement
lam0 = 1 / u
n2_ = 2 * n_arcs
B_layers = np.zeros((n2_, n2_))
for a_ in range(n_arcs):
    for b_ in range(n_arcs):
        if B[b_, a_] > 0.5:
            B_layers[b_ + n_arcs, a_] = B_layers[b_, a_ + n_arcs] = 1.0
r1, l1 = np.ones(n2_), np.ones(n2_) / n2_
edge_of_row = np.array([edge_of(b_) for b_ in range(n_arcs)] * 2)
layer_sign = np.array([-1.0] * n_arcs + [1.0] * n_arcs)
D1 = [1j * ((layer_sign * Vm[edge_of_row, i_])[:, None] * B_layers) for i_ in range(n_dim)]
y1 = [np.linalg.solve(lam0 * np.eye(n2_) - B_layers + np.outer(r1, l1), D_ @ r1) for D_ in D1]
Hk = np.array([[(l1 @ (-(Vm[edge_of_row, i_] * Vm[edge_of_row, j_])[:, None] * B_layers) @ r1 + l1 @ D1[i_] @ y1[j_] + l1 @ D1[j_] @ y1[i_]) / lam0
                for j_ in range(n_dim)] for i_ in range(n_dim)])                  # the second derivatives of lambda(p)/4
first_order_zero = bool(max(abs(l1 @ D_ @ r1) for D_ in D1) < 1e-12)
CALLS["A2"] += 1                                                             # no direction of the displacements is distinguished
isotropic = solve([np.array([1.0])], [("solve", lambda c: (Hk.real - c[0] * np.eye(n_dim)).ravel())])
k_coef = float(isotropic[0][0]) if isotropic else float("nan")
mu2_per_distance = -2 / (k_coef * u)                                         # mu^2 = mu2_per_distance x (1/4 - u)

say("")
say("PART 4: THE LONG-WAVELENGTH FORM (Methods, 'Long-wavelength limit')")
check(len(displacements) == 1 and n_dim == 4,
      "the displacements v_t of the five edges: their Gram matrix v_s.v_t invariant under the exchange of two edges"
      " (A2), with sum_t v_t = 0 (A1): one solution up to a factor; the five v_t span %d dimensions" % n_dim)
check(first_order_zero and np.max(np.abs(Hk.imag)) < 1e-12 and len(isotropic) == 1,
      "on a plane wave exp(i p.x) the largest eigenvalue lambda(p) of the step has no term of first order in p; its"
      " second-order term is real and the same in every direction: lambda(p) = 4 (1 + k p^2/2 + ...), k = %.12f"
      % k_coef)
say("     1 - u lambda(p) is proportional to mu^2 + p^2 with mu^2 = %.9g x (1/4 - u), lengths in units of the"
    " displacement" % mu2_per_distance)
say("     (the static response exp(-mu r)/(4 pi r) of (mu^2 - nabla^2) in three dimensions is not computed here)")

say("")
say("calls of the constraint functions: A1 %d, A2 %d" % (CALLS["A1"], CALLS["A2"]))
say("%d statements checked, %d failed; run time %.0f s" % (STATEMENTS[0], STATEMENTS[1], time.time() - T_START))
write_log()
sys.exit(int(STATEMENTS[1] != 0))
