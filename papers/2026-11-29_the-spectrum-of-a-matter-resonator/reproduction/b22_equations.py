"""Finite b22 equations and their row dictionary, extracted from the original solver.
All numerical quantities here are dimensionless. See README-masses.md for provenance.
"""
import sys, itertools, functools
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import least_squares

CALLS = {"rule 1": 0, "rule 2": 0}


def nullspace(A, tol=1e-9, tall=False):
    u_, s_, vh = np.linalg.svd(np.atleast_2d(A), full_matrices=not tall)   # tall: many more equations than unknowns
    return vh[int((s_ > tol).sum()):].conj().T


def say(text):
    print(text); sys.stdout.flush()


def ri(r):
    r = np.asarray(r)
    return np.concatenate([r.real.ravel(), r.imag.ravel()])


def unit(m, a, b):
    E = np.zeros((m, m), dtype=complex); E[a, b] = 1.0
    return E


def all_tables(m):
    return [x for a in range(m) for b in range(m) for x in (unit(m, a, b), 1j * unit(m, a, b))]


# ------------------------------------------------ what is described --------------------------------------------------
def described(rho, F):
    """the response of F to rho: the pairing <F, rho> = Tr(rho F) in which rule 1 is written, where it is not zero"""
    return float(np.real(np.sum(np.asarray(rho) * np.asarray(F))))


def state(x):
    """the p of a state add up to one"""
    return np.asarray(x) / described(x, np.ones_like(x))


# ------------------------------------------------ rule 1 ---------------------------------------------------------------
def none(parts, twice=False):
    """<n, x> = 0 for every n of `parts`: the unknown has no part along what gives no response;
    with twice: the same for the unknown applied twice"""
    CALLS["rule 1"] += 1
    if twice:
        return ("solve", lambda x: np.array([np.vdot(n_, x @ x) for n_ in parts]))
    return ("linear", lambda x: np.array([np.vdot(n_, x) for n_ in parts]))


def without(rho, F_none):
    """the state with no part on what gives no response"""
    CALLS["rule 1"] += 1
    return state(np.asarray(rho) * (1 - np.asarray(F_none)))


# ------------------------------------------------ rule 2 ---------------------------------------------------------------
def alike(exchanges):
    """g(x) = x for every exchange g of what is not told apart"""
    CALLS["rule 2"] += 1
    return ("linear", lambda x: np.concatenate([np.ravel(g(x) - x) for g in exchanges]))


def alike_solved(residual):
    """the same where the exchange is not linear in the unknown: the residual g(x) - x"""
    CALLS["rule 2"] += 1
    return ("solve", residual)


def repeated(first, j):
    """the j-th repetition of a closed word is counted by the rule of the first"""
    CALLS["rule 2"] += 1
    return first(j)


# ------------------------------------------------ the solver of the rules -------------------------------------------------
def SOLVE(basis, equations, over=float, starts=8, on_sphere=None, tall=False):
    """the members x = sum c_i basis_i (c real, or complex with over=complex) that satisfy the equations; with
    on_sphere the members are looked for at sum |x|^2 = on_sphere (where the rules leave the size free)"""
    cut = ri if over is float else (lambda r: np.asarray(r).ravel())
    B = [np.asarray(b) for b in basis]
    lin = [e[1] for e in equations if e[0] == "linear"]
    if lin and B:
        A = np.array([np.concatenate([cut(f(b)) for f in lin]) for b in B]).T
        Nn = nullspace(A, tall=tall)
        B = [sum(c * b for c, b in zip(Nn[:, i], B)) for i in range(Nn.shape[1])]
    non = [e[1] for e in equations if e[0] == "solve"]
    if not non or not B:
        return B

    member = lambda c: sum(ci * b for ci, b in zip(c, B))

    def res(c):
        x = member(c)
        r = [ri(f(x)) for f in non]
        if on_sphere is not None:
            r.append(np.array([np.sum(np.abs(x) ** 2) - on_sphere]))
        return np.concatenate(r)

    out, rng = [], np.random.default_rng(7)
    first = [rng.standard_normal(len(B)) * (1 + 3 * (k_ % 4)) for k_ in range(starts)]
    if len(B) <= 3:                                                         # few unknowns: every pattern of signs is a start
        first += [np.array(c_, dtype=float) * s_ for s_ in (1.0, 3.0)        # as well, so that no member hangs on a lucky one
                  for c_ in itertools.product((-1, 0, 1), repeat=len(B)) if any(c_)]
    for c0 in first:
        r_ = least_squares(res, c0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if np.max(np.abs(r_.fun)) < 1e-9:
            x = member(r_.x)
            if not any(np.allclose(x, y, atol=1e-6) for y in out):
                out.append(x)
    return out


# ------------------------------------------------ rule 2 with the change itself as the exchange --------------------------
def ITSELF(step, source=None):
    """nothing responds to which change it is: the change is an exchange of what rule 1 does not tell apart, and
    rule 2 on it is g(x) = x with g the change.  Without a source the size of the change is left free: every
    (u, psi) with psi = u step psi whose psi is made of responses (no entry negative).  With a source put in at
    every change, g(phi) = s + step phi"""
    CALLS["rule 2"] += 1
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


def itself_by_the_solver_of_the_rules(step, source=None):
    """the same equation handed to the solver of the rules as every other exchange is: alike([g]), a null space.
    With a source the unknown is (phi, c) and g(phi, c) = (c s + step phi, c)"""
    n_ = step.shape[0]
    if source is None:
        return SOLVE(list(np.eye(n_)), [alike([lambda v: step @ v])])
    ext = np.zeros((n_ + 1, n_ + 1), dtype=complex)
    ext[:n_, :n_] = step; ext[:n_, n_] = source; ext[n_, n_] = 1.0
    ys = SOLVE(list(np.eye(n_ + 1, dtype=complex)), [alike([lambda v: ext @ v])], over=complex)
    return [y[:n_] / y[n_] for y in ys]


def halves(residual, start):
    """the two orientations of a pattern that is itself after the change carry equal halves of its norm"""
    CALLS["rule 2"] += 1
    return SOLVE([np.array([float(start)])], [("solve", residual)], starts=16)




# ==================== the two rules on the parts of the constrained thing ====================================================
# --- the map of the two roles, the amplitudes, the lines -------------------------------------------------------------------
def roles(n):
    """Theta v = J conj(v).  Rule 2: the exchange changes no response, J^+ J = 1; and no state is told apart by the
    probability |<Theta v|v>|^2 of being found in its own other role: it is the same for every state v"""
    rng = np.random.default_rng(3)
    vs = rng.standard_normal((3 * n * n, n)) + 1j * rng.standard_normal((3 * n * n, n))
    vs = vs / np.linalg.norm(vs, axis=1)[:, None]
    # the states taken decide a rule that is linear in v v^T for every state: their squares span all the symmetric tables
    every_state = bool(np.linalg.matrix_rank(np.array([np.outer(v_, v_).ravel() for v_ in vs])) == n * (n + 1) // 2)
    found_in = lambda Jm: np.abs(np.einsum("ki,ij,kj->k", vs, Jm.conj().T, vs)) ** 2
    lossless = alike_solved(lambda Jm: Jm.conj().T @ Jm - np.eye(n))
    sols = SOLVE(all_tables(n), [lossless, alike_solved(lambda Jm: found_in(Jm)[1:] - found_in(Jm)[0])], starts=6)
    if not sols:
        return None, None
    # the solver returns the common response as zero (the rule has a double zero there, so J comes back to about 1e-8).
    # A state is then not found in its own other role at all, and the same rule reads <Theta v|v> = 0 for every v,
    # which is linear in J: handed to the solver in that form, it returns a J with J^T = -J to rounding; and the
    # states taken span every state, so that it holds for every v
    if float(np.max(found_in(sols[0]))) < 1e-9 and every_state:
        CALLS["rule 2"] += 1
        never_found = ("linear", lambda Jm: np.einsum("ki,ij,kj->k", vs, Jm.conj().T, vs))
        exact = SOLVE(all_tables(n), [never_found, lossless], starts=6)
        if exact:
            return exact[0], float(np.max(np.abs(exact[0] + exact[0].T)))
    return sols[0], float(np.max(np.abs(sols[0] + sols[0].T)))


def lines_of(n, Jm):
    """the distinctions.  Rule 2: a = a^+ (state and effect), a Theta = Theta a (the two roles).  Rule 1: the part
    of a that is a number tells nothing apart, Tr a = 0.  Their size is left free; taken here at Tr a a = n"""
    Ji = np.linalg.inv(Jm)
    Qn = SOLVE(all_tables(n), [alike([lambda a: a.conj().T, lambda a: Jm @ a.conj() @ Ji]), none([np.eye(n)])])
    out = []
    for a in Qn:
        for g in out:
            a = a - np.real(np.trace(a @ g)) / n * g
        out.append(a / np.sqrt(np.real(np.trace(a @ a)) / n))
    return out


def twice_is_nothing(Qn, n):
    """Rule 1 on every a: a applied twice tells nothing apart (a a has no part other than a number)"""
    parts = [unit(n, a, b) for a in range(n) for b in range(n) if a != b] \
        + [unit(n, a, a) - unit(n, a + 1, a + 1) for a in range(n - 1)]
    eq = none(parts, twice=True)
    # the square of a real combination is a quadratic form in its coefficients: each line and each sum of two decide it
    combos = list(Qn) + [Qn[s_] + Qn[t_] for s_, t_ in itertools.combinations(range(len(Qn)), 2)]
    return bool(all(np.max(np.abs(eq[1](c_))) < 1e-9 for c_ in combos))


found = {}
for n in range(2, 7):
    Jn, off_ = roles(n)
    Qn = lines_of(n, Jn) if Jn is not None else []
    found[n] = (Jn is not None, len(Qn), twice_is_nothing(Qn, n) if Qn else None, Jn, Qn, off_)
n_amp = [n for n in found if found[n][2]][0]
Jm, gam = found[n_amp][3], found[n_amp][4]
nd = len(gam)
I4 = np.eye(n_amp)
dim2 = n_amp * n_amp

# --- the pair: the agreement, the comparison, the exchange of the two, the points ----------------------------------------
Om = SOLVE(list(np.eye(dim2, dtype=complex)), [alike([lambda v, G=np.kron(g, g): G @ v for g in gam])], over=complex)
n_agree = len(Om)
Om = Om[0] / np.linalg.norm(Om[0])
turn = [np.cos(0.7) * I4 + np.sin(0.7) * gam[s] @ gam[t] for s, t in itertools.combinations(range(nd), 2)]
JJ = np.kron(I4, Jm); JJi = np.linalg.inv(JJ)
as_effect = lambda Mx: JJ @ Mx.reshape(n_amp, n_amp, n_amp, n_amp).transpose(0, 3, 2, 1).reshape(dim2, dim2) @ JJi
Lf = SOLVE([unit(dim2, a, b) for a in range(dim2) for b in range(dim2)],
           [alike([lambda Mx, G=np.kron(r_, r_): G @ Mx @ G.conj().T for r_ in turn] + [as_effect]),
            none([np.eye(dim2)])], over=complex)
n_compare = len(Lf)
L = Lf[0] / np.vdot(Om, Lf[0] @ Om)
Pex = np.zeros((dim2, dim2))
for i in range(n_amp):
    for j in range(n_amp):
        Pex[i * n_amp + j, j * n_amp + i] = 1
states, nxt, i = [Om], {}, 0
while i < len(states):
    for s in range(nd):
        v = np.kron(gam[s], I4) @ states[i]
        for j, w in enumerate(states):
            ov = np.vdot(w, v)
            if abs(abs(ov) - 1) < 1e-9:
                nxt[(i, s)] = (j, int(round(ov.real))); break
        else:
            states.append(v); nxt[(i, s)] = (len(states) - 1, 1)
    i += 1
npt = len(states)
occ =np.array([[(1 - np.real(np.vdot(st, np.kron(g, g) @ st))) / 2 for g in gam] for st in states])
lamL = np.array([np.real(np.vdot(st, L @ st)) for st in states])
x0 = int(np.argmax(lamL))                                                   # the agreement: no distinction responds


# --- the table of one meeting: the rules leave one number; rule 2 with the table itself as the exchange returns it -----------
SIGNS_ = {}   # for each m: the members that pass something; their tables of responses; whether both signs came back


def meeting(m, reading):
    """m that are not told apart.  Rule 2: every exchange of two leaves the table as it is.  Rule 1: the same twice
    at once gives no response: on the count the return at once has none (the diagonal); on the amplitudes the table
    applied twice has no part other than a number.  That leaves the size of the table free.  Rule 2 with the
    table itself as the exchange: the pattern of responses that is itself after the table returns the size"""
    swaps = [np.eye(m)[list(p)] for p in itertools.permutations(range(m)) if sum(i != j for i, j in enumerate(p)) == 2]
    tables = [unit(m, a, b).real for a in range(m) for b in range(m)]
    same = alike([lambda X, g=g: g @ X @ g.T for g in swaps])
    if reading == "count":
        family = SOLVE(tables, [same, none([unit(m, t, t).real for t in range(m)])])
        D = family[0] / family[0][0, 1]                                     # one for each continuation left by the rules
        (u, psi), = ITSELF(D)
        return u.real * D, D, len(family)
    parts = [unit(m, a, b).real for a in range(m) for b in range(m) if a != b] \
        + [(unit(m, a, a) - unit(m, a + 1, a + 1)).real for a in range(m - 1)]
    out, members = [], []
    for D in SOLVE(tables, [same, none(parts, twice=True)], on_sphere=float(m)):
        members.append(D)
        X = (lambda ex_: (ex_[0][0].real if ex_ else 1.0))(ITSELF(D)) * D                                         # written with what the m have in common left as it is
        if not any(np.allclose(X, Y, atol=1e-7) for Y in out):
            out.append(X)
    passing = [X for X in out if abs(X[0, 1]) > 1e-9]                       # the table in which the lines respond
    assert len(passing) == 1, "the table among %d alike: %d members that pass something" % (m, len(passing))
    # the rules return the table up to the sign common to all its entries: both signs come back, and no response tells them apart
    both_ = [D for D in members if abs(D[0, 1]) > 1e-9]
    SIGNS_[m] = (len(both_), len({tuple(np.round(np.abs(D) ** 2, 9).ravel()) for D in both_}),
                 bool(any(np.allclose(D, passing[0], atol=1e-7) for D in both_)
                      and any(np.allclose(D, -passing[0], atol=1e-7) for D in both_)))
    return passing[0]


X5, D5, free5 = meeting(nd, "count")
X2, D2, free2 = meeting(2, "count")
S5, S3, S2 = meeting(nd, "amplitudes"), meeting(nd - 2, "amplitudes"), meeting(2, "amplitudes")
TAB_ = {m_: meeting(m_, "amplitudes") for m_ in range(2, nd + 1)}        # the table among m alike, m = 2 to 5


# ==================== the constrained thing put together: U = R C on H x H x C^m =============================================
def the_change(lines, X):
    m_ = len(lines)
    R_ = sum(np.kron(np.kron(lines[s], I4), unit(m_, s, s)) for s in range(m_))
    C_ = np.kron(np.eye(dim2), X)
    return R_ @ C_


npair = npt * nd
pid = lambda x, t: x * nd + t
point = lambda pr: pr // nd
line = lambda pr: pr % nd
W_ = np.kron(np.array(states).T, np.eye(nd))                                # the points as the states of the pair
Bs_ = W_.conj().T @ the_change(gam, D5) @ W_                                # the change, with the size left free
real_entries = bool(np.max(np.abs(Bs_.imag)) < 1e-9)
Bs = np.round(Bs_.real, 12)                                                 # with its signs
Bc = np.abs(Bs) ** 2                                                        # what is described of it: its responses
R_only = W_.conj().T @ sum(np.kron(np.kron(gam[s], I4), unit(nd, s, s)) for s in range(nd)) @ W_
two_on_a_line = bool(np.allclose(R_only @ R_only, np.eye(npair)))           # on a line: two points

# ==================== rule 2 with the change itself as the exchange: the size and the pattern ================================
ex = ITSELF(Bc)
u_step, psi = ex[0][0].real, ex[0][1]
zeros_mod = np.sort(np.abs(1 / np.array([lam for lam in np.linalg.eigvals(Bc) if abs(lam) > 1e-9])))
U, Us = u_step * Bc, u_step * Bs
pattern = state(ITSELF(Bc.T)[0][1])
entries = [(a, b) for a in range(npair) for b in range(npair) if abs(U[b, a]) > 1e-12]
ne = len(entries)
rho_all = np.array([pattern[a] * U[b, a] for (a, b) in entries])
turn_of = [frozenset((line(a), line(b))) for (a, b) in entries]
turns = sorted(set(turn_of), key=sorted)

# --- the same equation handed to the solver of the rules, as every other exchange is -------------------------------------
psi_change = itself_by_the_solver_of_the_rules(U)                           # g = the change: the patterns with g(psi) = psi
s_try = np.zeros(npair); s_try[0] = 1.0
phi_a = ITSELF(0.5j * Us, source=s_try)
phi_b = itself_by_the_solver_of_the_rules(0.5j * Us, source=s_try)
change_as_exchange = bool(len(psi_change) == 1 and np.allclose(psi_change[0] / psi_change[0][0], psi / psi[0])
                          and len(phi_b) == 1 and np.allclose(phi_a, phi_b[0], atol=1e-10))

# --- the size of a step once more, without the change as an exchange: rule 1 -----------------------------------------------
# of the ways on from a state nothing is left over (what would be left over gives no response):  1 - u (the ways on) = 0
left_over = [np.array([-Bc[:, a].sum(), 1.0]) for a in range(npair)]
uc = SOLVE(list(np.eye(2)), [none(left_over)])
u_none_left = float(uc[0][0] / uc[0][1]) if len(uc) == 1 else float("nan")

# --- the pattern once more, without the change as an exchange: rule 2 on the places of the shape ---------------------------
name_ = {x: tuple(int(round(v)) for v in occ[x]) for x in range(npt)}
at_name = {v: x for x, v in name_.items()}


def as_exchange(point_to, line_to):
    Pm = np.zeros((npair, npair))
    for x in range(npt):
        for t in range(nd):
            Pm[pid(point_to(x), line_to(t)), pid(x, t)] = 1.0
    return Pm


places = [as_exchange(lambda x, s=s: nxt[(x, s)][0], lambda t: t) for s in range(nd)]          # along a line to its other point
for s_, t_ in itertools.combinations(range(nd), 2):                                              # two lines exchanged
    pi_ = list(range(nd)); pi_[s_], pi_[t_] = t_, s_
    places.append(as_exchange(lambda x, pi_=pi_: at_name[tuple(name_[x][pi_[j]] for j in range(nd))], lambda t, pi_=pi_: pi_[t]))
places_keep_the_change = all(np.allclose(g @ Bc, Bc @ g) for g in places)
psi_places = SOLVE(list(np.eye(npair)), [alike([lambda p_, g=g: g @ p_ for g in places])])
pattern_twice = bool(places_keep_the_change and len(psi_places) == 1
                     and np.allclose(psi_places[0] / psi_places[0][0], psi / psi[0]))


# --- the table once more, handed with a table of its own at every point: C = sum over the points x of |x><x| x X_x.  Rule 2 on
#     the places of the shape (a step along a line to its other point; two lines exchanged) and rule 1 (the same line again at
#     once) leave one number: one table, the same at every point
def moved(point_to, line_to):
    """an exchange of the places of the shape, on a table at every point"""
    to_p = [point_to(x) for x in range(npt)]
    to_l = [line_to(t) for t in range(nd)]

    def g(Xs):
        out = np.zeros_like(Xs)
        for x in range(npt):
            for a_, b_ in itertools.product(range(nd), repeat=2):
                out[to_p[x], to_l[a_], to_l[b_]] = Xs[x, a_, b_]
        return out
    return g


moves_ = [moved(lambda x, s=s: nxt[(x, s)][0], lambda t: t) for s in range(nd)]
for s_, t_ in itertools.combinations(range(nd), 2):
    pi_ = list(range(nd)); pi_[s_], pi_[t_] = t_, s_
    moves_.append(moved(lambda x, pi_=pi_: at_name[tuple(name_[x][pi_[j]] for j in range(nd))], lambda t, pi_=pi_: pi_[t]))
each_its_own, again_at_once = [], []
for x in range(npt):
    for a_, b_ in itertools.product(range(nd), repeat=2):
        E_ = np.zeros((npt, nd, nd)); E_[x, a_, b_] = 1.0
        each_its_own.append(E_)
        if a_ == b_:
            again_at_once.append(E_)
tables_at = SOLVE(each_its_own, [alike(moves_), none(again_at_once)], tall=True)
one_table = bool(len(tables_at) == 1 and all(np.allclose(tables_at[0][x] / tables_at[0][0, 0, 1], D5) for x in range(npt)))

# --- the reading: unknown, returned by rule 1 --------------------------------------------------------------------------------
# p(F), the response of an alternative F: any function of F up to the second order.  Whether two alternatives of one
# set are taken together or apart gives no response: the reading has no part along p(F1 + F2) - p(F1) - p(F2)
herm = []
for a in range(n_amp):
    herm.append(unit(n_amp, a, a))
    for b in range(a + 1, n_amp):
        herm.append((unit(n_amp, a, b) + unit(n_amp, b, a)) / np.sqrt(2))
        herm.append((1j * unit(n_amp, a, b) - 1j * unit(n_amp, b, a)) / np.sqrt(2))
coords = lambda F: np.array([np.real(np.trace(E @ F)) for E in herm])
iu_ = np.triu_indices(len(herm))
terms = lambda F: np.concatenate([[1.0], coords(F), np.outer(coords(F), coords(F))[iu_]])
n_terms = 1 + len(herm) + len(iu_[0])
rng_r = np.random.default_rng(5)


def alternative():
    A = rng_r.standard_normal((n_amp, n_amp)) + 1j * rng_r.standard_normal((n_amp, n_amp))
    F = A @ A.conj().T
    return F / (2.5 * np.linalg.eigvalsh(F)[-1])                             # two of them, and what is left, are one set


apart = []
for _ in range(3 * n_terms):
    F1, F2 = alternative(), alternative()
    apart.append(terms(F1 + F2) - terms(F1) - terms(F2))
readings = SOLVE(list(np.eye(n_terms)), [none(apart)])
reading_returned = bool(len(readings) == n_amp ** 2                                               # p(F) = Tr(rho F): a rho
                        and max(abs(r_[0]) for r_ in readings) < 1e-9                             # no part that is a number
                        and max(np.max(np.abs(r_[1 + len(herm):])) for r_ in readings) < 1e-9)    # none of the second order
# between two systems the reading is the comparison that the two rules return on the pair: L = a (P + E) + c, with P the
# exchange of the two, Tr P (rho_A x rho_B) = Tr(rho_A rho_B), and E the same with the second in its other role
E_Om = n_amp * np.outer(Om, Om.conj())
fit = np.linalg.lstsq(np.array([Pex.reshape(-1), E_Om.reshape(-1), np.eye(dim2).reshape(-1)]).T.astype(complex),
                      L.reshape(-1), rcond=None)[0]
born_in_pair = bool(np.allclose(fit[0] * Pex + fit[1] * E_Om + fit[2] * np.eye(dim2), L, atol=1e-9)
                    and abs(fit[0] - fit[1]) < 1e-9 and abs(fit[0]) > 1e-6)


def unchanged_by_all(exchanges, d_):
    """the operators on d_ dimensions that every exchange X -> G X G^+ leaves as they are, where the unknown is too large
    for the null space of the solver above: the same null space by iteration.  C(X) = sum over G of (2 X - G X G^+ -
    G^+ X G) is zero exactly on what is looked for and positive on everything else; a block of tables is multiplied by
    1 - C / (the largest value C can have) again and again and kept orthonormal, until each member either is left as
    it is by C (to 1e-12) or has a value of C that is plainly not zero and has stopped falling"""
    CALLS["rule 2"] += 1
    C_of = lambda Xm: sum(2 * Xm - G_ @ Xm @ G_.conj().T - G_.conj().T @ Xm @ G_ for G_ in exchanges)
    top = 4.0 * len(exchanges)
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
    assert max(value) > 1e-2                                               # the block is larger than what is looked for
    return [Xm for Xm, l_ in zip(block, left) if l_ < 1e-12]


def two_answers(n_):
    """two of a kind on n states alike.  Rule 2: what answers for the two is unchanged by every common change of the n
    and by their exchange (a null space: what 1 and P span; with one state, 1 alone).  The answer 'found in each other'
    gives no response with the two in different states; the answer 'not' gives none with the two in one state; the two
    answers together are the whole.  Returned: for each answer its part along 1 and its part along P"""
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
        span = SOLVE([unit(d2_, a_, b_) for a_ in range(d2_) for b_ in range(d2_)],
                     [alike([lambda Mx, G_=G_: G_ @ Mx @ G_.conj().T for G_ in gs] + [lambda Mx: Pn @ Mx @ Pn])], over=complex)
    else:
        span = unchanged_by_all(gs + [Pn], d2_)
    # what came back is what 1 and P span (with one state the two are one)
    named = [np.eye(d2_)] + ([Pn] if n_ > 1 else [])
    cols = np.array([np.asarray(S_).reshape(-1) for S_ in span]).T
    assert len(span) == len(named), "two of a kind on %d states: %d members came back" % (n_, len(span))
    for N_ in named:
        fit_ = np.linalg.lstsq(cols, N_.reshape(-1).astype(complex), rcond=None)[0]
        assert np.linalg.norm(cols @ fit_ - N_.reshape(-1)) < 1e-9
    e0 = np.eye(n_)[0]
    probes = [np.kron(e0, e0)] + ([np.kron(e0, np.eye(n_)[1])] if n_ > 1 else [])    # the two in one state; in different states
    val = lambda probe: [float(np.vdot(probe, N_ @ probe).real) for N_ in named]
    k_ = len(named)
    rows_, rhs_ = [], []
    if n_ > 1:
        rows_.append(val(probes[1]) + [0.0] * k_); rhs_.append(0.0)        # found in each other: no response with the two in different states
    rows_.append([0.0] * k_ + val(probes[0])); rhs_.append(0.0)            # not: none with the two in one state
    for probe in probes:                                                   # together the whole
        rows_.append(val(probe) + val(probe)); rhs_.append(1.0)
    c_ = np.linalg.solve(np.array(rows_), np.array(rhs_))
    part = lambda cc: (float(cc[0]), float(cc[1]) if k_ > 1 else 0.0)
    return {1: part(c_[:k_]), -1: part(c_[k_:])}


ANSWERS_ = {}                                                               # for each number of states alike: the two answers, as returned


def answers(n_):
    if n_ not in ANSWERS_:
        ANSWERS_[n_] = two_answers(n_)
    return ANSWERS_[n_]


def count(rA, rB, e):
    """p = Tr(rho_A rho_B), the other of the pair as the detection; e the sign of their exchange on the comparison;
    the two answers as the solver of the rules returned them for that number of states"""
    same = described(rA, rB)
    both = described(rA, np.ones_like(rA)) * described(rB, np.ones_like(rB))
    on_one, on_P = answers(int(np.size(rA)))[e]
    return on_P * same + on_one * both


def of_n_alike(n_, e):
    """two of a kind, each on n states alike: found in each other (e = 1), or not (e = -1)"""
    rho_ = state(np.ones(n_))
    return count(rho_, rho_, e)


def comparison(S):
    r = Om.copy()
    for t in reversed(S):
        r = np.kron(gam[t], I4) @ r
    return r


def two_systems(h, k, half, joint=False):
    """the four formulas for the system 'the agreement with the line h', the line before it k"""
    C3 = [t for t in range(nd) if t not in (h, k)]
    # the system itself gives no response of another (rule 1)
    # its own pairs: what the exchanges of rule 2 at its point (two of its lines) and on its line (its two points) do not
    # tell from the pair 'the agreement with the line h': g(F) = F, solved; the member that holds that pair
    x1 = nxt[(x0, h)][0]
    perms = []
    for s_, t_ in itertools.combinations(range(nd), 2):
        Pm = np.eye(npair); a_, b_ = pid(x0, s_), pid(x0, t_)
        Pm[[a_, b_]] = Pm[[b_, a_]]; perms.append(Pm)
    Pm = np.eye(npair); a_, b_ = pid(x0, h), pid(x1, h)
    Pm[[a_, b_]] = Pm[[b_, a_]]; perms.append(Pm)
    unchanged_F = SOLVE(list(np.eye(npair)), [alike([lambda F, g=g: g @ F for g in perms])])
    Vn = np.array(unchanged_F).T
    e_sys = np.zeros(npair); e_sys[pid(x0, h)] = 1.0
    own = set(int(a_) for a_ in np.nonzero(np.abs(Vn @ np.linalg.lstsq(Vn, e_sys, rcond=None)[0]) > 1e-9)[0])
    own_as_written = set(pid(x, t) for x in range(npt) for t in range(nd) if x == x0 or (t == h and x == x1))
    F_own = np.array([1.0 if a in own else 0.0 for (a, b) in entries])
    rho = without(rho_all, F_own)
    M = int(round(described(np.ones(ne), 1 - F_own)))
    at_point = np.array([1.0 if point(pr) == x0 else 0.0 for pr in range(npair)])
    N = 1 / described(pattern, at_point)                                    # the norm of the pattern that exists
    # the changes of the five that keep the plane and to which the line h does not respond; what commutes with all
    PF = np.zeros((nd, nd), dtype=complex); PF[h, h] = PF[k, k] = 1.0
    PC = np.eye(nd) - PF
    keep = SOLVE(all_tables(nd), [alike([lambda T: -T.conj().T, lambda T: PF @ T @ PF + PC @ T @ PC]),
                                  none([unit(nd, a, h) for a in range(nd)])])
    cen = SOLVE(keep, [alike([lambda c, b=b: c + (c @ b - b @ c) for b in keep]), none([np.eye(nd)])])
    q = np.diag(cen[0]).imag
    q = q / q[k]
    Q = occ @ q
    CALLS["rule 2"] += 1
    F_unchanged = np.array([1.0 if abs(Q[point(b)] + Q[point(a)]) < 1e-9 else 0.0 for (a, b) in entries])
    cL = described(rho, F_unchanged)
    # the exchange of the two of the pair on the comparison of the system with itself as its lines reach it
    CALLS["rule 2"] += 1
    own_lines = [(), (h,), (h, k), (h, k, C3[0])]
    e_sign = [int(round(np.real(np.vdot(comparison(S), Pex @ comparison(S)) / np.vdot(comparison(S), comparison(S)))))
              for S in own_lines]
    e_three = {int(round(np.real(np.vdot(comparison((h, k, c_)), Pex @ comparison((h, k, c_)))
                                 / np.vdot(comparison((h, k, c_)), comparison((h, k, c_)))))) for c_ in C3}
    assert e_three == {e_sign[3]}                                          # the same with each of the three others
    parity = [int(round(((half ** d) ** 2).real)) for d in range(4)]
    root = lambda size: (3 + parity[size]) / 4
    seen = lambda e: (3 - e) / 2

    # ================= the system's own going on, once: the same for the four places =================================
    # its own turn takes the agreement to the ten points two lines away; a step on, two alike are on the same one of them
    lam2 = np.real(np.vdot(comparison(own_lines[2]), L @ comparison(own_lines[2])))
    in_ten = np.array([1.0 if abs(lamL[point(pr)] - lam2) < 1e-9 else 0.0 for pr in range(npair)])
    start = state(pattern * in_ten)
    after = (U @ start) * in_ten
    ten = sorted(set(point(pr) for pr in range(npair) if in_ten[pr]))
    rhoF = np.array([described(after, np.array([1.0 if point(pr) == x else 0.0 for pr in range(npair)])) for x in ten])
    f = count(rhoF, rhoF, 1)
    nu = f / N                                                              # once in the norm of the pattern that exists
    # between its two roles: the marks of the breaking a quarter apart, and the one that completes them, a norm later
    marks = sorted((np.angle(half ** d) / (2 * np.pi)) % 1 for d in range(len(own_lines)))
    in_steps = [t_ / marks[1] for t_ in marks]
    mean_gap = lambda c: np.mean([abs(a - b) for a, b in itertools.combinations(in_steps + [c + N], 2)])
    fifth = halves(lambda c: np.array([mean_gap(float(c[0])) - N / 2]), N)
    fifth = sorted(fifth, key=lambda c: -c[0])
    all_spans = [np.array(sorted(abs(a - b) for a, b in itertools.combinations(in_steps + [float(c[0]) + N], 2)))
                 for c in fifth]
    spans = all_spans[0]
    alike_pairs = np.ones(len(spans)) / len(spans)
    weight = lambda pS: state(alike_pairs * np.exp(-pS * nu * u_step * spans))
    beta = described(np.sqrt(weight(parity[2])), np.sqrt(weight(parity[1])))
    hov = float(np.prod([beta for _ in C3]))
    # again and again: what the states at its point have in common, back for the first time (existing, with a source)
    uvec = at_point / np.sqrt(described(at_point, at_point))
    answer = lambda z, Um: uvec @ ITSELF(z * Um, source=uvec)
    ret = lambda z, Um: 1 - 1 / answer(z, Um)
    zh = half * np.sqrt(hov)
    words = 0j
    for j in range(1, 60):
        term = repeated(lambda j_: (-ret((zh * u_step) ** j_ / u_step, Us) if j_ % 2 else ret((zh * u_step) ** j_ / u_step, U)), j)
        words += term
        if abs(term) < 1e-18:
            break
    N_E = 1 + M + words.real                                                # the norm with one way on kept
    # one step of a return, the root of hov on every step: the norm at the point there, over the norm
    zs_ = np.sqrt(hov)
    phiR = ITSELF(zs_ * U, source=uvec)
    phiL = ITSELF(zs_ * U.T, source=uvec)
    Wret = (zs_ * (phiL @ U @ phiR) / (uvec @ phiR) ** 2 / N).real
    others = [n_ for n_ in range(ne) if not F_own[n_]]
    one = np.zeros(ne); one[others[0]] = 1.0                                # one particular way on
    # a whole return, the whole frame passed on at every meeting: the zero moves by the mean over all the ways on
    F_line = [np.array([1.0 if line(b) == j else 0.0 for (a, b) in entries]) for j in range(nd)]
    Dw = [described(rho, F_line[j]) / described(rho_all, F_line[j]) for j in range(nd)]
    v = np.array([np.log(S5[0, 1]) + (np.log(Dw[line(a)]) if (line(b) == h and a not in own) else 0.0) for (a, b) in entries])
    vbar = described(rho_all, v)
    W_one = float(np.prod([np.exp(N * vbar) for _ in C3]))
    # in the law itself: the return of the point with the signs, itself again after each return
    back = -ret(1.0, Us).real
    alpha_s_law = (ITSELF(np.array([[back]]), source=np.array([back]))[0].real * u_step) ** root(len(C3))
    back_i = -ret(half, Us).real
    alpha_s_law_i = (ITSELF(np.array([[back_i]]), source=np.array([back_i]))[0].real / (1 / u_step + 2)) ** root(len(C3))
    # the eight changes of the three: what commutes with all of them is one, so the eight are alike
    su = SOLVE(keep, [none([unit(nd, a, k) for a in range(nd)] + [np.eye(nd)])])
    vecs = np.array([g.reshape(-1) for g in su]).T
    ads = [np.array([np.linalg.lstsq(vecs, (Xg @ Y - Y @ Xg).reshape(-1), rcond=None)[0].real for Y in su]).T for Xg in su]
    nr = len(su)
    commuting = SOLVE([unit(nr, a, b).real for a in range(nr) for b in range(nr)],
                      [alike([lambda Mx, A=A: Mx + (A @ Mx - Mx @ A) for A in ads])])
    tc = np.diag(abs(S3[0, 0]) / nr * (commuting[0] / commuting[0][0, 0]))

    # ================= the rotations of the frame at the four places ========================================================
    anti = lambda T: -T.conj().T
    split = lambda T: PF @ T @ PF + PC @ T @ PC
    twelve = SOLVE(all_tables(nd), [alike([anti, split]), none([np.eye(nd)])])      # the plane and the three stay apart; the factor common to all five is nothing
    leave_h = SOLVE(twelve, [none([unit(nd, a, h) for a in range(nd)])])              # to which h gives no response
    move_h = SOLVE(twelve, [none(leave_h)])                                           # the first of its own lines that answers: h
    leave_hk = SOLVE(leave_h, [none([unit(nd, a, k) for a in range(nd)])])            # neither h nor k
    move_k = SOLVE(leave_h, [none(leave_hk)])                                         # k and not h: the system's own turn
    whole = SOLVE(all_tables(nd), [alike([anti, lambda T: T.conj()])])                # no line kept: the turns of the five distinctions themselves
    turns_at = [whole, move_h, move_k, leave_hk]                                      # nothing set apart; h; h and k; the three others
    hv, kv = np.eye(nd)[:, h], np.eye(nd)[:, k]
    stays = {m_: abs(TAB_[m_][0, 0]) for m_ in TAB_}                                  # what stays at a meeting of m alike
    stays[1] = 1.0                                                                    # of one alone, all
    alike_things = sorted({1, len(ten), len(leave_hk), len(list(itertools.combinations(C3, 2))),
                           len(SOLVE(whole, [none([unit(nd, a, h) for a in range(nd)])]))})

    def law(d):
        """the same lines at each place (d of the system's own directions set apart)"""
        T_ = turns_at[d]
        # rule 1: a turn that changes nothing of the system's own frame along a line (h; k; the three only as a set)
        # gives no response there: on the ways on along that line the system is found in itself as it was
        CALLS["rule 1"] += 1
        apart_kept = all(np.linalg.norm(PF @ X @ PC) + np.linalg.norm(PC @ X @ PF) < 1e-9 for X in T_)
        left = ([h] if all(np.linalg.norm(X @ hv) < 1e-9 for X in T_) else []) \
            + ([k] if all(np.linalg.norm(X @ kv) < 1e-9 for X in T_) else []) \
            + (list(C3) if apart_kept and all(abs(np.trace(PC @ X)) < 1e-9 for X in T_) else [])
        share = described(rho, np.array([1.0 if line(b) in left else 0.0 for (a, b) in entries]))
        e = e_sign[d]                                                       # rule 2: the exchange of the two on the comparison there
        apart_ = [[], [h], [h, k], list(C3)][d]                             # what is set apart at this place
        h_apart = hv if h in apart_ else 0 * hv
        mass = bool(any(np.linalg.norm(X @ h_apart) > 1e-9 for X in T_))    # the line h, set apart, answers the turns
        if e == 1:
            # it is still found in itself: one detection for the two; and what it finds of itself, the other finds
            t = share
            if len(left) == nd:                                             # every way on is left: in the law itself
                z = half ** d
                s_z = -ret(z, Us).real
                own_side = ITSELF(np.array([[s_z]]), source=np.array([s_z]))[0].real / (nd - (z * z).real)
            else:                                                           # the ways on along h: the turn is its own
                own_side = f
            sol = [(m_, n_) for m_ in sorted(stays) if m_ > 1 for n_ in alike_things
                   if abs(stays[m_] ** 2 * of_n_alike(n_, 1) - own_side) < 1e-12]
            m_lines, n_ = sol[0]
            n_sol = len(sol)
            a = stays[m_lines]
            m = of_n_alike(n_, 1)                                           # the two on the same one of n alike, as the rule returns it
            c = 1.0 if abs(share - 1) < 1e-12 else ITSELF(np.array([[nu * hov / N_E]]), source=np.array([1.0]))[0].real
        else:
            # it finds nothing of itself in the exchange: one detection for each
            n_sol = 1
            if mass:                                                        # it decays: one and the same step
                t = described(rho, one)
                m_lines, n_ = 1, len(ten)
                a = stays[m_lines]
                m = of_n_alike(n_, -1)                                      # the two on different ones of n alike, as the rule returns it
                c = Wret                                                    # that step is one of the steps of a return
            else:                                                           # nothing kept: every way on, a whole return
                t, m_lines, n_ = 1.0, nd, 1
                a = W_one
                m = of_n_alike(n_, 1) + of_n_alike(n_, -1)                  # one state: the two answers are not two; together the whole
                c = 1.0
        # the directions on which the two meet: the lines set apart, closed under the turns of the place
        span_ = np.eye(nd, dtype=complex)[:, apart_]
        while span_.shape[1]:
            grown = np.concatenate([span_] + [X @ span_ for X in T_], axis=1)
            u_g, s_g, _ = np.linalg.svd(grown, full_matrices=False)
            r_g = int((s_g > 1e-9).sum())
            if r_g == span_.shape[1]:
                break
            span_ = u_g[:, :r_g]
        meet = span_.shape[1]
        val = (t ** seen(e) * a * a * m * c) ** root(meet)
        commute = bool(all(np.linalg.norm(X @ Y - Y @ X) < 1e-9 for X in T_ for Y in T_))
        gram_h = np.array([[np.vdot(Xa @ h_apart, Xb @ h_apart).real for Xb in T_] for Xa in T_])
        h_answers = sorted(round(float(w_), 12) for w_ in np.linalg.eigvalsh(gram_h) if w_ > 1e-9)
        on_each = [float(sum(X.conj().T @ X for X in T_)[c_, c_].real) for c_ in C3]
        on_three = float(np.mean(on_each))
        on_three_alike = bool(max(on_each) - min(on_each) < 1e-12)
        return dict(d=d, turns=len(T_), left=len(left), left_lines=list(left), share=share, e=e, mass=mass, t=t, lines=m_lines, a=a, n=n_,
                    m=m, c=c, meet=meet, val=val, n_sol=n_sol, agrees=bool((share > 1e-12) == (e == 1)),
                    commute=commute, h_answers=h_answers, on_three=on_three, on_three_alike=on_three_alike)

    laws = [law(d) for d in range(4)]
    alpha_s, alpha, GFE2, GE2 = laws[3]["val"], laws[2]["val"], laws[1]["val"], laws[0]["val"]
    laws_hold = bool(all(l_["agrees"] and l_["n_sol"] == 1 for l_ in laws)
                     and abs(laws[2]["share"] - cL) < 1e-12                     # the ways on along h, two ways: the turn, and the charge
                     and abs(count(tc, tc, e_sign[3]) - laws[3]["a"] ** 2 * laws[3]["m"]) < 1e-12
                     and laws[3]["on_three_alike"])                             # the eight: the same on each of the three

    # ================= the two systems as ONE system of equations: every quantity an unknown, one call ====================
    J_ = dict(holds=True)
    if joint:
        saved_calls = dict(CALLS)
        cand = [(m_, n_) for m_ in sorted(stays) for n_ in alike_things]             # every number of lines alike with every number of states alike
        nc = len(cand)
        same_of = {n_: of_n_alike(n_, 1) for n_ in alike_things}                    # two of a kind on the same one of n alike, as the rule returns it
        shared = [d for d in range(4) if laws[d]["e"] == 1]                          # the places where the two are found by one detection
        t_of = [l_["t"] for l_ in laws]
        z3 = half ** 3
        s3 = -ret(z3, Us).real
        n_sc = 11
        n_two = n_sc + 4 + len(shared) * nc                                          # the unknowns of the two systems

        def parts_of(y):
            return y[:n_sc], y[n_sc:n_sc + 4], y[n_sc + 4:n_two].reshape(len(shared), nc)

        # ================= THE SYSTEM WITH ITSELF: further unknowns and equations of the same system ======================
        # given by the pair, the walk and the tables, as the rest is.  The comparison of the pair: each of the six
        # directions (the point; the five lines) with itself.  Rule 2: what every common turn of the pair leaves
        Lsix = np.eye(dim2) + sum(np.kron(g_, g_) for g_ in gam)
        kept3 = SOLVE([unit(dim2, a_, b_) for a_ in range(dim2) for b_ in range(dim2)],
                      [alike([lambda Mx, G=np.kron(r_, r_): G @ Mx @ G.conj().T for r_ in turn])], over=complex)
        rg3 = np.random.default_rng(2)
        gen3 = sum(c_ * (X_ + X_.conj().T) for c_, X_ in zip(rg3.standard_normal(len(kept3)), kept3))
        w3, v3 = np.linalg.eigh(gen3)                                                # one member in general position: its values
        groups3 = []
        for i_ in np.argsort(w3):
            if groups3 and abs(w3[i_] - w3[groups3[-1][-1]]) < 1e-7:
                groups3[-1].append(i_)
            else:
                groups3.append([i_])
        ans3 = []
        for g_ in groups3:
            Pr = v3[:, g_] @ v3[:, g_].conj().T
            ans3.append(dict(n=len(g_), L=float(np.real(np.trace(Pr @ Lsix)) / len(g_)),
                             ex=float(np.real(np.trace(Pr @ Pex)) / len(g_)),
                             pts=[j_ for j_, st in enumerate(states) if abs(np.real(np.vdot(st, Pr @ st)) - 1) < 1e-8]))
        at_own = [a_ for a_ in ans3 if x0 in a_["pts"]]                               # at its own point
        two_alike = [a_ for a_ in ans3 if a_["ex"] > 0]                               # two alike in one state: the exchange leaves them
        across = [a_ for a_ in ans3 if a_["ex"] < 0 and x0 not in a_["pts"]]          # across one of its lines: the exchange reverses them
        assert len(ans3) == 3 and len(at_own) == len(two_alike) == len(across) == 1 and all(len(a_["pts"]) == a_["n"] for a_ in ans3)
        n_ans = [at_own[0]["n"], two_alike[0]["n"], across[0]["n"]]
        L_ans = [at_own[0]["L"], two_alike[0]["L"], across[0]["L"]]
        ten_p, five_p = two_alike[0]["pts"], across[0]["pts"]
        ev = lambda Op: float(np.real(np.vdot(Om, Op @ Om)))
        told = [entries[n_] for n_ in others]                                         # the ways on told apart from the system's own
        direct_count = sum(ev(Lsix + np.kron(gam[h], gam[line(b_)])) for (a_, b_) in told)
        D_left = [sum(ev(np.kron(gam[t_], gam[t_])) for t_ in l_["left_lines"]) + (ev(np.eye(dim2)) if l_["left"] == nd else 0.0)
                  for l_ in laws]                                                    # the directions that the turns of a place leave
        d_unit = [d for d in range(4) if laws[d]["e"] == -1 and laws[d]["mass"]][0]   # the one place with a mass: one way on
        d_all = [d for d in range(4) if laws[d]["left"] == nd][0]                     # the place where every line is left
        passes_ = {m_: abs(TAB_[m_][0, 1]) for m_ in TAB_}
        X3 = [np.eye(dim2, dtype=complex), -Pex.astype(complex), -E_Om]
        g3 = np.linalg.eigvalsh(np.array([[np.real(np.trace(x_.conj().T @ y_)) / dim2 for y_ in X3] for x_ in X3]))
        detF0 = float(np.prod(g3 / g3.max()))
        sg = {j_: (1.0 if np.real(np.vdot(states[j_], Lsix @ states[j_])) > 0 else -1.0) for j_ in range(npt)}
        no_h = [j_ for j_ in range(npt) if j_ != x0 and abs(occ[j_][h]) < 1e-9]       # the points with no line h other than the own
        sgn5 = float(np.prod([sg[j_] for j_ in five_p]))
        sgn7 = float(np.prod([sg[j_] for j_ in no_h]))
        A_pts = np.zeros((npt, npt))
        for (i_, s_), (j_, sg_) in nxt.items():
            A_pts[j_, i_] += 1
        G_pts = np.linalg.pinv(nd * np.eye(npt) - A_pts)                             # the inverse of the law on the points
        x_three = x0
        for c_ in C3:
            x_three = nxt[(x_three, c_)][0]                                           # the point that the three others together reach
        q7 = np.eye(npt)[x0] - np.eye(npt)[x_three]
        g7 = float(q7 @ G_pts @ q7)
        A10 = A_pts[np.ix_(ten_p, ten_p)]
        deg10 = float(A10.sum(axis=1)[0])
        contrast_powers = [2 * l_ for l_ in np.round(np.linalg.eigvalsh(deg10 * np.eye(len(ten_p)) - A10), 9) if l_ > 1e-9]
        Gam = np.array([[(np.eye(npt)[x_] - np.eye(npt)[x0]) @ G_pts @ (np.eye(npt)[y_] - np.eye(npt)[x0]) for y_ in ten_p] for x_ in ten_p])
        v6 = np.array([1.0 if abs(occ[x_][h]) < 1e-9 else 0.0 for x_ in ten_p])
        v6 = v6 / np.linalg.norm(v6)
        inv_psi_even = float(len(ten_p) * (v6 @ np.linalg.solve(Gam, v6)))           # the inverse compressed to the pairings: its common value
        l_place = [(nd - d) + d * parity[d] for d in range(4)]                        # the lines kept less the lines reversed at the place
        z_place = [(half ** d) / l_place[d] / u_step for d in range(4)]               # the weight of the place, in steps
        Phi_at = [ret(z_, Us) for z_ in z_place]                                      # the return of the own point with the signs, there
        kept_st = sorted({a_ for (a_, b_) in told})                                   # the states told apart
        n_noh = sum(1 for pr in kept_st if abs(occ[point(pr)][h]) < 1e-9)             # those whose point has no line h
        along_k = sum(1 for (a_, b_) in told if line(b_) == k)
        n_mz, n_wt, n_wp = 34, len(stays), len(passes_)
        n_matter = n_mz + 2 * n_wt + n_wp

        # ================= THE TURNS WITH A MASS: further unknowns and equations of the same system =====================
        # given by the turns, the walk and the law with the signs, as the rest is.  Rule 2: the turns that keep the plane
        # of h and k and the three others apart, the factor common to all five among them; rule 1: those of them to which
        # the line h answers.  d_one: the place where one turn is exchanged and the line h is left (h and k set apart)
        split_kept = SOLVE(all_tables(nd), [alike([anti, split])])
        gram_split = np.array([[np.vdot(Xa @ hv, Xb @ hv).real for Xb in split_kept] for Xa in split_kept])
        n_moved = int((np.linalg.eigvalsh(gram_split) > 1e-9).sum())
        d_one = [d for d in range(4) if laws[d]["e"] == 1 and laws[d]["left"] < nd][0]
        y2_other = float(np.mean([Dw[c_] for c_ in C3]) / Dw[h])                    # the ways on told apart along another line, over those along h
        n_weak = 9

        # ================= THE TWO POINTS WITHOUT COLOUR ON WHICH THE ONE TURN HAS THE FACTOR 0: further unknowns ==========
        # given by the turns, the pair, the walk and the law, as the rest is: the turns that keep the split to which h
        # does not answer (leave_h; the factor common to all five apart); the comparison beyond the own point over that
        # at the own point; the law on the points, det(1 + (m - 1) u^2 - u A), on the patterns of the answer across one
        # line (the value of A that comes as often as that answer has points), a quarter turn on, and the two
        # quadratures of its root
        d_none = [d for d in range(4) if laws[d]["e"] == -1 and not laws[d]["mass"]][0]   # the place where nothing is set apart
        a_vals = np.round(np.linalg.eigvalsh((A_pts + A_pts.T) / 2), 9)
        a_across = [float(a_) for a_ in sorted(set(a_vals)) if int((a_vals == a_).sum()) == n_ans[2]]
        assert len(a_across) == 1
        u_q = u_step * half                                                           # the size of a step a quarter turn on
        k_across = 1 + (nd - 1) * u_q ** 2 - a_across[0] * u_q
        root_across = np.sqrt(complex(k_across))
        rho_q = float((root_across.imag / root_across.real) ** 2)
        k_even = [complex(1 + (nd - 1) * (u_step * half ** d) ** 2 - a_across[0] * (u_step * half ** d)) for d in range(4) if parity[d] == 1]
        even_real = bool(all(abs(k_.imag) < 1e-12 and k_.real > 0 for k_ in k_even))   # at the even places the root has one quadrature
        n_neutral = 4

        # ================= FIVE MORE THINGS WITH NO HELD LINE: further unknowns and equations of the same system ==========
        # given by the walk, as the rest is: rule 2 with the change as the exchange on the pairs at the ten alone, the
        # pairs at the five eliminated exactly and the pairs at the own point left out: the size of a step there, in
        # units of the size on the whole shape; and the returns a quarter turn on, taken whole
        Ur_ = np.real(U)
        F_pairs = [pr for pr in range(npair) if point(pr) in ten_p]
        L_pairs = [pr for pr in range(npair) if point(pr) in five_p]
        A_ten = Ur_[np.ix_(F_pairs, F_pairs)] + Ur_[np.ix_(F_pairs, L_pairs)] @ np.linalg.solve(
            np.eye(len(L_pairs)) - Ur_[np.ix_(L_pairs, L_pairs)], Ur_[np.ix_(L_pairs, F_pairs)])
        y_ten = float(min(u_.real for u_, v_ in ITSELF(A_ten) if u_.real > 0))
        chi_q = 1 / (1 - back_i)
        n_five = 5

        # ================= THE THINGS THAT HOLD STEPS APART (two ends, the reversed record): further unknowns ==============
        # given by the walk, the pair and the law, as the rest is.  A thing sets steps of the system apart with a strength
        # S: a TURN along a line (the ways on along it) or a HOLD on a line (the ways on that leave a point holding it);
        # existing on the walk so weighted returns the size of a step there, and the logarithm of that size over the size
        # on the free walk is the motion of the zero.  The strengths are the system's own five numbers of the place where
        # every line is left (lu, ld, ls, lc, lbm: k0, h0, h1, k1, h2), on ONE scale; the forms of the readings are the
        # fused text's (its register), as the three functionals of the long account are b13's
        Bw = np.zeros((npair, npair))
        for (a_, b_) in entries:
            Bw[b_, a_] = 1.0                                                          # the ways on: to the pair b from the pair a
        assert np.allclose(np.real(U), Bw * u_step) and int(Bw.sum()) == ne
        holds_ = lambda x_, q_: abs(occ[x_][q_]) > 1e-9                               # the point x holds the line q
        c_a, c_c = C3[0], C3[-1]                                                      # two of the three others

        def ways(test):
            Mk = np.zeros((npair, npair))
            for (a_, b_) in entries:
                if test(a_, b_):
                    Mk[b_, a_] = 1.0
            return Mk

        T_h = ways(lambda a_, b_: line(b_) == h)                                      # a turn along h: the ways on along h
        H_h = ways(lambda a_, b_: holds_(point(a_), h))                               # a hold on h: the ways on that leave a point holding h
        H_a = ways(lambda a_, b_: holds_(point(a_), c_a))                             # a hold on one of the three others

        def classes(Bm_, labels):
            """the walk on classes of its states: the ways on from one state of a class into each class, the same from
            every state of that class (or it stops)"""
            keys = sorted(set(labels))
            rows_ = [np.array([lb == c_ for lb in labels], dtype=float) for c_ in keys]
            Cq = np.zeros((len(keys), len(keys)))
            for j_, c_ in enumerate(keys):
                cols = np.array([[r_ @ Bm_[:, a_] for r_ in rows_] for a_ in range(len(labels)) if labels[a_] == c_])
                assert np.allclose(cols, cols[0])
                Cq[:, j_] = cols[0]
            return keys, Cq

        top = lambda Q_: float(np.max(np.linalg.eigvals(Q_).real))                    # existing on a walk: the largest value returned
        cl_ = lambda x_, m_=60.0: float(min(m_, max(-m_, x_))) if np.isfinite(x_) else m_   # a strength that a start has thrown far stays a number
        kT, CT = classes(Bw, [line(pr) == h for pr in range(npair)])
        kH, CH = classes(Bw, [(holds_(point(pr), h), line(pr) == h) for pr in range(npair)])
        free_ = top(CT)                                                               # nothing held: 1/(the size of a step)
        wT = lambda v_: np.array([np.exp(-v_) if c_ else 1.0 for c_ in kT])
        wH = lambda S_: np.array([np.exp(-S_) if c_[0] else 1.0 for c_ in kH])
        assert abs(free_ * u_step - 1) < 1e-12 and abs(top(CT * wT(0.3)[:, None]) - top(Bw * np.exp(-0.3 * T_h))) < 1e-10 \
            and abs(top(CH * wH(0.3)[None, :]) - top(Bw * np.exp(-0.3 * H_h))) < 1e-10 and int(T_h.sum()) * nd == ne and int(H_h.sum()) * 2 == ne

        @functools.lru_cache(maxsize=None)
        def turn_zero(v_):
            return float(np.log(free_ / top(CT * wT(v_)[:, None])))

        @functools.lru_cache(maxsize=None)
        def hold_zero(S_):
            return float(np.log(free_ / top(CH * wH(S_)[None, :])))

        go_h = [pr for pr in range(npair) if point(pr) != x0 and line(pr) != h]       # off the own point, free to go on along h
        mu_ = sum(1 for pr in go_h if holds_(point(pr), h)) / len(go_h)               # those at a point that holds h

        def together(s_, t_):
            """two ends turning along h together: the two modes of their meeting, each on its own copy of the step"""
            off = np.sqrt(mu_ * abs(s_ * t_))
            return sum(turn_zero(cl_(float(l_))) for l_ in np.linalg.eigvalsh(np.array([[s_, off], [off, t_]])))

        twin = lambda S_: float(np.sum(np.abs(np.linalg.eigvals(np.array([[0.0, -np.exp(-S_ / 2) / 2], [np.exp(-S_ / 2) / 2, (nd - 2) * u_step]])))))
        q1_ = np.eye(npt)[nxt[(x0, c_a)][0]] - np.eye(npt)[x0]
        r_net = float(q1_ @ G_pts @ q1_)                                              # the law on the points between two points one line apart
        n8 = laws[d_all]["n"]                                                         # the turns of the place where every line is left
        n_h_told = sum(1 for (a_, b_) in told if line(b_) == h)                       # the ways on told apart along h
        stays3 = stays[len(C3)]

        def colour_root(pC_):
            Kc = np.zeros((1 + n8, 1 + n8)); Kc[0, 0] = 1.0
            Kc[0, 1:] = Kc[1:, 0] = np.sqrt(abs(pC_) / n8)
            return float(np.linalg.eigvalsh(Kc)[-1])

        # the walk that remembers the last two lines, the continuation p, h, p left out; the signed return on the own
        # states with the line h; its classes
        mem = [(x_, p_, t_) for x_ in range(npt) for p_ in range(nd) for t_ in range(nd) if p_ != t_]
        mix = {s_: i_ for i_, s_ in enumerate(mem)}
        Bm = np.zeros((len(mem), len(mem)))
        Bs = np.zeros((len(mem), len(mem)))
        for (x_, p_, t_) in mem:
            for s_ in range(nd):
                if s_ != t_ and not (t_ == h and s_ == p_):
                    y_, sg_ = nxt[(x_, s_)]
                    Bm[mix[(y_, t_, s_)], mix[(x_, p_, t_)]] = 1.0
                    Bs[mix[(y_, t_, s_)], mix[(x_, p_, t_)]] = sg_
        rho_m = top(Bm)
        own_h = [mix[(x0, p_, h)] for p_ in range(nd) if p_ != h]
        A_hh = np.linalg.inv(np.eye(len(mem)) - Bs / rho_m)[np.ix_(own_h, own_h)]
        j_unit = float(np.ones(len(own_h)) @ np.linalg.solve(A_hh, np.ones(len(own_h))) / len(own_h))
        kM, CM = classes(Bm, [(holds_(x_, h), t_ == h) for (x_, p_, t_) in mem])

        @functools.lru_cache(maxsize=None)
        def kept_zero(S_, j_):
            Q_ = CM * np.array([np.exp(-S_) if c_[0] else 1.0 for c_ in kM])[None, :] / np.array([1 + j_ if c_[1] else 1.0 for c_ in kM])[:, None]
            return float(np.log(free_ / top(Q_)))

        # the same memory on the twenty (line before, line) alone, the generators of the frame on its steps: what the
        # remembered walk returns between two points, over the free walk's
        pt20 = [(p_, t_) for p_ in range(nd) for t_ in range(nd) if p_ != t_]
        i20 = {s_: i_ for i_, s_ in enumerate(pt20)}
        n20, dg = len(pt20), gam[0].shape[0]
        D20 = np.zeros((n20, n20)); D20f = np.zeros((n20, n20))
        Dg = np.zeros((n20 * dg, n20 * dg), dtype=complex)
        for (p_, t_) in pt20:
            for s_ in range(nd):
                if s_ != t_:
                    D20f[i20[(t_, s_)], i20[(p_, t_)]] = 1.0
                    if not (t_ == c_c and s_ == p_):
                        D20[i20[(t_, s_)], i20[(p_, t_)]] = 1.0
                        Dg[i20[(t_, s_)] * dg:(i20[(t_, s_)] + 1) * dg, i20[(p_, t_)] * dg:(i20[(p_, t_)] + 1) * dg] = gam[s_]
        Rg = np.linalg.inv(np.eye(n20 * dg) - Dg / top(D20))
        R20 = np.array([[np.trace(Rg[i_ * dg:(i_ + 1) * dg, j_ * dg:(j_ + 1) * dg]).real / dg for j_ in range(n20)] for i_ in range(n20)])
        I_c = [i20[(p_, c_c)] for p_ in range(nd) if p_ != c_c]
        R_cc_inv = np.linalg.inv(R20[np.ix_(I_c, I_c)])
        evens = [y_ for r_ in range(2, nd + 1, 2) for y_ in itertools.combinations(range(nd), r_)]
        sgn_y = lambda y_: np.array([-1.0 if t1 in y_ else 1.0 for (p1, t1) in pt20])[:, None]   # the sign of the line taken, on each step
        Qy = [D20 * sgn_y(y_) for y_ in evens]
        Ty0 = [float(np.ones(n20) @ np.linalg.solve(np.eye(n20) - D20f * sgn_y(y_) / free_, np.ones(n20))) for y_ in evens]
        chi_ = lambda y_, x_: (-1.0) ** sum(1 for q_ in y_ if holds_(x_, q_))
        x_gc = nxt[(x0, c_c)][0]
        x_ac = [x_ for x_ in range(npt) if [q_ for q_ in range(nd) if holds_(x_, q_)] == sorted((c_a, c_c))][0]
        d_own = [(chi_(y_, x0) - chi_(y_, x_gc)) ** 2 for y_ in evens]
        d_face = [(chi_(y_, x_ac) - chi_(y_, x_gc)) ** 2 for y_ in evens]

        @functools.lru_cache(maxsize=None)
        def kept_factors(beta_):
            A_ = np.eye(n20)
            A_[np.ix_(I_c, I_c)] += beta_ * R_cc_inv
            rs = top(np.linalg.solve(A_, D20))
            Ty = [float(np.ones(n20) @ np.linalg.solve(A_ - Q_ / rs, np.ones(n20))) for Q_ in Qy]
            return (float(A_[np.ix_(I_c, I_c)].sum() / len(I_c)) - 1,
                    float(sum(d_ * t_ for d_, t_ in zip(d_own, Ty)) / sum(d_ * t_ for d_, t_ in zip(d_own, Ty0))),
                    float(sum(d_ * t_ for d_, t_ in zip(d_face, Ty)) / sum(d_ * t_ for d_, t_ in zip(d_face, Ty0))))

        # three pairs joined at the own point: the hold on one of the three others, its regular part at two faces
        at_ = lambda x_: np.array([1.0 if point(pr) == x_ else 0.0 for pr in range(npair)])
        x_F = [x_ for x_ in range(npt) if [q_ for q_ in range(nd) if holds_(x_, q_)] == sorted((h, k))][0]
        x_ha = [x_ for x_ in range(npt) if [q_ for q_ in range(nd) if holds_(x_, q_)] == sorted((h, c_a))][0]

        def regular(W_):
            w_, V_ = np.linalg.eig(W_)
            wl, Vl = np.linalg.eig(W_.T)
            v_, l_ = np.real(V_[:, int(np.argmax(w_.real))]), np.real(Vl[:, int(np.argmax(wl.real))])
            P_ = np.outer(v_, l_) / (l_ @ v_)
            rho_ = float(np.max(w_.real))
            return rho_, P_, np.linalg.inv(np.eye(len(W_)) - W_ / rho_ + P_) - P_

        G_free = regular(Bw)[2]

        @functools.lru_cache(maxsize=None)
        def joined(s3_):
            rho_, P_, G_ = regular(Bw * np.exp(-s3_ * H_a))
            g_ = [float(((d_ @ (G_ + P_ / 2) @ d_) - 2) / ((d_ @ G_free @ d_) - 2)) for d_ in (at_(x_F) - at_(x0), at_(x_ha) - at_(x0))]
            return float(np.log(free_ / rho_)), g_[0], g_[1]

        HELD_ = ["q002", "q005", "q011", "q016", "q057", "x007", "x013", "x018", "x009", "x015", "x020", "q024", "d083", "d084", "d086", "d088"]
        n_held = 2 + len(HELD_)

        def held_of(ss, jm, lg_, f_, zm):
            """what the things of two ends in the reversed record return, in units of the system (a name with q: a square)"""
            ldF, Rp = zm[1], zm[6]
            ld, ls, lbm, lu, lc, lpi = zm[27], zm[28], zm[29], zm[30], zm[31], zm[33]
            Lo = L_ans[0]
            al_ = np.exp(cl_(lg_[d_one]))
            pC = np.exp(cl_(2 * lg_[d_all]))
            x1q = np.exp(cl_(2 * lpi)) / (Rp * Rp + 1e-12)                           # two units exchanged at the own point, over the system, squared
            S = [cl_(ss * np.exp(cl_(l_ - ld)), 400.0) for l_ in (lu, ld, ls, lc, lbm)]   # k0, h0, h1, k1, h2
            D_ = np.pi * al_ / (N * (1 + al_ * g7 * back_i))                          # the one turn's contact, in squares
            C0 = np.exp(-cl_(ldF) * n_h_told / ne) - stays3                           # the count of a held line
            sg = [twin(cl_(s_)) for s_ in S]
            In = [s_ * stays3 / np.sqrt(sg[0] * sg[1]) for s_ in sg]                  # what an end brings in
            X = [colour_root(pC) * i_ for i_ in In]
            Uc = [np.sqrt(x_ * x_ + abs(D_)) - x_ for x_ in X]
            jm_, F0, F2 = kept_factors(float(pC / n8))
            J = lambda i_, j_: together(S[i_], S[j_])
            dl, gF, gha = joined(cl_(S[2]))
            c_l = abs(np.exp(-dl) * gF) + 1e-300
            A3 = Lo * J(2, 2) * np.exp(dl) * gha
            w3 = np.array([np.sqrt(c_l), np.sqrt(c_l), np.sqrt(mu_ / c_l)])
            lam3 = np.linalg.eigvalsh(np.diag([x1q, x1q, A3]) + (Lo * g7 / n8) * np.outer(w3, w3))
            Lh = lambda i_, j_: hold_zero(cl_(S[i_] + S[j_]))
            Lk = lambda i_, j_: kept_zero(cl_(S[i_] + S[j_]), cl_(jm, 0.5))
            v = dict(scale=Lo * J(0, 1) - x1q, j320=float(pC / n8) * j_unit, j20=jm_, S=S, F0=F0, F2=F2, In=In, al=al_, pC=pC, x1q=x1q, C0=C0, D=D_, jm=jm,
                     q002=x1q + D_, q005=Lo * J(0, 2) + (1 + (1 - f_) ** 2) * D_, q011=Lo * J(1, 2), q016=lam3[1], q057=lam3[2],
                     x007=C0 + Lh(3, 0) - r_net * X[0], x013=C0 + Lh(3, 1) - r_net * X[1] + Uc[1], x018=C0 + Lh(3, 2) - r_net * X[2] + Uc[2],
                     x009=C0 + Lk(4, 0) - r_net * X[0] * F0 + Uc[0], x015=C0 + Lk(4, 1) - r_net * X[1] * F0, x020=C0 + Lk(4, 2) - r_net * X[2] * F2,
                     q024=(C0 + Lk(3, 4)) ** 2 + D_)
            rt = lambda q_: np.sqrt(abs(q_))
            v.update(d083=rt(v["q002"]) - rt(x1q), d084=rt(v["q011"]) - rt(v["q005"]), d086=v["x013"] - v["x007"], d088=v["x015"] - v["x009"])
            return v

        def held_apart(z, lg_, f_, zm):
            """two ends in the reversed record: the scale of the strengths (the two turning modes at the own point have the
            zero of the exchange of two units), the signed return of the remembered walk in its two descriptions, and the
            rows, each unknown alone in its own equation"""
            v = held_of(z[0], z[1], lg_, f_, zm)
            return [v["scale"], z[1] - v["j320"], z[1] - v["j20"]] + [z[2 + i_] - v[n_] for i_, n_ in enumerate(HELD_)]

        # ================= TWO ENDS IN THE ALIGNED RECORD: further unknowns and equations of the same system ===============
        # given by the walk, the pair and the law on the points, as the rest is.  The base is existing on the pairs at the
        # ten alone (b17's row); an end that turns rides along h; an end that holds is a hold on one of the three others
        # with the other end turning along another of them, its return on two points; two ends that hold are one hold on h
        # at whose own size of a step the ten are visited.  The forms of the readings are the fused text's (its register)
        H_c = ways(lambda a_, b_: holds_(point(a_), c_c))                             # a hold on another of the three others
        T_a = ways(lambda a_, b_: line(b_) == c_a)                                    # a turn along one of them
        x_hc = [x_ for x_ in range(npt) if [q_ for q_ in range(nd) if holds_(x_, q_)] == sorted((h, c_c))][0]
        v_two = at_(x_hc) + at_(nxt[(x0, h)][0])                                      # the states at the point (h, c) and at the point one line h away
        e_pt = lambda x_: np.eye(npt)[x_]
        xi_ = 1 / (1 + float((e_pt(x_hc) - e_pt(nxt[(x_hc, k)][0])) @ G_pts @ (e_pt(x_hc) - e_pt(nxt[(x_hc, c_a)][0]))))   # two steps out of one face

        @functools.lru_cache(maxsize=None)
        def held_and_turned(Si_, Sj_):
            """a hold on one line and a turn along another on one walk: the motion of its zero, and what it returns on the two points"""
            W_ = Bw * np.exp(-Si_ * H_c - Sj_ * T_a)
            w_, V_ = np.linalg.eig(W_)
            wl, Vl = np.linalg.eig(W_.T)
            r_, l_ = np.real(V_[:, int(np.argmax(w_.real))]), np.real(Vl[:, int(np.argmax(wl.real))])
            return float(np.log(free_ / np.max(w_.real))), float((v_two @ r_) * (l_ @ v_two) / (l_ @ r_) / nd)

        resid_free = held_and_turned(0.0, 0.0)[1]
        F_st = [pr for pr in range(npair) if point(pr) in ten_p]
        L_st = [pr for pr in range(npair) if point(pr) in five_p]

        @functools.lru_cache(maxsize=None)
        def face_pole(s_, u_):
            """the visits of the ten on one excursion from the own point, on the walk with a hold of strength s on h, at
            the size u of a step: the logarithm of the size at which they come again and again"""
            W_ = Bw * np.exp(-s_ * H_h)
            K_ = u_ * W_[np.ix_(F_st, F_st)] + u_ ** 2 * W_[np.ix_(F_st, L_st)] @ np.linalg.solve(
                np.eye(len(L_st)) - u_ * W_[np.ix_(L_st, L_st)], W_[np.ix_(L_st, F_st)])
            return float(-np.log(top(K_)))

        face_of = lambda two_: [x_ for x_ in range(npt) if [q_ for q_ in range(nd) if holds_(x_, q_)] == sorted(two_)][0]
        Uf = np.zeros((len(ten_p), len(C3)))
        for j_, c_ in enumerate(C3):                                                  # the pairings of the four lines beside h
            for two_ in ((k, c_), tuple(t_ for t_ in C3 if t_ != c_)):
                Uf[ten_p.index(face_of(two_)), j_] = 1 / np.sqrt(2)
        K_F = len(ten_p) * Uf.T @ np.linalg.solve(Gam, Uf)
        g_F = 1 + float(np.ones(len(C3)) @ np.linalg.solve(K_F, np.ones(len(C3))) / len(C3))   # the gain on the three pairings
        assert abs(face_pole(0.0, u_step) - np.log(y_ten)) < 1e-10

        ALIGNED_ = ["x056", "x017", "x006", "x012", "x008", "x019", "x010", "x021", "x025",
                    "d061", "d062", "d063", "d064", "d066", "d067", "d068", "d071", "d085"]
        n_aligned = len(ALIGNED_)

        def aligned_of(vh, lrho, return_terms=False):
            """what the things of two ends in the aligned record return, in units of the system"""
            S, In, Lo = vh["S"], vh["In"], L_ans[0]
            rf = np.exp(cl_(lrho))                                                    # existing on the ten alone: b17's row
            Aq = Lo * xi_ / (2 * rf)
            ride = turn_zero(cl_(S[2]))
            dD = together(S[1], S[2]) - together(S[0], S[2])

            def one_holder(i_, j_):
                w_j, R_j = held_and_turned(cl_(S[i_]), cl_(S[j_]))
                H_i = hold_zero(cl_(S[i_]))
                if j_ == 2:
                    v_ = w_j - H_i
                else:
                    v_ = (1 if j_ == 1 else -1) * (held_and_turned(cl_(S[i_]), cl_(S[1]))[0] - held_and_turned(cl_(S[i_]), cl_(S[0]))[0]) / 2
                return rf + H_i + Aq * v_ + In[j_] * R_j / (1 + g7 if j_ == 2 else 1.0) + vh["al"] * r_net

            def two_holders(i_, j_):
                s_ = cl_(S[i_] + S[j_])
                d_ = hold_zero(s_)
                z_ = face_pole(s_, float(np.exp(d_) * u_step))
                return g_F * np.sqrt(abs(Lo * z_)) + d_ + stays3 * (1 + vh["pC"]) * np.exp(-s_ / 2) * resid_free

            a = dict(x056=np.sqrt(rf * rf + Lo * g7 / n8 * 2 / npt), x017=rf + Aq * together(S[2], S[2]),
                     x006=rf + Aq * (ride - dD / 2), x012=rf + Aq * (ride + dD / 2),
                     x008=one_holder(3, 0), x019=one_holder(3, 2), x010=(one_holder(4, 0) + one_holder(4, 1)) / 2, x021=one_holder(4, 2),
                     x025=two_holders(3, 4), locked=[face_pole(cl_(S[i_] + S[j_]), float(np.exp(hold_zero(cl_(S[i_] + S[j_]))) * u_step)) for i_, j_ in ((3, 3), (3, 4), (4, 4))])
            rt = lambda q_: np.sqrt(abs(q_))
            a.update(d061=rf - rt(vh["x1q"]), d062=a["x006"] - rt(vh["q005"]), d063=a["x012"] - rt(vh["q011"]), d064=a["x008"] - vh["x007"],
                     d066=a["x019"] - vh["x018"], d067=a["x010"] - vh["x009"], d068=a["x021"] - vh["x020"], d071=a["x025"] - rt(vh["q024"]),
                     d085=a["x012"] - a["x006"])
            return locals() if return_terms else a

        def aligned_apart(z, vh, lrho):
            a = aligned_of(vh, lrho)
            return [z[i_] - a[n_] for i_, n_ in enumerate(ALIGNED_)]

        # ================= THREE ENDS: further unknowns and equations of the same system =====================================
        # given by the walk, the pair and the law on the points, as the rest is.  Read where h and k are set apart (a pair
        # of the three reversed, or aligned beside the third) or where the three others are (all three aligned); sealed at
        # the own point.  An end that holds is a hold on h, the count the ten against the system over the told ways on
        # along h (and along k); the three aligned are holds of the middle strength on the three others, the common face
        # counted once; a family of members that differ by the side of a low end has one base, by one condition on the
        # sum of their logarithms.  The forms of the readings are the fused text's (its register)
        cross_ = float((e_pt(x_hc) - e_pt(nxt[(x_hc, k)][0])) @ G_pts @ (e_pt(x_hc) - e_pt(nxt[(x_hc, c_a)][0])))   # two steps out of one face
        lines_at = lambda x_: [q_ for q_ in range(nd) if holds_(x_, q_)]

        def colour_ways(m_, once):
            Mk = np.zeros((npair, npair))
            for (a_, b_) in entries:
                c_ = sum(1 for q_ in C3[:m_] if holds_(point(a_), q_))
                Mk[b_, a_] = c_ - (1 if (once and len(lines_at(point(a_))) == 2 and c_ == 2) else 0)   # a common face is counted once
            return Mk

        C_once = {m_: colour_ways(m_, True) for m_ in (1, 2, 3)}
        C_all2 = colour_ways(2, False)
        e_two = at_(x_ha) + at_(nxt[(x_ha, h)][0])                                    # the states at the point (h, a) and at the point one line h from it

        @functools.lru_cache(maxsize=None)
        def colour_walk(S_, m_):
            """the middle strength held on m of the three others: the motion of the zero, and what the walk returns on the two points"""
            W_ = Bw * np.exp(-S_ * C_once[m_])
            w_, V_ = np.linalg.eig(W_)
            wl, Vl = np.linalg.eig(W_.T)
            r_, l_ = np.real(V_[:, int(np.argmax(w_.real))]), np.real(Vl[:, int(np.argmax(wl.real))])
            return float(np.log(free_ / np.max(w_.real))), float((e_two @ r_) * (l_ @ e_two) / (l_ @ r_) / nd)

        @functools.lru_cache(maxsize=None)
        def colour_all(S_):
            return float(np.log(free_ / top(Bw * np.exp(-S_ * C_all2))))

        @functools.lru_cache(maxsize=None)
        def pair_held_one_turns(SQ_, Sq_):
            return float(np.log(free_ / top(Bw * np.exp(-2 * SQ_ * H_a - Sq_ * T_h))))

        twin_t = lambda S_: float(max((m_.imag / abs(m_)) ** 2 for m_ in np.linalg.eigvals(np.array([[0.0, -np.exp(-S_ / 2) / 2], [np.exp(-S_ / 2) / 2, (nd - 2) * u_step]]))))
        # the visits of the ten and of the five on one excursion from the own point: their covariance
        off_ = [pr for pr in range(npair) if point(pr) != x0]
        Gv = np.linalg.inv(np.eye(len(off_)) - (Bw.T * u_step)[np.ix_(off_, off_)])
        mu_v = np.array([Bw[pr, pid(x0, h)] * u_step for pr in off_]) @ Gv
        ind_ = [np.array([1.0 if point(pr) in ten_p else 0.0 for pr in off_]), np.array([1.0 if point(pr) in five_p else 0.0 for pr in off_])]
        cov_v = np.array([[mu_v @ (a_ * (Gv @ b_) + b_ * (Gv @ a_) - a_ * b_) - (mu_v @ a_) * (mu_v @ b_) for b_ in ind_] for a_ in ind_])
        visit_11 = float(np.linalg.inv(cov_v)[0, 0])

        THREE_ = ["x034", "x030", "x033", "x050", "x042", "x051", "x037", "x036", "x040", "x039", "x045", "x044", "x048", "x047", "x054", "x055", "x049",
                  "d078", "d079", "d080", "d081", "d082",
                  "x032", "x041", "x052", "x035", "x038", "x043", "x046", "x053", "d058", "d059", "d060", "d072", "d073", "d074", "d075", "d076", "d089", "d090", "d091"]
        n_three = 4 + len(THREE_)

        def three_of(vh, tb, lRn, ldF, return_terms=False):
            """what the things of three ends return, in units of the system; tb: the logarithms of the four family bases"""
            S, In, Lo, al = vh["S"], vh["In"], L_ans[0], vh["al"]
            r = np.exp(cl_(lRn))                                                      # the ten against the system
            P = lambda n_: r * np.exp(-cl_(ldF) * n_ / ne)                            # the count on n told ways on
            n60, n119 = n_h_told, n_h_told + along_k
            Dz = [hold_zero(cl_(s_)) for s_ in S]                                     # each end held on a line: the motion of the zero
            sg = [twin(cl_(s_)) for s_ in S]
            Nf = [In[0], In[1]] + [stays3 * (sg[i_] + twin_t(cl_(S[i_]))) / np.sqrt(sg[0] * sg[1]) + Dz[i_] for i_ in (2, 3, 4)]   # the full clock of an end
            vv = [stays3 / n_ for n_ in Nf]
            As = stays3 * cross_
            bR = -stays3 * (vh["pC"] / n8) / (1 + g7)                                 # the return of an end of the last layer
            (d1, j1), (d2, j2), (d3, _) = colour_walk(cl_(S[2]), 1), colour_walk(cl_(S[2]), 2), colour_walk(cl_(S[2]), 3)
            sp_ = {0: 1.0, 1: np.exp(d1), 2: np.exp(colour_all(cl_(S[2])) - d1)}      # a spectator of the middle strength: the walk before over the walk with it
            eF = al * visit_11
            D_odd = np.pi * al / (N * (1 + al * g7 * back_i))
            U = lambda n_, q_: P(n_) + Dz[q_] - 1 / (n_ * (stays3 + Dz[q_]))          # one end held on h, one of n ticks passed to its standing clock
            Oq = lambda q_: -Dz[q_] / (n60 * (stays3 + Dz[q_]) * (stays3 + Dz[2]))
            Fm = {1: j1 * Nf[2], 2: j2 * Nf[2] + Dz[2]}

            def spin(i_, j_, q_):
                """the pair (i, j) beside the third end q: the sum of the two coefficients, at departure and on arrival"""
                m_ = (i_ == 2) + (j_ == 2)
                a = {e_: As * vv[e_] * vv[q_] * (r if (q_ in (2, 3) and e_ != q_) else 1.0) for e_ in (i_, j_)}
                c = [a[e_] * (sp_[m_] if o_ == 2 else 1.0) for e_, o_ in ((i_, j_), (j_, i_))]
                if q_ in (3, 4) and m_ > 0:
                    ct = [(As * In[2] * (r if q_ == 3 else 1.0) / Dz[q_]) if e_ == 2 else a[e_] for e_ in (i_, j_)]
                else:
                    ct = c
                return sum(c), sum(ct)

            components = {}
            def mean2(key, fn):
                pair = fn(0), fn(1)
                components[key] = pair
                return sum(pair) / 2
            Z = [len(C3) * g7 * np.exp(d_) for d_ in (0.0, d1, d2, d3)]               # the three aligned, 0 to 3 of the three others held
            Y1, Y2, V1, V2 = [np.exp(cl_(t_)) for t_ in tb]
            lr = cl_(lRn)
            fam1 = [Y1, Y1 * r ** 2, Y1 * r ** 4 + 2 * eF]
            fam2 = [Y2, Y2 * r ** 3 + 2 * eF]
            lev1 = [Z[1] - 3 * spin(i_, j_, 2)[0] for i_, j_ in ((0, 0), (0, 1), (1, 1))]
            lev2 = [Z[2] - 3 * spin(2, 2, q_)[0] for q_ in (0, 1)]
            dt = turn_zero(cl_(S[1])) - turn_zero(cl_(S[0]))
            odd1 = [V1, V1 * np.exp(dt), np.sqrt(V1 * V1 * np.exp(4 * dt) + 2 * D_odd)]
            odd2 = [V2, np.sqrt(V2 * V2 * np.exp(2 * dt) + 2 * D_odd)]
            lg = lambda x_: np.log(abs(x_) + 1e-300)
            t = dict(bases=[sum(lg(x_) for x_ in fam1) - sum(lg(x_) for x_ in lev1), sum(lg(x_) for x_ in fam2) - sum(lg(x_) for x_ in lev2),
                            sum(lg(x_) for x_ in odd1) - 3 * lg(Z[1]), sum(lg(x_) for x_ in odd2) - 2 * lg(Z[2])],
                     x034=P(n60), x030=fam1[0], x033=fam1[1], x050=fam1[2], x042=fam2[0], x051=fam2[1],
                     x037=U(n60, 3), x036=U(n119, 3) - 2 * spin(0, 1, 3)[0], x040=U(n60, 4), x039=U(n119, 4) + bR - 2 * spin(0, 1, 4)[0],
                     x045=U(n119, 3) + Oq(3), x044=mean2("x044", lambda l_: U(n119, 3) + Fm[1] - 2 * spin(l_, 2, 3)[0]),
                     x048=U(n119, 4) + Oq(4), x047=mean2("x047", lambda l_: U(n119, 4) + Fm[1] + bR - 2 * spin(l_, 2, 4)[0]),
                     x054=U(n119, 3) + Fm[2] - 2 * spin(2, 2, 3)[0], x055=U(n119, 4) + Fm[2] + bR - 2 * spin(2, 2, 4)[0],
                     x049=P(n119) + pair_held_one_turns(cl_(S[3]), cl_(S[0])) + r_net * In[0],
                     x032=Z[1], x041=Z[2], x052=Z[3],
                     x035=U(n119, 3) - 2 * spin(0, 1, 3)[0] + 3 * spin(0, 1, 3)[1], x038=U(n119, 4) + bR - 2 * spin(0, 1, 4)[0] + 3 * spin(0, 1, 4)[1],
                     x043=mean2("x043", lambda l_: U(n119, 3) + Fm[1] - 2 * spin(l_, 2, 3)[0] + 3 * spin(l_, 2, 3)[1]),
                     x046=mean2("x046", lambda l_: U(n119, 4) + bR + Fm[1] - 2 * spin(l_, 2, 4)[0] + 3 * spin(l_, 2, 4)[1]),
                     x053=U(n119, 3) + Fm[2] - 2 * spin(2, 2, 3)[0] + 3 * spin(2, 2, 3)[1],
                     d078=r - 1, d058=Z[0] - (1 + r) / 2,
                     d072=3 * spin(0, 1, 3)[1], d073=3 * spin(0, 1, 4)[1], d074=3 * mean2("d074", lambda l_: spin(l_, 2, 3)[1]), d075=3 * mean2("d075", lambda l_: spin(l_, 2, 4)[1]),
                     d076=3 * spin(2, 2, 3)[1], d089=odd1[2] - odd1[0], d090=odd1[1] - odd1[0], d091=odd2[1] - odd2[0],
                     zeros=[d1, d2, d3, colour_all(cl_(S[2]))], poles=[j1, j2], bases_v=[Y1, Y2, V1, V2])
            U2 = lambda n_, T_, q_: P(n_) + hold_zero(cl_(T_)) - 1 / (n_ * (stays3 + Dz[q_]))   # the holds of a thing on one line h: their strengths added
            Lmix = lambda Q_, q_: P(n119) + pair_held_one_turns(cl_(S[Q_]), cl_(S[q_])) + r_net * In[q_]
            t.update(K59=Lmix(3, 0) + 3 * spin(3, 3, 0)[0], K60=Lmix(3, 2), K61=Lmix(3, 2) + 3 * spin(3, 3, 2)[0],
                     K62=U2(n119, 3 * S[3], 3) + spin(3, 3, 3)[0],
                     K70=U(n119, 4) + Fm[2] + bR - 2 * spin(2, 2, 4)[0] + 3 * spin(2, 2, 4)[1],
                     K71=Lmix(4, 0), K72=Lmix(4, 0) + 3 * spin(4, 4, 0)[0], K73=Lmix(4, 2), K74=Lmix(4, 2) + 3 * spin(4, 4, 2)[0],
                     K75=U2(n119, 3 * S[4], 4) + bR + spin(4, 4, 4)[0],
                     K76=U2(n60, S[3] + S[4], 4), K77=U2(n119, S[3] + S[4], 4) + bR - 2 * spin(0, 3, 4)[0], K78=U2(n119, S[3] + S[4], 4) + bR + spin(0, 3, 4)[0],
                     K79=U2(n119, S[3] + S[4], 4) + Oq(4), K80=U2(n119, S[3] + S[4], 4) + Fm[1] + bR - 2 * spin(2, 3, 4)[0],
                     K81=U2(n119, S[3] + S[4], 4) + Fm[1] + bR - 2 * spin(2, 3, 4)[0] + 3 * spin(2, 3, 4)[1],
                     K82=U2(n119, 2 * S[3] + S[4], 4) + bR - 2 * spin(3, 3, 4)[0], K83=U2(n119, 2 * S[3] + S[4], 4) + bR + spin(3, 3, 4)[0],
                     K84=U2(n119, 2 * S[4] + S[3], 3) - 2 * spin(4, 4, 3)[0], K85=U2(n119, 2 * S[4] + S[3], 3) + spin(4, 4, 3)[0])
            t.update(d079=t["x033"] - t["x030"], d080=t["x050"] - t["x033"], d081=t["x050"] - t["x030"], d082=t["x051"] - t["x042"],
                     d059=Z[1] - sum(fam1) / 3, d060=Z[2] - sum(fam2) / 2)
            return locals() if return_terms else t

        def three_apart(z, vh, lRn, ldF):
            t = three_of(vh, z[:4], lRn, ldF)
            return list(t["bases"]) + [z[4 + i_] - t[n_] for i_, n_ in enumerate(THREE_)]

        # ================= THE LEVELS OF TWO HOLDS ON ONE LINE, AND TWO OPENED PAIRS: further unknowns ========================
        # given by the pair and the law on the points, as the rest is: the three answers' Gram matrix over its largest
        # value (its return on what the three have in common; the trace of its adjugate), the largest value of the four
        # directions that go on, the gain of the three pairings a quarter on; an orbit of one unit with two spins of one
        # half (twelve states).  The forms of the readings are the fused text's (its register)
        F0m = np.array([[np.real(np.trace(x_.conj().T @ y_)) / dim2 for y_ in X3] for x_ in X3])
        F0m = F0m / np.linalg.eigvalsh(F0m).max()
        e3_ = np.ones(len(X3)) / np.sqrt(len(X3))
        cay_ = float(e3_ @ (np.eye(len(X3)) - F0m) @ np.linalg.solve(np.eye(len(X3)) + F0m, e3_))    # the return on what the three have in common
        ev0_ = np.linalg.eigvalsh(F0m)
        tr_adj = float(sum(ev0_[i_] * ev0_[j_] for i_ in range(len(ev0_)) for j_ in range(i_)))       # the trace of the adjugate
        cont4 = float(np.linalg.eigvalsh(np.ones((nd - 1, nd - 1)) - np.eye(nd - 1))[-1])             # the four directions that go on
        e3p = np.ones(len(C3)) / np.sqrt(len(C3))
        gain4 = float(e3p @ np.linalg.solve(np.eye(len(C3)) - np.linalg.inv(K_F) * u_step, e3p))      # the three pairings, the size of a step on each
        sig_ = [np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], dtype=complex)]
        Lv_ = [np.array([[-1j * (a_ - i_) * (i_ - j_) * (j_ - a_) / 2 for j_ in range(3)] for i_ in range(3)]) for a_ in range(3)]
        kr3 = lambda A_, B_, C_: np.kron(A_, np.kron(B_, C_))
        X1s = sum(kr3(Lv_[a_], sig_[a_] / 2, np.eye(2)) for a_ in range(3))
        X2s = sum(kr3(Lv_[a_], np.eye(2), sig_[a_] / 2) for a_ in range(3))
        Ssig = sum(np.kron(sig_[a_], sig_[a_]) for a_ in range(3))
        T12 = 3 * sum(kr3((3 * (a_ == b_) * np.eye(3) - Lv_[a_] @ Lv_[b_] - Lv_[b_] @ Lv_[a_]) / 5, sig_[a_], sig_[b_]) for a_ in range(3) for b_ in range(3)) \
            - np.kron(np.eye(3), Ssig)
        P0s = np.kron(np.eye(3), (np.eye(4) - Ssig) / 4)
        P1s = np.eye(12) - P0s
        JJs = 2 * np.eye(12) + 2 * P1s + 2 * (X1s + X2s)

        def spin_level(ai, aj, bT, cst, s_spin, J_):
            Mm = ai * X1s + aj * X2s + bT * T12 + cst * np.eye(12)
            Hn = P0s @ Mm @ P0s + P1s @ Mm @ P1s
            w_, V_ = np.linalg.eigh((Hn + Hn.conj().T) / 2)
            ex = lambda Op, i_: float(np.real(np.vdot(V_[:, i_], Op @ V_[:, i_])))
            return float(w_[min(range(12), key=lambda i_: abs(ex(P1s, i_) - s_spin) + abs(ex(JJs, i_) - J_ * (J_ + 1)))])

        q_side = [float(q[k] + q[c_a]), float(q[h] + q[c_a])]                         # the one turn's factor of an end on the side k, on the side h
        FORE_ = ['K59', 'K60', 'K61', 'K62', 'K70', 'K71', 'K72', 'K73', 'K74', 'K75', 'K76', 'K77', 'K78', 'K79', 'K80', 'K81', 'K82', 'K83', 'K84', 'K85']
        LEVELS_ = [('eta_c(2S)', (3, 3, 2, 0, 0, 0)), ('psi(2S)', (3, 3, 2, 0, 1, 1)), ('chi_c0(1P)', (3, 3, 1, 1, 1, 0)), ('h_c(1P)', (3, 3, 1, 1, 0, 1)), ('chi_c1(1P)', (3, 3, 1, 1, 1, 1)), ('chi_c2(1P)', (3, 3, 1, 1, 1, 2)), ('B_c(2S)', (3, 4, 2, 0, 0, 0)), ('eta_b(2S)', (4, 4, 2, 0, 0, 0)), ('Upsilon(2S)', (4, 4, 2, 0, 1, 1)), ('Upsilon(3S)', (4, 4, 3, 0, 1, 1)), ('chi_b0(1P)', (4, 4, 1, 1, 1, 0)), ('h_b(1P)', (4, 4, 1, 1, 0, 1)), ('chi_b1(1P)', (4, 4, 1, 1, 1, 1)), ('chi_b2(1P)', (4, 4, 1, 1, 1, 2)), ('chi_b0(2P)', (4, 4, 2, 1, 1, 0)), ('h_b(2P)', (4, 4, 2, 1, 0, 1)), ('chi_b1(2P)', (4, 4, 2, 1, 1, 1)), ('chi_b2(2P)', (4, 4, 2, 1, 1, 2)), ('chi_b1(3P)', (4, 4, 3, 1, 1, 1)), ('chi_b2(3P)', (4, 4, 3, 1, 1, 2))]
        n_more = len(FORE_) + len(LEVELS_) + 2

        def levels_of(vh, ldF):
            """the levels of two holds on one line h sealed on the ten, and the two reversed pairs of equal holds opened; in units of the system"""
            S, Lo, al, pC, x1q, C0, D_ = vh["S"], L_ans[0], vh["al"], vh["pC"], vh["x1q"], vh["C0"], vh["D"]
            t0_ = np.exp(cl_(ldF))
            eFo = np.sqrt(abs(Lo / len(C3) * np.log(y_ten)))
            zN = colour_root((1 - t0_) * pC)

            def level(i_, j_, n_, Lq, s_spin, J_):
                s_ = cl_(S[i_] + S[j_])
                d_ = hold_zero(s_)
                z_ = face_pole(s_, float(np.exp(d_) * u_step))
                cpair = stays3 * (1 + pC) * np.exp(-s_ / 2) * resid_free
                x1_ = g_F * np.sqrt(abs(Lo * z_))
                c1 = x1_ + d_ + cpair - (C0 + (kept_zero(s_, cl_(vh["jm"], 0.5)) if 4 in (i_, j_) else d_))   # the aligned ground less the reversed, the contact off
                dN = tr_adj / len(C3) * (1 + cont4 * np.exp(-s_ / 2) * u_step * zN)
                kap = np.expm1(cl_((x1_ + dN) ** 2 / (Lo * g_F ** 2) - z_))
                xn = g_F * np.sqrt(abs(Lo * (z_ + np.log(abs(1 + (n_ - 1) * kap) + 1e-300))))
                cn = c1 * cay_ ** (n_ - 1)
                if Lq == 0:
                    return d_ + cpair - (cn if s_spin == 0 else 0.0) + np.sqrt(abs(xn * xn + (D_ if (i_ != j_ and s_spin == 0) else 0.0)))
                an, a1 = xn - cn / 4, x1_ - c1 / 4
                Fi, Fj = 1 / (1 + hold_zero(cl_(S[i_]))), 1 / (1 + hold_zero(cl_(S[j_])))
                Ka = (1 - t0_) ** 2 * eFo
                ai, aj = Ka * Fi / (n_ + 1), Ka * Fj / (n_ + 1)
                bT = Ka / nd * gain4 * (2 * Fi * Fj / (Fi + Fj) + Fi * Fj) / (n_ + 1)
                return d_ + cpair + np.sqrt(abs(an * an + 3 / (n_ + 2) * ((a1 + g_F * eFo) ** 2 - a1 * a1))) + spin_level(ai, aj, bT, (ai + aj + cpair) * (g_F - 1), s_spin, J_)

            def opened(v_, Q_):
                """the zero of the closed pair opened into two units exchanged at the own point and into two turns: its real part"""
                B_ = (4 * np.pi * al * Q_ * Q_) ** 2 / (32 * np.pi)
                z_ = complex(v_)
                for st_ in range(1, 9):
                    for it_ in range(12):
                        z_ = np.sqrt(v_ * v_ - 1j * (st_ / 8) * (len(C3) ** (len(C3) / 2) / (16 * np.pi) * (1 - 4 * x1q / (z_ * z_ + 1e-300)) ** 1.5 + B_))
                return float(z_.real)

            lv = {n_: level(*a_) for n_, a_ in LEVELS_}
            lv["x022"] = opened(C0 + hold_zero(cl_(2 * S[3])), q_side[0])
            lv["x026"] = opened(C0 + kept_zero(cl_(2 * S[4]), cl_(vh["jm"], 0.5)), q_side[1])
            return lv

        def more_apart(z, vh, tb, lRn, ldF):
            t, lv = three_of(vh, tb, lRn, ldF), levels_of(vh, ldF)
            vals = [t[n_] for n_ in FORE_] + [lv[n_] for n_, a_ in LEVELS_] + [lv["x022"], lv["x026"]]
            return [z[i_] - v_ for i_, v_ in enumerate(vals)]

        def with_itself(z, nu_, H_, sp):
            """the system itself in the place of the other: the equations of its 34 quantities and of the weights of
            the tables tried (a quantity that is a size stands by its logarithm; no equation divides by an unknown)"""
            a_, ldF, ho, V5, dV7, cnt, Rp, Cn, lRn = z[:9]
            Psi = z[9:13]
            lb_x = z[13:15]
            lrow = z[15:23].reshape(2, 4)
            leta, lRud, lvol, lkap, ld, ls, lbm, lu, lc, ltop, lpi = z[23:34]
            wt_ = z[n_mz:n_mz + 2 * n_wt].reshape(2, n_wt)
            wp_ = z[n_mz + 2 * n_wt:]
            Lo, Lt, Lf = L_ans                                                        # the comparison on the three answers: given by the pair
            out = [a_ * passes_[nd] - back,                                           # the signed return of the own point over what the five pass
                   np.exp(ldF) - detF0,                                               # the three answers: their Gram matrix over its largest value
                   np.sum(wp_) - 1]
            out += [(passes_[m_] - detF0) * wp_[i_] for i_, m_ in enumerate(sorted(passes_))]         # = what m lines pass: every table tried
            out += [ho * Lo + ldF,                                                    # its logarithm per unit of the comparison at the own point
                    V5 - sgn5 * a_ ** n_ans[2],                                       # det over the five of (a sgn L)
                    dV7 * N - sgn7 * len(no_h) * a_ ** (len(no_h) - 1),               # (1/N) d/da det over the points with no line h
                    dV7 + a_ ** (2 * len(C3)) * g7,                                   # the same through the inverse of the law on the points
                    cnt * t_of[d_unit] - sum(D_left[d] * t_of[d] for d in shared),    # found in itself where one detection serves, over one way on
                    cnt - direct_count,                                               # the same as the sum over the ways on told apart
                    Rp - (cnt + ho + V5 + dV7),                                       # THE SYSTEM ITSELF
                    Cn - (sum(a_ ** e_ for e_ in contrast_powers) - n_ans[1] * cL * dV7),
                    lRn + ldF * Cn]                                                   # THE TEN AGAINST THE SYSTEM
            out += [(Psi[d] * z_place[d] ** 2 + Phi_at[d]).real for d in range(4)]    # the signed return at the weight of the place
            out += [Psi[d] * inv_psi_even - 1 for d in range(4) if parity[d] == 1]    # at an even place also by the pairings
            for i_x, L_x in enumerate((Lt, Lf)):
                out.append(np.exp(2 * lb_x[i_x]) * abs(L_x) - Lo)                     # found there as at its own point: b^2 |L| = L(own)
                out.append(np.sum(wt_[i_x]) - 1)
                out += [(stays[m_] - abs(L_x) / Lo) * wt_[i_x, i_] for i_, m_ in enumerate(sorted(stays))]   # |L|/L(own) = what stays among m alike: every table tried
            mq = lambda pS: np.mean(np.exp(-pS * nu_ * u_step * sp))                  # the mean over the ten gaps of exp(-p nu gap)
            gap = np.mean(sp) * u_step                                                # the mean gap, in steps
            for d in range(4):                                                        # AN ANSWER ADDED, at each place
                p_ = parity[d]
                eps = (1 + p_) // 2
                out.append(Lo * (lrow[0, d] - n_ans[1] * lb_x[0] + u_step * Psi[d] * Lt * (n_ans[1] - eps)) - np.log(mq(p_)))
                out.append(lrow[1, d] - (n_ans[2] * lb_x[1] - u_step * Psi[d] * Lf * (n_ans[2] - eps) + (n_ans[2] - eps) * p_ * nu_ * gap * u_step))
            out += [np.exp(leta) - nd * along_k / M,                                  # a line other than h against one of five alike
                    np.exp(lRud) - n_noh / len(kept_st),                              # the states told apart whose point has no line h
                    lvol - len(C3) * lb_x[1],                                         # b on each of the three others
                    lkap - (N / n_ans[1]) * np.log(stays[nd] / passes_[nd]),          # what stays over what passes, per time at the ten
                    ld - (lvol - leta),
                    ls - (lvol + lrow[0, d_all] - leta),
                    lbm - (lvol + lrow[0, d_all] + lrow[1, d_all]),
                    lu - (lRud + ld),
                    lc - (lRud + n_ans[1] / 2 * lkap + ls),
                    ltop - (lRud + (n_ans[1] + n_ans[2]) / 2 * lkap + lbm),
                    (np.exp(2 * lpi) * back / 2 - H_ * Rp) / M]                       # two units exchanged at the own point
            return out

        def turns_with_a_mass(z, f_, Nw_, lg_):
            """the turns to which the line h, set apart, answers: the equations of their nine quantities.  Each new
            unknown stands linearly in its own equation, with a coefficient of order one that does not change sign
            (no logarithm of an unknown, no division by one); f, N and the laws are the unknowns that the two
            systems have.  KW, KZ, KS: pi x (the constant of the law of the one turn that is left) x (the scale of
            the contact)^2 over the square of a rest energy; IT: (the scale)^2 over the square of a rest energy"""
            w_, chi, s2, KW, KZ, KS, IT, lv, lA = z
            return [w_ * len(split_kept) - n_moved,                                   # the share of the turns that keep the split to which h answers: counted
                    4 * w_ - (1 - back_i),                                            # the same through the law: (1 + the signed return of the own point a quarter turn on)/4
                    chi - w_ * (1 - w_),                                              # h moved at most once: the second cumulant of that share
                    s2 - len(C3) * Nw_,                                               # the mixture: the return again and again, on each of the three others
                    KW * (1 + f_) - s2 * (1 - f_),                                    # the two alike
                    KZ * (1 + f_) - KW * (1 + f_ - s2),                               # the neutral one
                    2 * KS - chi,                                                     # the length of h changed
                    IT * y2_other - 2,                                                # another line against h, on that change
                    2 * lv + 0.5 * np.log(2.0) + lg_[d_unit],                         # the scale of the contact over the system: (sqrt 2 x its constant)^(-1/2)
                    2 * lA - (2 * lv + np.log(np.pi) + lg_[d_one])]                   # the same times the root of pi x the constant of the law of the one turn left

        def without_colour_or_charge(z, lg_, lv):
            """the own point and the point across h: the equations of their four quantities, each a logarithm of a size
            over the system and linear in its own equation.  lR the heavy one; lD the largest entry between the two;
            l3, l2 the two light ones that are not zero"""
            lR, lD, l3, l2 = z
            return [lR + 0.5 * lg_[d_none] - len(leave_h) * np.log(abs(L_ans[1]) / L_ans[0]),   # the law with nothing set apart; what stays, once for each turn that leaves h
                    lD - (lv + np.log(nd * t_of[d_one]) - 0.5 * np.log(2.0)),                  # five times the share along h, times the scale over sqrt 2
                    l3 + lR + np.logaddexp(0.0, l3 - lR) - 2 * lD,                              # a light one x (the heavy one + it) = the square of its entry
                    l2 + lR + np.logaddexp(0.0, l2 - lR) - (2 * lD + np.log(rho_q))]            # the same with the entry of the two quadratures

        def five_things(z, lg_, a_, ldF):
            """five things with no held line: the equations of their five quantities.  PE: the difference of the
            squares of the charged and the neutral one of the two units exchanged, over the square of the system;
            lrho: the logarithm of a rest energy over the system; lLn: the logarithm of a rest energy over the ten
            against the system; xD and Bd: over the system.  a and log det F0 are unknowns of the system with itself"""
            PE, lrho, lLn, xD, Bd = z
            al_ = np.exp(lg_[d_one])                                                  # the constant of the law of the one turn that is left
            return [PE * N * (1 + al_ * g7 * back_i) - np.pi * al_,                   # the one turn between the two units, over a circuit
                    2 * lrho - np.log(L_ans[0] * np.log(y_ten)),                      # existing on the ten alone: the comparison at the own point x the motion of the size
                    N * lLn + len(C3) * ldF,                                          # what the five pass, once on each of the three others, over a circuit
                    xD - len(C3) * g7,                                                # the system three times, each with 7/16
                    Bd * (1 + al_ / n_ans[1]) - np.sqrt(chi_q) * a_ ** 3 * ((1 + al_ / n_ans[1]) - (1 + np.exp(ldF) / N) * al_ ** 2)]   # two systems

        kept_ = {}

        def on_the_return(H_):
            """what the root of H on every step gives on the system's own return (kept for a value of H already asked)"""
            key = float(H_)
            if key not in kept_:
                zh_ = half * np.sqrt(abs(key))
                tot = 0j
                for j in range(1, 40):
                    term = (-ret((zh_ * u_step) ** j / u_step, Us) if j % 2 else ret((zh_ * u_step) ** j / u_step, U))
                    tot += term
                    if abs(term) < 1e-18:
                        break
                zs = np.sqrt(abs(key))
                pR = ITSELF(zs * U, source=uvec)
                pL = ITSELF(zs * U.T, source=uvec)
                kept_[key] = (tot.real, (zs * (pL @ U @ pR) / (uvec @ pR) ** 2 / N).real)
            return kept_[key]

        def residual(y):
            (f_, nu_, c5_, H_, Nw_, NE_, cE_, WW_, vb_, lW_, own_), lg_, w_ = parts_of(y)
            out = [f_ - count(rhoF, rhoF, 1),                                         # two alike a step on from the ten: on the same one
                   nu_ * N - f_,                                                      # once in the norm of the pattern that exists
                   mean_gap(c5_) - N / 2]                                             # the mark that completes the four: half the norm between two
            sp = np.array(sorted(abs(a - b) for a, b in itertools.combinations(in_steps + [float(c5_) + N], 2)))
            wg = lambda pS: state(np.ones(len(sp)) / len(sp) * np.exp(-pS * nu_ * u_step * sp))
            out.append(H_ - described(np.sqrt(wg(parity[2])), np.sqrt(wg(parity[1]))) ** len(C3))   # between its two roles
            again_, step_ = on_the_return(H_)
            out += [Nw_ - again_,                                                     # again and again on one return
                    NE_ - (1 + M + Nw_),                                              # the norm with one way on kept
                    cE_ * (NE_ - nu_ * H_) - NE_]                                     # the end, found again and again
            out += [WW_ - step_,                                                      # one step of a return
                    vb_ - described(rho_all, v),                                      # the zero moves by the mean over the ways on
                    lW_ - len(C3) * N * vb_,                                          # a whole return, on each of the three
                    own_ * (nd - (z3 * z3).real) * (1 - s3) - s3]                     # the return with the signs, itself again after each return
            for i_d, d in enumerate(shared):                                          # (C): the meeting, where the two are found by one detection
                side = own_ if laws[d]["left"] == nd else f_
                out.append(np.sum(w_[i_d]) - 1)
                out += [(stays[m_] ** 2 * same_of[n_] - side) * w_[i_d, i_c] for i_c, (m_, n_) in enumerate(cand)]
            for d in range(4):
                l_ = laws[d]
                if d in shared:
                    i_d = shared.index(d)
                    a2m = sum(w_[i_d, i_c] * stays[m_] ** 2 * same_of[n_] for i_c, (m_, n_) in enumerate(cand))
                    log_c = 0.0 if l_["left"] == nd else np.log(abs(cE_) + 1e-300)
                    log_a2m = np.log(abs(a2m) + 1e-300)
                elif l_["mass"]:
                    log_a2m = np.log(stays[l_["lines"]] ** 2 * of_n_alike(l_["n"], -1))
                    log_c = np.log(abs(WW_) + 1e-300)
                else:
                    log_a2m = 2 * lW_
                    log_c = 0.0
                out.append(lg_[d] / root(l_["meet"]) - (seen(l_["e"]) * np.log(t_of[d]) + log_a2m + log_c))
            out += with_itself(y[n_two:n_two + n_matter], nu_, H_, sp)                # the system with itself: the same unknowns nu, H, the marks
            out += turns_with_a_mass(y[n_two + n_matter:n_two + n_matter + n_weak], f_, Nw_, lg_)   # the turns with a mass: the same unknowns f, N, the laws
            out += without_colour_or_charge(y[n_two + n_matter + n_weak:n_two + n_matter + n_weak + n_neutral], lg_, y[n_two + n_matter + 7])   # the scale of the contact: an unknown of the turns
            n_b17 = n_two + n_matter + n_weak + n_neutral + n_five
            out += five_things(y[n_two + n_matter + n_weak + n_neutral:n_b17], lg_, y[n_two], y[n_two + 1])   # a and log det F0: unknowns of the system with itself
            out += held_apart(y[n_b17:n_b17 + n_held], lg_, f_, y[n_two:n_two + n_mz])   # the things that hold steps apart: the same unknowns of the system with itself and of the laws
            vh_ = held_of(y[n_b17], y[n_b17 + 1], lg_, f_, y[n_two:n_two + n_mz])
            n_b20 = n_b17 + n_held + n_aligned + n_three
            out += more_apart(y[n_b20:], vh_, y[n_b20 - n_three:n_b20 - n_three + 4], y[n_two + 8], y[n_two + 1])   # the other three ends, the levels, the two opened pairs
            out += three_apart(y[n_b17 + n_held + n_aligned:n_b20], vh_, y[n_two + 8], y[n_two + 1])   # three ends: on the same strengths, the ten against the system and log det F0
            out += aligned_apart(y[n_b17 + n_held:n_b17 + n_held + n_aligned], vh_, y[n_b17 - n_five + 1])   # the aligned record: on the same strengths, and on b17's row of the ten alone
            return np.nan_to_num(np.array(out, dtype=float), nan=1e8, posinf=1e8, neginf=-1e8)   # finite whatever a start does

        n_unknown = n_two + n_matter + n_weak + n_neutral + n_five + n_held + n_aligned + n_three + n_more
        return locals()

LAB_ = ["k0", "h0", "h1", "k1", "h2", "k2"]

RV, AL, CC, AA, OO = "reversed", "aligned", "all aligned", "two aligned beside the third", "two reversed beside the third"

ROW_THING_ = {  # every row of matter with more than one end: the things (labels by their numbers in LAB_) that it is a row of
    "two units exchanged at the own point": ([(0, 0), (1, 1)], RV), "x002": ([(0, 1)], RV), "x005": ([(0, 2)], RV), "x011": ([(1, 2)], RV),
    "x016": ([(0, 0), (1, 1), (2, 2)], RV), "x057": ([(0, 0), (1, 1), (2, 2)], RV),
    "x007": ([(0, 3)], RV), "x013": ([(1, 3)], RV), "x018": ([(2, 3)], RV), "x009": ([(0, 4)], RV), "x015": ([(1, 4)], RV), "x020": ([(2, 4)], RV),
    "x024": ([(3, 4)], RV), "x022": ([(3, 3)], RV), "x026": ([(4, 4)], RV),
    "existing on the ten alone": ([(0, 0), (1, 1), (0, 1)], AL), "x056": ([(0, 0), (1, 1)], AL), "x017": ([(2, 2)], AL), "x006": ([(0, 2)], AL),
    "x012": ([(1, 2)], AL), "x008": ([(0, 3)], AL), "x019": ([(2, 3)], AL), "x010": ([(0, 4), (1, 4)], AL), "x021": ([(2, 4)], AL), "x025": ([(3, 4)], AL),
    "the system itself": ([(0, 0, 1)], AA), "the ten against the system": ([(0, 1, 1)], AA),
    "the system three times with 7/16": ([(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)], CC),
    "x034": ([(0, 1, 2)], OO), "x030": ([(0, 0, 2)], AA), "x033": ([(0, 1, 2)], AA), "x050": ([(1, 1, 2)], AA), "x042": ([(0, 2, 2)], AA), "x051": ([(1, 2, 2)], AA),
    "x037": ([(0, 1, 3)], OO), "x036": ([(0, 1, 3)], AA), "x040": ([(0, 1, 4)], OO), "x039": ([(0, 1, 4)], AA),
    "x045": ([(0, 2, 3), (1, 2, 3)], OO), "x044": ([(0, 2, 3), (1, 2, 3)], AA), "x048": ([(0, 2, 4), (1, 2, 4)], OO), "x047": ([(0, 2, 4), (1, 2, 4)], AA),
    "x054": ([(2, 2, 3)], AA), "x055": ([(2, 2, 4)], AA), "x049": ([(0, 3, 3)], AA),
    "x032": ([(0, 0, 2), (0, 1, 2), (1, 1, 2)], CC), "x041": ([(0, 2, 2), (1, 2, 2)], CC), "x052": ([(2, 2, 2)], CC),
    "x035": ([(0, 0, 3), (0, 1, 3), (1, 1, 3)], CC), "x038": ([(0, 0, 4), (0, 1, 4), (1, 1, 4)], CC),
    "x043": ([(0, 2, 3), (1, 2, 3)], CC), "x046": ([(0, 2, 4), (1, 2, 4)], CC), "x053": ([(2, 2, 3)], CC),
    "K59": ([(0, 3, 3)], CC), "K60": ([(2, 3, 3)], AA), "K61": ([(2, 3, 3)], CC), "K62": ([(3, 3, 3)], CC), "K70": ([(2, 2, 4)], CC),
    "K71": ([(0, 4, 4)], AA), "K72": ([(0, 4, 4)], CC), "K73": ([(2, 4, 4)], AA), "K74": ([(2, 4, 4)], CC), "K75": ([(4, 4, 4)], CC),
    "K76": ([(0, 3, 4)], OO), "K77": ([(0, 3, 4)], AA), "K78": ([(0, 3, 4)], CC), "K79": ([(2, 3, 4)], OO), "K80": ([(2, 3, 4)], AA), "K81": ([(2, 3, 4)], CC),
    "K82": ([(3, 3, 4)], AA), "K83": ([(3, 3, 4)], CC), "K84": ([(3, 4, 4)], AA), "K85": ([(3, 4, 4)], CC)}
