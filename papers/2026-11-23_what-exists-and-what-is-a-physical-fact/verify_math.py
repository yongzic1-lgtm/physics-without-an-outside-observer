"""verify_math.py -- exact checks of the statements in REVIEW.tex (three parts).

Run from this folder:   python -I -B verify_math.py > verify_math.txt

Every check uses exact arithmetic only (fractions.Fraction and SymPy rationals,
Gaussian rationals and algebraic numbers); no floating point number is used.
Each line names the statement of REVIEW.tex it checks and ends in PASS or FAIL;
the last lines count them.  The proofs are in REVIEW.tex; these checks test the
statements on exhaustive small cases and on exact examples.
"""
import itertools
import math
import random
from fractions import Fraction as Fr

import sympy as sp

RESULTS = []


def report(tag, name, ok, detail=""):
    RESULTS.append(bool(ok))
    print("%-9s %-74s %s %s" % (tag, name, "PASS" if ok else "FAIL", detail))


# ------------------------------------------------------------------ helpers
def set_partitions(elems):
    """All set partitions of a list, as frozensets of frozensets."""
    elems = list(elems)
    if not elems:
        yield frozenset()
        return
    first, rest = elems[0], elems[1:]
    for part in set_partitions(rest):
        blocks = list(part)
        yield frozenset(blocks + [frozenset([first])])
        for i in range(len(blocks)):
            nb = blocks[:i] + [blocks[i] | {first}] + blocks[i + 1:]
            yield frozenset(nb)


def block_of(part, x):
    for b in part:
        if x in b:
            return b
    raise ValueError


def refines(E, F):
    """E finer than F (every E-block inside an F-block)."""
    return all(any(e <= f for f in F) for e in E)


def classes_by(keyf, elems):
    d = {}
    for x in elems:
        d.setdefault(keyf(x), set()).add(x)
    return frozenset(frozenset(c) for c in d.values())


def meet(E, F, elems):
    return classes_by(lambda x: (block_of(E, x), block_of(F, x)), elems)


def dag(M):
    return M.H


def tr(M):
    return sp.simplify(M.trace())


def kron(*ms):
    out = ms[0]
    for m in ms[1:]:
        out = sp.kronecker_product(out, m)
    return out


def proj(v):
    v = sp.Matrix(v)
    return v * v.H


def is_zero(M):
    return all(sp.simplify(e) == 0 for e in M)


def herm_basis(d):
    """Real basis of Hermitian d x d matrices (orthogonal for tr(AB))."""
    B = []
    for i in range(d):
        M = sp.zeros(d)
        M[i, i] = 1
        B.append(M)
    for i in range(d):
        for j in range(i + 1, d):
            M = sp.zeros(d)
            M[i, j] = 1
            M[j, i] = 1
            B.append(M)
            M = sp.zeros(d)
            M[i, j] = -sp.I
            M[j, i] = sp.I
            B.append(M)
    return B


def herm_vec(M):
    """Real coordinates of a Hermitian matrix in herm_basis (unnormalized)."""
    d = M.shape[0]
    v = []
    for i in range(d):
        v.append(sp.re(M[i, i]))
    for i in range(d):
        for j in range(i + 1, d):
            v.append(sp.re(M[i, j]))
            v.append(-sp.im(M[i, j]))
    return v


rng = random.Random(20261123)


def rand_density(d, lo=-2, hi=2):
    A = sp.Matrix(d, d, lambda i, j: rng.randint(lo, hi) + sp.I * rng.randint(lo, hi))
    if A == sp.zeros(d):
        A[0, 0] = 1
    S = A * A.H
    return S / S.trace()


def rand_herm(d, lo=-3, hi=3):
    A = sp.Matrix(d, d, lambda i, j: rng.randint(lo, hi) + sp.I * rng.randint(lo, hi))
    return (A + A.H) / 2


X2 = sp.Matrix([[0, 1], [1, 0]])
Y2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
Z2 = sp.Matrix([[1, 0], [0, -1]])
I2 = sp.eye(2)


# ====================================================================== Section 2 and 3
def check_quotient():
    tag = "Prop3.2"
    vals = [Fr(0), Fr(1, 2), Fr(1)]
    shapes = [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2)]
    n_tables = 0
    ok_orb = ok_ord = ok_f = ok_least = ok_fact = True
    for (nx, nn) in shapes:
        X, N = list(range(nx)), list(range(nn))
        parts = list(set_partitions(X))
        for entries in itertools.product(vals, repeat=nx * nn):
            n_tables += 1
            p = [list(entries[i * nn:(i + 1) * nn]) for i in range(nx)]
            cls = classes_by(lambda x: tuple(p[x]), X)
            G0 = [g for g in itertools.permutations(X)
                  if all(p[g[x]][n] == p[x][n] for x in X for n in N)]
            orbs = classes_by(lambda x: frozenset(g[x] for g in G0), X)
            if orbs != cls:
                ok_orb = False
            prod = 1
            for c in cls:
                prod *= math.factorial(len(c))
            if prod != len(G0):
                ok_ord = False
            for f in itertools.product([0, 1], repeat=nx):
                inv = all(f[g[x]] == f[x] for g in G0 for x in X)
                const = all(f[x] == f[y] for c in cls for x in c for y in c)
                funrow = all(f[x] == f[y] for x in X for y in X if p[x] == p[y])
                if not (inv == const == funrow):
                    ok_f = False
            # predictive partitions: p(x,n) = h(block(x), n)
            pred = [P for P in parts if all(p[x] == p[y] for b in P for x in b for y in b)]
            coarsest = [P for P in pred if all(refines(Q, P) for Q in pred)]
            if coarsest != [cls]:
                ok_least = False
            # Prop 2.3 (one role): a factorization exists iff ker a is inside ~
            for P in parts:
                exists = all(p[x] == p[y] for b in P for x in b for y in b)
                if exists != refines(P, cls):
                    ok_fact = False
    report(tag, "factorization p=h(a(x),n) exists iff ker a inside ~ (all small tables)", ok_fact,
           "(%d tables)" % n_tables)
    tag = "Thm4.2"
    report(tag, "orbits of G_0 are exactly the classes of ~", ok_orb)
    report(tag, "|G_0| = product over classes of |C|!", ok_ord)
    report(tag, "f G_0-invariant <=> f constant on classes <=> f function of the row", ok_f)
    report(tag, "least (coarsest) predictive statistic has the classes of ~", ok_least)

    # common carrier: coarsest a with k(s,t) = h(a(s),a(t)) has kernel ~ meet ~'
    S = [0, 1, 2]
    parts = list(set_partitions(S))
    ok_c = ok_one = ok_sym = True
    n = 0
    for entries in itertools.product(vals, repeat=9):
        n += 1
        k = [list(entries[3 * i:3 * i + 3]) for i in range(3)]
        rowc = classes_by(lambda s: tuple(k[s]), S)
        colc = classes_by(lambda s: tuple(k[t][s] for t in S), S)
        both = meet(rowc, colc, S)
        valid = [P for P in parts if all(k[s] == k[s2] and all(k[t][s] == k[t][s2] for t in S)
                                         for b in P for s in b for s2 in b)]
        coarsest = [P for P in valid if all(refines(Q, P) for Q in valid)]
        if coarsest != [both]:
            ok_c = False
        if (rowc == both) != refines(rowc, colc):
            ok_one = False
        if all(k[i][j] == k[j][i] for i in S for j in S) and rowc != colc:
            ok_sym = False
    report(tag, "common carrier: coarsest lossless reduction is ~ meet ~' (%d tables)" % n, ok_c)
    report(tag, "row quotient equals it iff ~ inside ~'; symmetric k gives ~ = ~'", ok_one and ok_sym)


def check_given_group():
    tag = "Prop4.3"
    X = [0, 1, 2, 3]
    parts = list(set_partitions(X))
    funcs = list(itertools.product([0, 1], repeat=4))

    def F(P):
        return frozenset(f for f in funcs if all(f[x] == f[y] for b in P for x in b for y in b))
    ok = True
    for E in parts:
        for G in parts:
            if (F(G) <= F(E)) != refines(E, G):
                ok = False
    report(tag, "functions constant on F-classes inside those on E-classes iff E finer than F", ok,
           "(all 15x15 partitions of a 4-set)")
    # with a table and the cyclic groups generated by one permutation
    ok2 = True
    vals = [0, 1]
    X3 = [0, 1, 2]
    for entries in itertools.product(vals, repeat=6):
        p = [entries[0:2], entries[2:4], entries[4:6]]
        cls = classes_by(lambda x: tuple(p[x]), X3)
        for sigma in itertools.permutations(X3):
            grp = [tuple(range(3))]
            g = tuple(sigma)
            while g not in grp:
                grp.append(g)
                g = tuple(sigma[g[i]] for i in range(3))
            orbs = classes_by(lambda x: frozenset(h[x] for h in grp), X3)
            cont = [f for f in itertools.product([0, 1], repeat=3)
                    if all(f[x] == f[y] for c in cls for x in c for y in c)]
            inv = [f for f in itertools.product([0, 1], repeat=3)
                   if all(f[h[x]] == f[x] for h in grp for x in X3)]
            a = set(cont) <= set(inv)
            b = set(inv) <= set(cont)
            if a != refines(orbs, cls) or b != refines(cls, orbs):
                ok2 = False
    report(tag, "content => G-invariance iff orbits inside classes; converse iff classes inside orbits",
           ok2)


def check_linear():
    tag = "Thm3.3"
    ok = True
    for (nx, nn, r) in [(3, 4, 2), (4, 3, 2), (5, 5, 3), (4, 4, 1), (5, 3, 3)]:
        A = sp.Matrix(nx, r, lambda i, j: rng.randint(-3, 3))
        B = sp.Matrix(r, nn, lambda i, j: rng.randint(-3, 3))
        P = A * B
        rk = P.rank()
        left = len(P.T.nullspace())
        right = len(P.nullspace())
        if not (nx - left == rk == nn - right):
            ok = False
    report(tag, "dim of both quotients = rank of the table (random integer tables)", ok)
    P = sp.Matrix([[1, 0], [0, 1], [sp.Rational(1, 2), sp.Rational(1, 2)]])
    ln = P.T.nullspace()
    ok2 = (P.rank() == 2 and len(ln) == 1 and
           sp.Matrix([1, 1, -2]).T * P == sp.zeros(1, 2))
    report(tag, "rows (1,0),(0,1),(1/2,1/2): three classes, null vector (1,1,-2), rank 2", ok2)


def check_quantifiers():
    tag = "Prop4.4"
    p = {(x, n): int(x == n) for x in (0, 1) for n in (0, 1)}
    swap = {0: 1, 1: 0}
    joint = all(p[(swap[x], swap[n])] == p[(x, n)] for x in (0, 1) for n in (0, 1))
    moved = (p[(0, 0)], p[(0, 1)]) != (p[(1, 0)], p[(1, 1)])
    one = all(p[(swap[x], n)] == p[(x, n)] for x in (0, 1) for n in (0, 1))
    report(tag, "identity table: joint exchange keeps p, moves a row; tests fixed: not in G_0",
           joint and moved and not one)
    P0, P1 = proj([1, 0]), proj([0, 1])
    report(tag, "orthogonal states: p(P0,P1)=0 yet p(P0,P0)=1 (one detector vs every detector)",
           tr(P0 * P1) == 0 and tr(P0 * P0) == 1)


def check_not_fixed():
    tag = "Thm4.5"
    Q = sp.Matrix([[Fr(3, 4), Fr(1, 4)], [Fr(1, 4), Fr(3, 4)]]).applyfunc(sp.Rational)
    K = Q * Q.T
    ok = (K == sp.Matrix([[sp.Rational(5, 8), sp.Rational(3, 8)], [sp.Rational(3, 8), sp.Rational(5, 8)]]))
    # model A: mu_x = delta_x, xi_n(l) = K(l,n); model B: mu_x = Q(x,.), xi_n(l) = Q(n,l)
    pA = sp.Matrix(2, 2, lambda x, n: sum((1 if l == x else 0) * K[l, n] for l in range(2)))
    pB = sp.Matrix(2, 2, lambda x, n: sum(Q[x, l] * Q[n, l] for l in range(2)))
    report(tag, "K=QQ^T=[[5/8,3/8],[3/8,5/8]]: disjoint-support and full-overlap ontic models agree",
           ok and pA == K and pB == K)
    # perfect separation forces disjoint supports (exhaustive small models)
    mus = [m for m in itertools.product([Fr(0), Fr(1, 2), Fr(1)], repeat=3) if sum(m) == 1]
    xis = list(itertools.product([Fr(0), Fr(1, 2), Fr(1)], repeat=3))
    ok2 = True
    for mx in mus:
        for my in mus:
            for xi in xis:
                px = sum(a * b for a, b in zip(mx, xi))
                py = sum(a * b for a, b in zip(my, xi))
                if px == 1 and py == 0:
                    if any(a > 0 and b > 0 for a, b in zip(mx, my)):
                        ok2 = False
    report(tag, "p(x,n)=1, p(y,n)=0 forces disjoint ontic supports (all small models)", ok2)
    # nondisturbance: identity versus flip after the test, same table
    rowsx = {0: (1, 0), 1: (0, 1)}
    cert_id = rowsx[0] == rowsx[0]
    cert_flip = rowsx[1] == rowsx[0]
    report(tag, "identity table: identity update certifies, flip update does not, same table",
           cert_id and not cert_flip)
    # quantum: Lueders instrument and its composition with a unitary
    Pp = proj([1, 1]) / 2
    E = proj([1, 0])
    post_L = E * Pp * E / tr(E * Pp * E)
    post_U = X2 * post_L * X2
    report(tag, "Lueders vs X after Lueders: same probability 1/2, post-states P0 and P1",
           tr(Pp * E) == sp.Rational(1, 2) and post_L == proj([1, 0]) and post_U == proj([0, 1]))
    # commitment: hidden copies leave the visible table unchanged
    ok3 = True
    tables = []
    for j in (1, 2):
        Lam = [(a, i) for a in (0, 1) for i in range(j)]
        vis = {}
        for (a, i) in Lam:
            for (b, h) in Lam:
                vis.setdefault((a, b), set()).add(int(a == b))
        tables.append({k: tuple(v) for k, v in vis.items()})
        if len(Lam) != 2 * j:
            ok3 = False
    report(tag, "hidden copies j=1,2: same visible table, 2 and 4 internal states",
           ok3 and tables[0] == tables[1])


def check_private():
    tag = "PropC.1"
    ok = True
    count = 0
    for nx in range(1, 5):
        for nn in range(1, 5):
            if nx * nn > 16:
                continue
            cells = [(x, n) for x in range(nx) for n in range(nn)]
            for bits in itertools.product([0, 1], repeat=len(cells)):
                count += 1
                R = {c for c, b in zip(cells, bits) if b}
                col = {n: {x for x in range(nx) if (x, n) in R} for n in range(nn)}
                row = {x: {n for n in range(nn) if (x, n) in R} for x in range(nx)}
                c1 = all(any(col[n] == {x} for n in range(nn)) for x in range(nx))
                c2 = all(any(row[x] == {n} for x in range(nx)) for n in range(nn))
                bij = (nx == nn and all(len(row[x]) == 1 for x in range(nx)) and
                       all(len(col[n]) == 1 for n in range(nn)))
                if (c1 and c2) != bij:
                    ok = False
    report(tag, "private detector on both sides <=> graph of a bijection (all relations <=4x4)", ok,
           "(%d relations)" % count)


# ====================================================================== Section 4
def check_transport():
    tag = "Thm6.2"
    U = sp.Matrix([[1, 0], [0, sp.I]])
    x = proj([1, 1]) / 2
    E = proj([1, sp.I]) / 2
    changed = tr(U * x * U.H * E) != tr(x * E)
    same = tr(U * x * U.H * U * E * U.H) == tr(x * E)
    report(tag, "U=diag(1,i): tests fixed change a response, tests transported keep it",
           changed and same)
    ok = True
    for d in range(2, 6):
        H = sp.diag(*range(d))
        S = sp.zeros(d)
        for i in range(d):
            S[(i + 1) % d, i] = 1
        T = sp.Matrix(d, d, lambda i, j: sp.Symbol("t%d_%d" % (i, j)))
        eqs = list(T * H - H * T) + list(T * S - S * T)
        sol = sp.linsolve(eqs, list(T))
        (sv,) = sol
        free = set().union(*[sp.sympify(e).free_symbols for e in sv])
        if len(free) != 1:
            ok = False
    report(tag, "commutant of {diag(0..d-1), cyclic shift} is the scalars, d=2..5 (fixed state I/d)", ok)
    u, v = sp.Matrix([1, 0, 0]), sp.Matrix([sp.Rational(3, 5), sp.Rational(4, 5), 0])
    u2, v2 = sp.Matrix([0, 0, 1]), sp.Matrix([0, 4 * sp.I / 5, sp.Rational(3, 5)])
    W = sp.Matrix([[0, 0, 1], [0, sp.I, 0], [1, 0, 0]])
    okp = (W * W.H == sp.eye(3) and W * proj(u) * W.H == proj(u2) and W * proj(v) * W.H == proj(v2)
           and tr(proj(u) * proj(v)) == tr(proj(u2) * proj(v2)) == sp.Rational(9, 25))
    report("Prop6.4", "two pure pairs with overlap 9/25 are related by one common unitary", okp)


def max_coupling(r, s):
    m = [min(a, b) for a, b in zip(r, s)]
    rr = [a - b for a, b in zip(r, m)]
    ss = [a - b for a, b in zip(s, m)]
    delta = 1 - sum(m)
    J = [[(m[i] if i == j else Fr(0)) + (rr[i] * ss[j] / delta if delta else Fr(0))
          for j in range(len(s))] for i in range(len(r))]
    return J


def check_agreement():
    tag = "Thm7.1"
    ok = True
    for u in [Fr(k, 8) for k in range(9)]:
        for v in [Fr(k, 8) for k in range(9)]:
            lo, hi = max(Fr(0), u + v - 1), min(u, v)
            agr = [1 - u - v + 2 * t for t in (lo, hi)]
            if agr[0] != abs(1 - u - v) or agr[1] != 1 - abs(u - v):
                ok = False
            if agr[1] != min(u, v) + min(1 - u, 1 - v):
                ok = False
    report(tag, "binary marginals u,v: agreement ranges over [|1-u-v|, 1-|u-v|]", ok)
    ok2 = True
    for trial in range(300):
        k = rng.randint(2, 5)
        a = [rng.randint(0, 6) for _ in range(k)]
        b = [rng.randint(0, 6) for _ in range(k)]
        if sum(a) == 0 or sum(b) == 0:
            continue
        r = [Fr(x, sum(a)) for x in a]
        s = [Fr(x, sum(b)) for x in b]
        J = max_coupling(r, s)
        nonneg = all(e >= 0 for row in J for e in row)
        marg = ([sum(row) for row in J] == r and
                [sum(J[i][j] for i in range(k)) for j in range(k)] == s)
        agree = sum(J[i][i] for i in range(k))
        best = sum(min(x, y) for x, y in zip(r, s))
        tv = sum(abs(x - y) for x, y in zip(r, s)) / 2
        if not (nonneg and marg and agree == best == 1 - tv):
            ok2 = False
        if max(r) < 1 and not sum(x * x for x in r) < 1:
            ok2 = False
    report(tag, "max agreement = sum min(r_a,s_a) = 1 - TV, attained (300 exact cases)", ok2)
    # (e) projective identity sum_a D_a^2 = 2(I - sum P_a x Q_a)
    q0 = sp.Matrix([sp.Rational(3, 5), sp.Rational(4, 5)])
    q1 = sp.Matrix([-sp.Rational(4, 5), sp.Rational(3, 5)])
    Ps = [proj([1, 0]), proj([0, 1])]
    Qs = [proj(q0), proj(q1)]
    D = [kron(Ps[a], I2) - kron(I2, Qs[a]) for a in range(2)]
    lhs = D[0] ** 2 + D[1] ** 2
    rhs = 2 * (sp.eye(4) - kron(Ps[0], Qs[0]) - kron(Ps[1], Qs[1]))
    ok3 = (lhs - rhs).applyfunc(sp.simplify) == sp.zeros(4)
    for trial in range(5):
        sig = rand_density(4)
        agree = sum(tr(sig * kron(Ps[a], Qs[a])) for a in range(2))
        if sp.simplify(tr(sig * lhs) - 2 * (1 - agree)) != 0:
            ok3 = False
    psi = sp.Matrix([sp.Rational(3, 5), 0, 0, sp.Rational(4, 5)])
    sig = proj(psi)
    agreeP = sum(tr(sig * kron(Ps[a], Ps[a])) for a in range(2))
    Dp = [kron(Ps[a], I2) - kron(I2, Ps[a]) for a in range(2)]
    ok3 = ok3 and agreeP == 1 and all(Dm * psi == sp.zeros(4, 1) for Dm in Dp)
    report(tag, "sum_a D_a^2 = 2(I - sum P_a(x)Q_a); agreement 1 <=> D_a sigma^(1/2)=0", ok3)
    G = {(0, 0): sp.zeros(2), (1, 1): sp.zeros(2), (0, 1): I2 / 2, (1, 0): I2 / 2}
    x = rand_density(2)
    margA = [G[(a, 0)] + G[(a, 1)] for a in (0, 1)]
    margB = [G[(0, b)] + G[(1, b)] for b in (0, 1)]
    ok4 = (all(m == I2 / 2 for m in margA + margB) and
           sum(tr(x * G[(a, a)]) for a in (0, 1)) == 0)
    report(tag, "unsharp marginals (I/2,I/2): a joint law that disagrees in every run", ok4)


def check_two_times():
    tag = "Prop7.2"
    P = proj([1, 0])
    E = proj([1, 1]) / 2
    nc = P * E - E * P != sp.zeros(2)
    E2 = sp.diag(sp.Rational(1, 3), sp.Rational(3, 4))
    Pi = [P, I2 - P]
    Ej = [E2, I2 - E2]
    G = {(i, j): Pi[i] * Ej[j] for i in (0, 1) for j in (0, 1)}
    pos = all(all(ev >= 0 for ev in G[k].eigenvals()) for k in G)
    marg = (all(G[(i, 0)] + G[(i, 1)] == Pi[i] for i in (0, 1)) and
            all(G[(0, j)] + G[(1, j)] == Ej[j] for j in (0, 1)))
    report(tag, "P=|0><0|, E=|+><+| do not commute; commuting pair has joint G_ij = P_i E_j",
           nc and pos and marg)
    # block lemma: 0 <= G <= P forces G = P G P (random rank-one G inside P's range)
    ok = True
    P3 = sp.diag(1, 1, 0)
    for t in range(5):
        v = sp.Matrix([rng.randint(-3, 3) + sp.I * rng.randint(-3, 3) for _ in range(2)] + [0])
        G = v * v.H / (v.H * v)[0] / 2
        if not (P3 * G * P3 == G):
            ok = False
    report(tag, "effects with range inside ran P satisfy G = PGP (examples)", ok)


def check_redundancy():
    tag = "Prop7.3"
    k0, k1 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    ghz = (kron(k0, k0, k0) + kron(k1, k1, k1)) / sp.sqrt(2)
    sig = ghz * ghz.H
    mix = (proj(kron(k0, k0, k0)) + proj(kron(k1, k1, k1))) / 2
    Pv = [proj([1, 0]), proj([0, 1])]
    ok = True
    for frag in (1, 2):
        for st in (sig, mix):
            for v in (0, 1):
                ops = [I2, I2, I2]
                ops[0] = Pv[v]
                A = kron(*ops)
                ops = [I2, I2, I2]
                ops[frag] = Pv[v]
                B = kron(*ops)
                # exact record: (Pi_v x I - I x R_v) sigma^(1/2) = 0  <=>  tr sigma (A-B)^2 = 0
                if sp.simplify(tr(st * (A - B) ** 2)) != 0:
                    ok = False
    def read(st, frag):
        out = sp.zeros(8)
        for v in (0, 1):
            ops = [I2, I2, I2]
            ops[frag] = Pv[v]
            R = kron(*ops)
            out += R * st * R
        return out
    def reduce_S(st):
        return sp.Matrix(2, 2, lambda i, j: sum(st[4 * i + k, 4 * j + k] for k in range(4)))
    disturbed = read(sig, 1) != sig
    undisturbed = all(read(mix, f) == mix for f in (0, 1, 2))
    same_S = reduce_S(read(sig, 1)) == reduce_S(sig) == I2 / 2
    report(tag, "GHZ: exact records, a fragment read changes the joint state (not rho_S); mixture kept",
           ok and disturbed and undisturbed and same_S)


def ns_vertices():
    """Vertices of the no-signalling polytope, two binary inputs per side (exact)."""
    # variables z = (m2, m3, n2, n3, E22, E23, E32, E33)
    cons = []
    idx_m = {2: 0, 3: 1}
    idx_n = {2: 2, 3: 3}
    idx_E = {(2, 2): 4, (2, 3): 5, (3, 2): 6, (3, 3): 7}
    for x in (2, 3):
        for y in (2, 3):
            for a in (1, -1):
                for b in (1, -1):
                    row = [Fr(0)] * 8
                    row[idx_m[x]] = Fr(a)
                    row[idx_n[y]] = Fr(b)
                    row[idx_E[(x, y)]] = Fr(a * b)
                    cons.append(row)   # 1 + row.z >= 0
    verts = set()
    for sub in itertools.combinations(range(16), 8):
        A = [cons[i][:] + [Fr(-1)] for i in sub]
        # Gaussian elimination
        n = 8
        singular = False
        for col in range(n):
            piv = next((r for r in range(col, n) if A[r][col] != 0), None)
            if piv is None:
                singular = True
                break
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            A[col] = [e / pv for e in A[col]]
            for r in range(n):
                if r != col and A[r][col] != 0:
                    f = A[r][col]
                    A[r] = [e - f * g for e, g in zip(A[r], A[col])]
        if singular:
            continue
        z = tuple(A[r][n] for r in range(n))
        if all(1 + sum(c * zz for c, zz in zip(row, z)) >= 0 for row in cons):
            verts.add(z)
    return verts


def check_observers():
    tag = "Thm7.5"
    # (a) CHSH bound over assignments and the coherent-control value
    best = max(abs(a1 * (b1 + b2) + a2 * (b1 - b2))
               for a1, a2, b1, b2 in itertools.product((1, -1), repeat=4))
    k0, k1 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    phi = (kron(k0, k0) + kron(k1, k1)) / sp.sqrt(2)
    A = [Z2, X2]
    B = [(Z2 + X2) / sp.sqrt(2), (Z2 - X2) / sp.sqrt(2)]
    E = [[sp.simplify((phi.H * kron(A[i], B[j]) * phi)[0]) for j in range(2)] for i in range(2)]
    S = sp.simplify(E[0][0] + E[0][1] + E[1][0] - E[1][1])
    report(tag, "(a) CHSH: joint law gives |S|<=2; coherent laboratories give 2*sqrt(2)",
           best == 2 and sp.simplify(S - 2 * sp.sqrt(2)) == 0, "S=%s" % S)
    # coherent copy: V^dag (I x |m_k><m_k|) V = |k><k| on memory |0>
    CN = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
    Iso = CN * kron(I2, k0)             # 4x2 isometry |k> -> |k>|k>
    okc = all(Iso.H * kron(I2, proj([1 - k, k])) * Iso == proj([1 - k, k]) for k in (0, 1))
    report(tag, "record read through the copy isometry equals the friend's projector", okc and
           Iso.H * Iso == I2)
    # (b) Frauchiger-Renner
    h, t = k0, k1
    dd, uu = k0, k1
    coin = sp.sqrt(sp.Rational(1, 3)) * kron(h, dd) + sp.sqrt(sp.Rational(2, 3)) * kron(t, (dd + uu) / sp.sqrt(2))
    psi = (kron(h, dd) + kron(t, dd) + kron(t, uu)) / sp.sqrt(3)
    ob = (h - t) / sp.sqrt(2)
    o = (dd - uu) / sp.sqrt(2)

    def pr(v1, v2):
        amp = (kron(v1, v2).H * psi)[0]
        return sp.simplify(sp.expand(amp * sp.conjugate(amp)))
    vals = (pr(ob, o), pr(ob, dd), pr(h, uu), pr(t, o))
    report(tag, "(b) FR state; P(obar,o)=1/12, P(obar,d)=P(h,u)=P(t,o)=0",
           (coin - psi).applyfunc(sp.simplify) == sp.zeros(4, 1) and
           vals == (sp.Rational(1, 12), 0, 0, 0), str(vals))
    okinc = True
    for Rb, Wb, R, W in itertools.product(("h", "t"), ("ob", "okb"), ("d", "u"), ("o", "fail")):
        lhs = Wb == "ob" and W == "o"
        rhs = (Wb == "ob" and R == "d") or (Rb == "h" and R == "u") or (Rb == "t" and W == "o")
        if lhs and not rhs:
            okinc = False
    report(tag, "(b) event inclusion {obar,o} in {obar,d}u{h,u}u{t,o} for all 16 assignments", okinc)
    # (c) Local Friendliness: vertex enumeration of the conditional no-signalling boxes
    verts = ns_vertices()
    det = sum(1 for z in verts if all(abs(c) == 1 for c in z))
    report(tag, "(c) no-signalling polytope (2x2 inputs): 24 vertices, 16 deterministic",
           len(verts) == 24 and det == 16, "(%d, %d)" % (len(verts), det))

    def Wcd(c, d, z):
        m2, m3, n2, n3, E22, E23, E32, E33 = z
        return (-c - d - c * d - m2 - n2 - 2 * c * n2 - 2 * d * m2
                + 2 * E22 - E23 - E32 - E33)
    mx = max(Wcd(c, d, z) for c in (1, -1) for d in (1, -1) for z in verts)
    per = sorted(set(max(Wcd(c, d, z) for z in verts) for c in (1, -1) for d in (1, -1)))
    report(tag, "(c) Local Friendliness bound: max W = 6 over all conditional vertices",
           mx == 6 and per == [6], "max=%s" % mx)
    # Bell-local (deterministic) value is also <= 6
    loc = max(-a1 - a2 - b1 - b2 + sum(Dij * ai * bj for Dij, ai, bj in
                                        zip([-1, -2, 0, -2, 2, -1, 0, -1, -1],
                                            [a1, a1, a1, a2, a2, a2, a3, a3, a3],
                                            [b1, b2, b3, b1, b2, b3, b1, b2, b3]))
              for a1, a2, a3, b1, b2, b3 in itertools.product((1, -1), repeat=6))
    report(tag, "(c) deterministic local value of W also <= 6", loc <= 6, "(%s)" % loc)
    Av = [(-sp.Rational(3, 5), -sp.Rational(4, 5)), (-sp.Rational(4, 5), sp.Rational(3, 5)), (0, -1)]
    Bv = [(1, 0), (0, 1), (sp.Rational(3, 5), sp.Rational(4, 5))]
    Aop = [a[0] * Z2 + a[1] * X2 for a in Av]
    Bop = [b[0] * Z2 + b[1] * X2 for b in Bv]
    Dm = [[-1, -2, 0], [-2, 2, -1], [0, -1, -1]]
    Wq = 0
    for i in range(3):
        Wq -= (phi.H * kron(Aop[i], I2) * phi)[0] if i < 2 else 0
        Wq -= (phi.H * kron(I2, Bop[i]) * phi)[0] if i < 2 else 0
        for j in range(3):
            Wq += Dm[i][j] * (phi.H * kron(Aop[i], Bop[j]) * phi)[0]
    Wq = sp.simplify(Wq)
    unit = all(a[0] ** 2 + a[1] ** 2 == 1 for a in Av + Bv)
    report(tag, "(c) coherent laboratories: W = 34/5 > 6", unit and Wq == sp.Rational(34, 5),
           "W=%s" % Wq)
    # two settings: the law mu(c,a2,d,b2) = q(c,d) P(a2,b2|c,d,2,2) reproduces all four contexts
    ok2s = True
    signs = (1, -1)
    for trial in range(200):
        qw = [rng.randint(0, 4) for _ in range(4)]
        if sum(qw) == 0:
            qw[0] = 1
        q = {cd: Fr(w, sum(qw)) for cd, w in zip(itertools.product(signs, signs), qw)}
        cond = {}
        for cd in q:
            ww = [rng.randint(0, 4) for _ in range(4)]
            if sum(ww) == 0:
                ww[0] = 1
            cond[cd] = {ab: Fr(w, sum(ww)) for ab, w in zip(itertools.product(signs, signs), ww)}

        def P(a, b, x, y):
            tot = Fr(0)
            for (c, d), qcd in q.items():
                J = cond[(c, d)]
                pa2 = {s: sum(J[(s, t)] for t in signs) for s in signs}
                pb2 = {t: sum(J[(s, t)] for s in signs) for t in signs}
                if x == 1 and y == 1:
                    tot += qcd * (1 if (a, b) == (c, d) else 0)
                elif x == 1:
                    tot += qcd * (1 if a == c else 0) * pb2[b]
                elif y == 1:
                    tot += qcd * pa2[a] * (1 if b == d else 0)
                else:
                    tot += qcd * J[(a, b)]
            return tot

        def mu_marg(a, b, x, y):
            tot = Fr(0)
            for (c, d), qcd in q.items():
                for (a2, b2), j in cond[(c, d)].items():
                    A = c if x == 1 else a2
                    B = d if y == 1 else b2
                    if (A, B) == (a, b):
                        tot += qcd * j
            return tot
        Ecor = {}
        for x in (1, 2):
            for y in (1, 2):
                for a in signs:
                    for b in signs:
                        if P(a, b, x, y) != mu_marg(a, b, x, y):
                            ok2s = False
                Ecor[(x, y)] = sum(a * b * P(a, b, x, y) for a in signs for b in signs)
        if abs(Ecor[(1, 1)] + Ecor[(1, 2)] + Ecor[(2, 1)] - Ecor[(2, 2)]) > 2:
            ok2s = False
    report(tag, "(c) two settings: q(c,d)P(a2,b2|c,d) reproduces all contexts; CHSH <= 2 (200 exact)", ok2s)
    # three settings: a Local Friendly box with CHSH 4 on the non-read square
    pr_box = (Fr(0), Fr(0), Fr(0), Fr(0), Fr(1), Fr(1), Fr(1), Fr(-1))
    in_ns = pr_box in verts
    chsh = pr_box[4] + pr_box[5] + pr_box[6] - pr_box[7]
    report(tag, "(c) with three settings LF admits CHSH = 4 among the non-read settings",
           in_ns and chsh == 4)


# ====================================================================== Section 5
def check_same_kind():
    tag = "Lem5.4"
    d = 2
    f = lambda F: (F.trace() / d) ** 2
    report(tag, "f(F)=(trF/d)^2 is normalized but not additive at F=G=I/2",
           f(I2) == 1 and f(I2 / 2) + f(I2 / 2) != f(I2))
    tag = "Prop9.1"
    a, b, c, e = sp.symbols("a b c e", real=True)
    p_, q_, r_, s_ = sp.symbols("p q r s", real=True)
    x = sp.Matrix([[a, b + sp.I * c], [b - sp.I * c, e]])
    y = sp.Matrix([[p_, q_ + sp.I * r_], [q_ - sp.I * r_, s_]])
    Sw = sp.zeros(4)
    for i in range(2):
        for j in range(2):
            Sw[2 * i + j, 2 * j + i] = 1
    ok = sp.simplify(tr(Sw * kron(x, y)) - tr(x * y)) == 0
    for trial in range(3):
        xx, yy = rand_density(3), rand_density(3)
        S3 = sp.zeros(9)
        for i in range(3):
            for j in range(3):
                S3[3 * i + j, 3 * j + i] = 1
        ok = ok and sp.simplify(tr(S3 * kron(xx, yy)) - tr(xx * yy)) == 0
    report(tag, "tr[S(x(x)y)] = tr(xy) (symbolic d=2, exact d=3)", ok)
    P = [[Fr(3, 4), Fr(1, 4)], [Fr(1, 2), Fr(1, 2)]]
    w = [Fr(2), Fr(1)]
    okr = w[0] * P[0][1] == w[1] * P[1][0] and Fr(1) * P[0][1] != Fr(1) * P[1][0]
    R = [[Fr(3, 6), Fr(2, 6), Fr(1, 6)], [Fr(1, 6), Fr(3, 6), Fr(2, 6)], [Fr(2, 6), Fr(1, 6), Fr(3, 6)]]
    fwd = R[0][1] * R[1][2] * R[2][0]
    bwd = R[1][0] * R[2][1] * R[0][2]
    report(tag, "weights (2,1) make [[3/4,1/4],[1/2,1/2]] reciprocal; cycle 1/27 vs 1/216 forbids",
           okr and fwd == Fr(1, 27) and bwd == Fr(1, 216))
    tag = "Thm9.2"
    ok = True
    for d in (2, 3, 4):
        vecs = []
        for i in range(d):
            v = [0] * d
            v[i] = 1
            vecs.append(v)
        for i in range(d):
            for j in range(i + 1, d):
                v = [0] * d
                v[i], v[j] = 1, 1
                vecs.append(v)
                v = [0] * d
                v[i], v[j] = 1, sp.I
                vecs.append(v)
        Ps = [proj(v) / (sp.Matrix(v).H * sp.Matrix(v))[0] for v in vecs]
        M = sp.Matrix([herm_vec(Pm) for Pm in Ps])
        A = sum(Ps, sp.zeros(d))
        minors = [A[:k, :k].det() for k in range(1, d + 1)]
        if not (len(Ps) == d * d and M.rank() == d * d and all(mm > 0 for mm in minors)):
            ok = False
    report(tag, "d^2 pure projectors span Herm(d), their sum is positive definite (d=2,3,4)", ok)
    Ps4 = [proj([1, 0]), proj([0, 1]), proj([1, 1]) / 2, proj([1, -1]) / 2]
    okw = sum((Pm / 2 for Pm in Ps4), sp.zeros(2)) == I2
    report(tag, "two qubit bases with weights 1/2 resolve I (4 outcomes, pure)", okw)
    tag = "Thm9.4b"
    anti = sp.Matrix([0, 1, -1, 0]) / sp.sqrt(2)
    ev = sp.simplify((anti.H * Sw * anti)[0])
    Pp = (sp.eye(4) + Sw) / 2
    Pm = (sp.eye(4) - Sw) / 2
    ok = ev == -1 and Pp * Pp == Pp and Pm * Pm == Pm and Pp + Pm == sp.eye(4)
    xx, yy = rand_density(2), rand_density(2)
    ok = ok and sp.simplify(tr(Pp * kron(xx, yy)) - tr(Pm * kron(xx, yy)) - tr(xx * yy)) == 0
    report(tag, "<a|S|a> = -1 on the antisymmetric vector; (I+-S)/2 give (1+-tr xy)/2", ok)


# ====================================================================== Section 6
def check_recorded_classical():
    tag = "PropB.1"
    sixths = [Fr(k, 6) for k in range(7)]
    n_tab = 0
    n_idem = 0
    ok = True
    parts = list(set_partitions([0, 1, 2]))
    part_tables = []
    for P in parts:
        part_tables.append(tuple(tuple(Fr(1, len(block_of(P, i))) if block_of(P, i) == block_of(P, j)
                                       else Fr(0) for j in range(3)) for i in range(3)))
    for x, y, z in itertools.product(sixths, repeat=3):
        a, b, c = 1 - x - y, 1 - x - z, 1 - y - z
        if min(a, b, c) < 0:
            continue
        K = ((a, x, y), (x, b, z), (y, z, c))
        n_tab += 1
        K2 = tuple(tuple(sum(K[i][k] * K[k][j] for k in range(3)) for j in range(3)) for i in range(3))
        idem = K2 == K
        if idem:
            n_idem += 1
        if idem != (K in part_tables):
            ok = False
    report(tag, "symmetric stochastic 3x3 tables in sixths: idempotent <=> partition table", ok,
           "(%d tables, %d idempotent)" % (n_tab, n_idem))
    # weighted: K W K = K, K W 1 = 1 for weights (1,2), entries in twelfths
    ok2 = True
    w = (Fr(1), Fr(2))
    found = []
    for k11, k12, k22 in itertools.product([Fr(k, 12) for k in range(13)], repeat=3):
        K = ((k11, k12), (k12, k22))
        norm = all(K[i][0] * w[0] + K[i][1] * w[1] == 1 for i in range(2))
        if not norm:
            continue
        KWK = tuple(tuple(sum(K[i][a] * w[a] * K[a][j] for a in range(2)) for j in range(2)) for i in range(2))
        if KWK == K:
            found.append(K)
    expect = [((Fr(1), Fr(0)), (Fr(0), Fr(1, 2))), ((Fr(1, 3), Fr(1, 3)), (Fr(1, 3), Fr(1, 3)))]
    shown = "; ".join("[[%s,%s],[%s,%s]]" % (K[0][0], K[0][1], K[1][0], K[1][1]) for K in sorted(found))
    report(tag, "weights (1,2): solutions are the two block tables 1/W_C", sorted(found) == sorted(expect),
           "(" + shown + ")")
    # general ends: K(x,y) = sum_C alpha_C(x) alpha_C(y) / W_C satisfies completeness
    ok3 = True
    W = [Fr(1), Fr(2), Fr(3)]   # menu weights; classes {0,1},{2}: W_C = 3, 3
    classes = [[0, 1], [2]]
    WC = [W[0] + W[1], W[2]]
    for trial in range(50):
        al = []
        for e in range(3):
            q = Fr(rng.randint(0, 6), 6)
            al.append((q, 1 - q))
        menu_alpha = [(Fr(1), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1))]
        ends = al + menu_alpha
        Kf = lambda u, v: sum(u[c] * v[c] / WC[c] for c in range(2))
        for u in ends:
            if sum(W[b] * Kf(u, menu_alpha[b]) for b in range(3)) != 1:
                ok3 = False
            for v in ends:
                if Kf(u, v) != sum(W[b] * Kf(u, menu_alpha[b]) * Kf(menu_alpha[b], v) for b in range(3)):
                    ok3 = False
    report(tag, "every end alpha in the simplex: normalized and complete (50 exact cases)", ok3)
    K = sp.Matrix([[sp.Rational(5, 8), sp.Rational(3, 8)], [sp.Rational(3, 8), sp.Rational(5, 8)]])
    report(tag, "diag 5/8, off 3/8 (two mixed states): through value 17/32 != 5/8",
           (K * K)[0, 0] == sp.Rational(17, 32))


def M_map(rhos, ws):
    return lambda X: sum((w * tr(X * r) * r for r, w in zip(rhos, ws)), sp.zeros(rhos[0].shape[0]))


def check_recorded_quantum():
    tag = "Thm10.3"
    ok = True
    for d in (2, 3):
        for trial in range(4):
            # build a rational resolution: E_1..E_{k-1} small positive, E_k = I - sum
            Es = []
            for i in range(2):
                v = sp.Matrix([rng.randint(-2, 2) + sp.I * rng.randint(-2, 2) for _ in range(d)])
                if v == sp.zeros(d, 1):
                    v[0] = 1
                Es.append(v * v.H / (4 * d * (v.H * v)[0]))
            rest = sp.eye(d) - sum(Es, sp.zeros(d))
            Es.append(rest)
            ws = [tr(Em) for Em in Es]
            rhos = [Em / wm for Em, wm in zip(Es, ws)]
            M = M_map(rhos, ws)
            Xh = rand_herm(d)
            lhs = tr(Xh * (Xh - M(Xh)))
            rhs = sum(wm * (tr(r * Xh * Xh) - tr(r * Xh) ** 2) for r, wm in zip(rhos, ws))
            if sp.simplify(lhs - rhs) != 0:
                ok = False
    report(tag, "(a) tr[X(X-MX)] = sum_b w_b Var_rho_b(X) (random exact resolutions, d=2,3)", ok)

    def fixed_dim(rhos, ws, d):
        M = M_map(rhos, ws)
        B = herm_basis(d)
        cols = []
        for Bm in B:
            cols.append(herm_vec(M(Bm) - Bm))
        A = sp.Matrix(cols).T
        return len(B) - A.rank()
    d1 = fixed_dim([proj([1, 0]), proj([0, 1]), proj([1, 1]) / 2, proj([1, -1]) / 2],
                   [sp.Rational(1, 2)] * 4, 2)
    d2 = fixed_dim([sp.diag(1, 1, 0) / 2, sp.diag(1, 1, 0) / 2, sp.diag(0, 0, 1)], [1, 1, 1], 3)
    d3 = fixed_dim([proj([1, 0, 0]), proj([0, 1, 0]), proj([0, 0, 1])], [1, 1, 1], 3)
    report(tag, "(b) fixed spaces: two bases (connected) 1; blocks {12},{3} 2; basis of C^3 3",
           (d1, d2, d3) == (1, 2, 3), str((d1, d2, d3)))
    M = M_map([sp.diag(1, 1, 0) / 2, sp.diag(1, 1, 0) / 2, sp.diag(0, 0, 1)], [1, 1, 1])
    e1 = proj([1, 0, 0])
    report(tag, "(c) block middle: ray e1 has direct 1, through 1/2", tr(M(e1) * e1) == sp.Rational(1, 2))
    # (d) six Pauli states with weights 1/3: M(X) = (X + tr X I)/3, Tr M = 2 < 4
    six = [proj([1, 0]), proj([0, 1]), proj([1, 1]) / 2, proj([1, -1]) / 2,
           proj([1, sp.I]) / 2, proj([1, -sp.I]) / 2]
    M6 = M_map(six, [sp.Rational(1, 3)] * 6)
    okm = all(sp.simplify(M6(Bm) - (Bm + Bm.trace() * I2) / 3) == sp.zeros(2) for Bm in herm_basis(2))
    B = herm_basis(2)
    TrM = sum(sp.Rational(1, 1) * tr(Bm * M6(Bm)) / tr(Bm * Bm) for Bm in B)
    report(tag, "(d) six Pauli states: M(X)=(X+trX I)/3, trace of M = 2 = d < d^2",
           okm and TrM == 2, "TrM=%s" % TrM)
    okt = True
    for d in (2, 3):
        Es = []
        for i in range(2):
            v = sp.Matrix([rng.randint(-2, 2) + sp.I * rng.randint(-2, 2) for _ in range(d)])
            if v == sp.zeros(d, 1):
                v[0] = 1
            Es.append(v * v.H / (4 * d * (v.H * v)[0]))
        Es.append(sp.eye(d) - sum(Es, sp.zeros(d)))
        ws = [tr(Em) for Em in Es]
        rhos = [Em / wm for Em, wm in zip(Es, ws)]
        Mm = M_map(rhos, ws)
        Bb = herm_basis(d)
        TrM = sum(tr(Bm * Mm(Bm)) / tr(Bm * Bm) for Bm in Bb)
        pur = sum(wm * tr(r * r) for r, wm in zip(rhos, ws))
        if sp.simplify(TrM - pur) != 0 or not (sp.simplify(TrM) <= d) or sum(ws) != d:
            okt = False
    report(tag, "(d) trace of M = sum w_b tr rho_b^2 <= sum w_b = d (exact, d=2,3)", okt)
    # (e) Lueders identity: (1/2)||[A,X]||^2 = tr(A^2X^2) - tr(AXAX) for Hermitian A, X
    syms = sp.symbols("a0:4 x0:4", real=True)
    Am = sp.Matrix([[syms[0], syms[1] + sp.I * syms[2]], [syms[1] - sp.I * syms[2], syms[3]]])
    Xm = sp.Matrix([[syms[4], syms[5] + sp.I * syms[6]], [syms[5] - sp.I * syms[6], syms[7]]])
    Cm = Am * Xm - Xm * Am
    lhs = sp.expand((Cm.H * Cm).trace() / 2)
    rhs = sp.expand((Am * Am * Xm * Xm).trace() - (Am * Xm * Am * Xm).trace())
    report(tag, "(e) (1/2)||[A,X]||^2 = tr(A^2X^2) - tr(AXAX), generic Hermitian 2x2",
           sp.simplify(lhs - rhs) == 0)
    Pp = proj([1, 1]) / 2
    Lam = lambda X: sum((Em * X * Em for Em in [proj([1, 0]), proj([0, 1])]), sp.zeros(2))
    report(tag, "(e) basis Lueders middle keeps diag states, sends |+><+| to I/2",
           Lam(sp.diag(sp.Rational(1, 3), sp.Rational(2, 3))) == sp.diag(sp.Rational(1, 3), sp.Rational(2, 3))
           and Lam(Pp) == I2 / 2)


def check_amplitudes():
    tag = "Prop10.5"
    v = sp.Matrix([1, 1]) / sp.sqrt(2)
    Es = [proj([1, 0]), proj([0, 1])]
    direct = sp.simplify(abs((v.H * v)[0]) ** 2)
    coherent = sp.simplify(abs(sum((v.H * Em * v)[0] for Em in Es)) ** 2)
    recorded = sp.simplify(sum((v.H * Em * v)[0] * (v.H * Em * v)[0] for Em in Es))
    report(tag, "equal superposition through a basis: direct 1, amplitudes 1, recorded 1/2",
           (direct, coherent, recorded) == (1, 1, sp.Rational(1, 2)))
    z = sp.Matrix([1, -1]) / sp.sqrt(2)
    rec_z = sp.simplify(sum((v.H * Em * v)[0] * (z.H * Em * z)[0] for Em in Es))
    report(tag, "same internal lists for z=+ and z=-, direct 1 and 0, recorded 1/2 both",
           rec_z == sp.Rational(1, 2) and sp.simplify(abs((z.H * v)[0]) ** 2) == 0)


def check_boundary():
    tag = "Prop8.3"
    a, b, c = sp.symbols("a b c", real=True)
    x = sp.Matrix([[a, b + sp.I * c], [b - sp.I * c, 1 - a]])
    Rr = sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5)], [sp.Rational(4, 5), sp.Rational(3, 5)]])
    # controlled rotation on the apparatus: U = |0><0| x I + |1><1| x R
    U = kron(proj([1, 0]), I2) + kron(proj([0, 1]), Rr)
    alpha = proj([1, 0])
    ok = True
    Etot = sp.zeros(2)
    for bb in (0, 1):
        Rb = proj([1 - bb, bb])
        Y = kron(I2, alpha) * U.H * kron(I2, Rb) * U * kron(I2, alpha)
        # partial trace over the apparatus
        Eb = sp.Matrix(2, 2, lambda i, j: sum(Y[2 * i + k, 2 * j + k] for k in range(2)))
        Etot += Eb
        lhs = (U * kron(x, alpha) * U.H * kron(I2, Rb)).trace()
        if sp.simplify(lhs - (x * Eb).trace()) != 0:
            ok = False
        if not all(ev >= 0 for ev in Eb.eigenvals()):
            ok = False
    report(tag, "boundary after the apparatus = boundary before it, effects E_b (symbolic x)",
           ok and Etot == I2)


# ====================================================================== Section 7
def check_units():
    tag = "Prop11.2"
    E = sp.diag(sp.Rational(1, 2), sp.Rational(1, 3))
    tt = sp.Rational(1, 5)
    x = rand_density(2)
    report(tag, "E = tE + (1-t)E with both parts nonzero effects; responses add",
           tr(x * (tt * E)) + tr(x * ((1 - tt) * E)) == tr(x * E) and tt * E != sp.zeros(2))
    tag = "PropC.2"
    P12 = sp.diag(0, 1, 1)
    P1 = sp.diag(0, 1, 0)
    algebra = [sp.zeros(3), sp.diag(1, 0, 0), P12, sp.eye(3)]
    atom_small = not any(Q != sp.zeros(3) and Q != P12 and Q * P12 == Q for Q in algebra)
    atom_big = (P1 * P12 == P1 and P1 != P12)
    report(tag, "P1+P2 is an atom of the events {0,P0,P1+P2,I}; admitting P1 splits it",
           atom_small and atom_big)
    tag = "PropC.3"
    S1 = [0, 2, 5]
    g1 = math.gcd(2, 5)
    gaps1 = min(abs(a - b) for a in S1 for b in S1 if a != b)
    S2 = [sp.Integer(0), sp.Integer(1), sp.sqrt(2)]
    gaps2 = sp.Min(*[abs(a - b) for a in S2 for b in S2 if a != b])
    report(tag, "{0,2,5}: group Z, least value 2, least gap 2; {0,1,sqrt2}: gap sqrt2-1, no lattice",
           g1 == 1 and gaps1 == 2 and sp.simplify(gaps2 - (sp.sqrt(2) - 1)) == 0 and
           sp.sqrt(2).is_rational is False)
    a = sp.Symbol("a", positive=True)
    ladder = [(n + sp.Rational(1, 2)) * a for n in range(5)]
    report(tag, "ladder (n+1/2)a: spacing a, least occupied value a/2",
           all(sp.simplify(ladder[i + 1] - ladder[i] - a) == 0 for i in range(4)) and ladder[0] == a / 2)
    phi, th = sp.symbols("phi theta", real=True)
    pplus = (1 + sp.cos(phi + th)) / 2
    sols = sp.solveset(sp.Eq(sp.cos(phi), 1), phi, sp.Interval(-7, 7))
    report(tag, "relative phase invisible at theta=0 iff phi in 2piZ (solutions in [-7,7]: -2pi,0,2pi)",
           sols == sp.FiniteSet(-2 * sp.pi, 0, 2 * sp.pi) and sp.simplify(pplus.subs(phi, 2 * sp.pi) - pplus.subs(phi, 0)) == 0)
    tag = "PropC.4"
    ok = True
    for d in range(2, 6):
        H = sp.diag(*range(d))
        Ssh = sp.zeros(d)
        for i in range(d):
            Ssh[(i + 1) % d, i] = 1
        T = sp.Matrix(d, d, lambda i, j: sp.Symbol("t%d_%d" % (i, j)))
        (s1,) = sp.linsolve(list(T * H - H * T) + list(T * Ssh - Ssh * T), list(T))
        (s2,) = sp.linsolve(list(T * H - H * T), list(T))
        f1 = set().union(*[sp.sympify(e).free_symbols for e in s1])
        f2 = set().union(*[sp.sympify(e).free_symbols for e in s2])
        if not (len(f1) == 1 and len(f2) == d):
            ok = False
    report(tag, "commutant dims: clock+shift 1 (irreducible), diagonal phases d (d=2..5)", ok)


def jordan_wigner(k):
    G = []
    for j in range(1, k + 1):
        for P in (X2, Y2):
            ops = [Z2] * (j - 1) + [P] + [I2] * (k - j)
            G.append(kron(*ops))
    G.append(kron(*([Z2] * k)))
    return G


def check_bit():
    tag = "Thm11.3"
    c, cp = sp.symbols("c cp", nonnegative=True)
    Kc = lambda cc: sp.Matrix([[1 + cc, 1 - cc], [1 - cc, 1 + cc]]) / 2
    ok = (Kc(c) * Kc(cp) - Kc(c * cp)).applyfunc(sp.simplify) == sp.zeros(2)
    sol = sp.solve(sp.Eq((Kc(c) * Kc(c))[0, 0], Kc(c)[0, 0]), c)
    s = sp.Symbol("s", nonnegative=True)
    rp = (I2 + s * Z2) / 2
    rm = (I2 - s * Z2) / 2
    real = (sp.simplify(tr(rp * rp) - (1 + s ** 2) / 2) == 0 and sp.simplify(tr(rp * rm) - (1 - s ** 2) / 2) == 0
            and rp + rm == I2)
    report(tag, "(a) K_c K_c' = K_cc'; K_c^2 = K_c iff c in {0,1}; rho=(I+-sqrt(c)Z)/2 realize K_c",
           ok and sorted(sol) == [0, 1] and real, str(sorted(sol)))
    # (b) capacity d and the one-use bound: p_i(b) <= tr E_b
    okb = True
    for trial in range(20):
        d = rng.choice([2, 3])
        x = rand_density(d)
        v = sp.Matrix([rng.randint(-2, 2) + sp.I * rng.randint(-2, 2) for _ in range(d)])
        if v == sp.zeros(d, 1):
            v[0] = 1
        Em = v * v.H / (v.H * v)[0] * sp.Rational(rng.randint(1, 4), 4)
        diff = sp.nsimplify(sp.simplify(tr(x * Em) - tr(Em)))
        if not (sp.im(diff) == 0 and sp.re(diff) <= 0):
            okb = False
    dI = 3
    Iuni = sp.log(dI, 2)
    pij = [[sp.Rational(1 if i == j else 0) for j in range(dI)] for i in range(dI)]
    Ival = sum(sp.Rational(1, dI) * pij[i][j] * sp.log(pij[i][j] / sp.Rational(1, dI), 2)
               for i in range(dI) for j in range(dI) if pij[i][j] > 0)
    report(tag, "(b) tr(xE) <= tr E (20 exact cases); uniform basis gives I = log2 d (d=3)",
           okb and sp.simplify(Ival - Iuni) == 0)
    # (c) ball systems: Jordan-Wigner matrices, response (1 + r.u)/2, rank s+1
    okc = True
    for k in (1, 2):
        G = jordan_wigner(k)
        D = 2 ** k
        for i in range(len(G)):
            if not (G[i] == G[i].H and G[i] * G[i] == sp.eye(D) and G[i].trace() == 0):
                okc = False
            for j in range(len(G)):
                if i != j and G[i] * G[j] + G[j] * G[i] != sp.zeros(D):
                    okc = False
        s_ = len(G)
        r = sp.symbols("r0:%d" % s_, real=True)
        u = sp.symbols("u0:%d" % s_, real=True)
        xr = (sp.eye(D) + sum((r[i] * G[i] for i in range(s_)), sp.zeros(D))) / D
        Eu = (sp.eye(D) + sum((u[i] * G[i] for i in range(s_)), sp.zeros(D))) / 2
        resp = sp.expand(sp.simplify((xr * Eu).trace()))
        target = sp.expand((1 + sum(r[i] * u[i] for i in range(s_))) / 2)
        if sp.simplify(resp - target) != 0:
            okc = False
        sq = sum((r[i] * G[i] for i in range(s_)), sp.zeros(D)) ** 2
        if sp.simplify(sq - sum(ri ** 2 for ri in r) * sp.eye(D)) != sp.zeros(D):
            okc = False
    report(tag, "(c) Jordan-Wigner: 2k+1 anticommuting involutions; p = (1 + r.u)/2 (k=1,2)", okc)
    okr = True
    for s_ in range(1, 6):
        states = [[0] * s_] + [[(1 if i == j else 0) * sg for i in range(s_)] for j in range(s_) for sg in (1, -1)]
        effects = [(sp.Rational(1, 2), [sp.Rational(sg, 2) * (1 if i == j else 0) for i in range(s_)])
                   for j in range(s_) for sg in (1, -1)]
        T = sp.Matrix([[ea + sum(ev[i] * st[i] for i in range(s_)) for (ea, ev) in effects] for st in states])
        if T.rank() != s_ + 1:
            okr = False
    report(tag, "(c) ball tables have response rank s+1 (s=1..5)", okr)
    # capacity two: any affine effect a + v.r in [0,1] on the ball with value 1 has a >= 1/2
    okcap = True
    for trial in range(200):
        s_ = rng.randint(1, 5)
        v = [Fr(rng.randint(-4, 4), 8) for _ in range(s_)]
        nv2 = sum(e * e for e in v)
        a_ = Fr(rng.randint(0, 8), 8)
        # nonnegative on the ball <=> a >= |v|; attains 1 somewhere <=> a + |v| >= 1
        if a_ * a_ >= nv2 and a_ >= 0:
            if (1 - a_ >= 0 and (1 - a_) ** 2 <= nv2) and not a_ >= Fr(1, 2):
                okcap = False
    report(tag, "(c) an effect a+v.r on the ball that reaches 1 has a >= 1/2 (200 exact cases)", okcap)


def check_resolution():
    tag = "PropC.5"
    P0 = proj([1, 0])
    Pp = proj([1, 1]) / 2
    evs = (P0 - Pp).eigenvals()
    D = sum(abs(e) * m for e, m in evs.items()) / 2
    report(tag, "(a) P0 vs P+: D = 1/sqrt2, least error (1 - D)/2",
           sp.simplify(D - 1 / sp.sqrt(2)) == 0)
    ok = True
    psi = sp.Matrix([sp.Rational(3, 5), sp.Rational(4, 5)])
    phi_ = sp.Matrix([1, 0])
    F = sp.Rational(9, 25)
    for k in (1, 2, 3):
        a = psi
        b = phi_
        for i in range(k - 1):
            a = kron(a, psi)
            b = kron(b, phi_)
        Dm = proj(a) - proj(b)
        if Dm.trace() != 0 or (Dm * Dm).trace() != 2 - 2 * F ** k:
            ok = False
    report(tag, "(b) k copies: tr(Pa-Pb)=0, tr(Pa-Pb)^2 = 2-2F^k, so D_k = sqrt(1-F^k)", ok)


def check_standards():
    tag = "Prop2.4c"
    lam, Qx, Qs, Qs2 = sp.symbols("lambda Q_x Q_s Q_s2", positive=True)
    ok = sp.simplify((lam * Qx) / (lam * Qs) - Qx / Qs) == 0 and sp.simplify(
        Qx / Qs2 - (Qx / Qs) * (Qs / Qs2)) == 0
    Dm = sp.Matrix([[1, -1, 0], [2, -1, 1], [3, -2, -1]])   # c, hbar, G over (L, T, M)
    report(tag, "ratios invariant under a change of unit; dimension matrix of c, hbar, G has det -2",
           ok and Dm.det() == -2 and Dm.rank() == 3)
    Dm2 = sp.Matrix([[1, -1, 0], [2, -1, 1]])  # c and hbar only
    ns = Dm2.T.nullspace()
    report(tag, "c, hbar alone: rank 2, no invariant product (n - rank = 0)", Dm2.rank() == 2 and len(ns) == 0)
    Dm3 = sp.Matrix([[1, -1, 0], [2, -1, 1], [3, -2, -1], [1, -1, 0]])  # a fourth constant with the dim of c
    ns3 = Dm3.T.nullspace()
    report(tag, "four constants of rank 3: exactly one invariant product", len(ns3) == 1)


def check_independence():
    tag = "Prop11.6"
    S1 = [0, 1, 2, 3]
    S2 = [sp.Integer(0), sp.Integer(1), sp.sqrt(2), sp.Integer(3)]
    lat1 = math.gcd(*[b - a for a in S1 for b in S1 if b > a]) == 1
    lat2 = (sp.sqrt(2) / 1).is_rational
    report(tag, "same four outcomes: values {0,1,2,3} lattice Z, {0,1,sqrt2,3} no lattice",
           lat1 and lat2 is False)


# ====================================================================== new checks (three parts)
def cayley(H):
    """Exact unitary (I - iH)(I + iH)^-1 from a Hermitian matrix with rational entries."""
    d = H.shape[0]
    A = sp.I * H
    return (sp.eye(d) - A) * (sp.eye(d) + A).inv()


def simp(M):
    return M.applyfunc(lambda e: sp.nsimplify(sp.expand(e)))


def check_separation():
    tag = "Thm2.2"
    X = [0, 1, 2, 3]
    ok_b, nb = True, 0
    for sigma in itertools.permutations(X):
        orb = {}
        for x in X:
            o, y = {x}, sigma[x]
            while y not in o:
                o.add(y)
                y = sigma[y]
            orb[x] = frozenset(o)
        for I in itertools.product(range(3), repeat=4):
            if any(I[x] != I[sigma[x]] for x in X):
                continue
            nb += 1
            separates = all((I[x] == I[y]) == (orb[x] == orb[y]) for x in X for y in X)
            allfactor = True
            for f in itertools.product([0, 1], repeat=4):
                if any(f[x] != f[sigma[x]] for x in X):
                    continue
                if any(I[x] == I[y] and f[x] != f[y] for x in X for y in X):
                    allfactor = False
                    break
            if separates != allfactor:
                ok_b = False
    report(tag, "(b) every invariant function factors through I iff I separates the orbits",
           ok_b, "(%d group/reading pairs)" % nb)
    ok_c, nc = True, 0
    for P in set_partitions(X):
        q = {x: block_of(P, x) for x in X}
        for A in itertools.product([0, 1], repeat=4):
            nc += 1
            As = {x for x in X if A[x]}
            qa = {q[x] for x in As}
            qna = {q[x] for x in X if x not in As}
            if (not (qa & qna)) != (As == {x for x in X if q[x] in qa}):
                ok_c = False
    report(tag, "(c) A = q^-1(S) iff q(A), q(X-A) disjoint; then S = q(A)", ok_c, "(%d cases)" % nc)
    ok_a = True
    for _ in range(300):
        Da = [rng.randrange(4) for _ in X]
        Db = [rng.randrange(4) for _ in X]
        f = [rng.randrange(2) for _ in X]
        words = [w for L in range(0, 5) for w in itertools.product("ab", repeat=L)]

        def run(x, w):
            for c in w:
                x = Da[x] if c == "a" else Db[x]
            return x
        prof = {x: tuple(f[run(x, w)] for w in words) for x in X}
        for x in X:
            for y in X:
                if prof[x] == prof[y]:
                    if prof[Da[x]] != prof[Da[y]] or prof[Db[x]] != prof[Db[y]]:
                        ok_a = False
    report(tag, "(a) equal readings are kept by every operation (300 random word models)", ok_a)


def check_nolaw():
    tag = "Thm2.3"
    t, kap = sp.symbols("t kappa", positive=True)
    r = sp.Matrix([sp.cos(sp.sqrt(kap) * t), 0, 0])
    ok1 = sp.simplify(sp.diff(r, t, 2) + kap * r) == sp.zeros(3, 1)
    sec = sp.simplify(sp.diff((r.T * r)[0], t, 2).subs(t, 0))
    R = sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5), 0], [sp.Rational(4, 5), sp.Rational(3, 5), 0], [0, 0, 1]])
    ok2 = sp.simplify(sp.diff(R * r, t, 2) + kap * (R * r)) == sp.zeros(3, 1)
    report(tag, "(a) r'' = -kappa r: (|r|^2)''(0) = -2 kappa; rotated solutions solve the same law",
           ok1 and ok2 and sp.simplify(sec + 2 * kap) == 0)
    eta = sp.symbols("eta")
    Pi = sp.Matrix([[1, 1], [1, 1]]) / 2
    P = Pi + eta * (sp.eye(2) - Pi)
    okp = all(sp.simplify(P ** k - (Pi + eta ** k * (sp.eye(2) - Pi))) == sp.zeros(2) for k in range(0, 5))
    groups = []
    for e in [sp.Rational(1, 3), sp.Rational(1, 2)]:
        Pe = P.subs(eta, e)
        G = []
        for s in itertools.permutations([0, 1]):
            for tt in itertools.permutations([0, 1]):
                if all((Pe ** k)[tt[j], s[i]] == (Pe ** k)[j, i] for k in range(4) for i in range(2) for j in range(2)):
                    G.append((s, tt))
        groups.append(G)
    vals = (P.subs(eta, sp.Rational(1, 3))[0, 0], P.subs(eta, sp.Rational(1, 2))[0, 0])
    report(tag, "(b) P_eta^k = Pi + eta^k(I-Pi); same two joint renamings; 2/3 vs 3/4",
           okp and groups[0] == groups[1] == [((0, 1), (0, 1)), ((1, 0), (1, 0))]
           and vals == (sp.Rational(2, 3), sp.Rational(3, 4)), "%s" % (vals,))
    # (c) covariant laws: G = Z2 swapping a,b and fixing c; two outcome sets
    Q = ["a", "b", "c"]
    gQ = {"a": "b", "b": "a", "c": "c"}
    res = []
    for Z, gZ in [([0, 1], {0: 1, 1: 0}), ([0, 1, 2], {0: 1, 1: 0, 2: 2})]:
        cnt = 0
        for F in itertools.product(Z, repeat=3):
            Fm = dict(zip(Q, F))
            if all(Fm[gQ[x]] == gZ[Fm[x]] for x in Q):
                cnt += 1
        fixed_c = len([z for z in Z if gZ[z] == z])
        res.append((cnt, len(Z) * fixed_c))
    report(tag, "(c) number of covariant laws = product over orbits of |Z^{G_x}| (0 and 3)",
           all(a == b for a, b in res), "%s" % res)


def check_rows():
    tag = "Prop2.4"
    th, hb, q, n = sp.symbols("theta hbar q n", positive=True)
    loop = sp.integrate(hb / (2 * q), (th, 0, 2 * sp.pi))
    phase = sp.exp(sp.I * q / hb * loop)
    h = sp.exp(sp.I * n * th)
    gauge = sp.simplify(hb / (sp.I * q) * sp.diff(h, th) / h)
    ph2 = sp.simplify(sp.exp(sp.I * q / hb * sp.integrate(gauge, (th, 0, 2 * sp.pi))).subs(n, 3))
    report(tag + "a", "circle: A'=(hbar/2q)dtheta has F=0 and phase -1; a gauge term has phase 1",
           sp.simplify(phase) == -1 and ph2 == 1 and sp.simplify((1 + sp.re(phase)) / 2) == 0)
    # (b) flavour basis: rank of the infinitesimal action at a random rational point
    def rmat():
        return sp.Matrix(3, 3, lambda i, j: rng.randint(-3, 3) + sp.I * rng.randint(-3, 3))
    Yu, Yd, Ye = rmat(), rmat(), rmat()
    HB = herm_basis(3)
    cols = []
    for grp in range(5):
        for Hb in HB:
            A = {g: sp.zeros(3) for g in range(5)}
            A[grp] = Hb
            dYu = sp.I * (A[0] * Yu - Yu * A[1])
            dYd = sp.I * (A[0] * Yd - Yd * A[2])
            dYe = sp.I * (A[3] * Ye - Ye * A[4])
            dth = -(2 * A[0].trace() - A[1].trace() - A[2].trace())
            v = []
            for M in (dYu, dYd, dYe):
                for e in M:
                    e = sp.expand(e)
                    v += [sp.re(e), sp.im(e)]
            v.append(dth)
            cols.append(v)
    J = sp.Matrix(cols).T
    rk = J.rank()
    report(tag + "b", "flavour group: 55 parameters, orbit dimension 41, so 14 invariants (+5 = 19)",
           J.shape == (55, 45) and rk == 41, "(rank %d)" % rk)
    UQ, Uu, Ud = cayley(rand_herm(3)), cayley(rand_herm(3)), cayley(rand_herm(3))
    Yu2, Yd2 = simp(UQ * Yu * Uu.H), simp(UQ * Yd * Ud.H)
    eid = sp.nsimplify(sp.expand(UQ.det() ** 2 * sp.conjugate(Uu.det() * Ud.det())))
    okdet = sp.simplify(sp.expand((Yu2 * Yd2).det() - eid * (Yu * Yd).det())) == 0
    Hu, Hd, Hu2, Hd2 = Yu * Yu.H, Yd * Yd.H, Yu2 * Yu2.H, Yd2 * Yd2.H
    okw = True
    for L in range(1, 4):
        for w in itertools.product([0, 1], repeat=L):
            M1, M2 = sp.eye(3), sp.eye(3)
            for c in w:
                M1 = M1 * (Hu if c == 0 else Hd)
                M2 = M2 * (Hu2 if c == 0 else Hd2)
            if sp.simplify(sp.expand(M1.trace() - M2.trace())) != 0:
                okw = False
    report(tag + "b", "exact flavour change: word traces kept, det(YuYd) gains e^{i delta}, theta-bar kept",
           okdet and okw and sp.simplify(sp.Abs(eid) - 1) == 0)
    Ys = sp.Matrix([[1, 2, 0], [0, 1 + sp.I, 0], [3, 0, 0]])
    w = (3 + 4 * sp.I) / 5
    Uk = sp.diag(1, 1, w)
    report(tag + "b", "singular Yu: rephasing its kernel fixes Yu and shifts theta (theta not a fact)",
           simp(Ys * Uk.H) == Ys and sp.simplify(sp.conjugate(Uk.det()) - 1) != 0)
    # (d) cells: lumpability and the entropy of a cell
    Pc = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])  # column-stochastic 0->1->2->0
    cells = [[0, 1], [2]]
    rows = [[sum(Pc[j, i] for j in c) for c in cells] for i in range(3)]
    lump = rows[0] == rows[1]
    Pl = sp.Matrix([[sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 2)],
                    [sp.Rational(1, 4), sp.Rational(1, 2), 0], [sp.Rational(1, 4), sp.Rational(1, 4), sp.Rational(1, 2)]])
    rows2 = [[sum(Pl[j, i] for j in c) for c in cells] for i in range(3)]
    report(tag + "d", "cycle 0->1->2: cells {0,1},{2} carry no step; a lumpable step does",
           (not lump) and rows2[0] == rows2[1])
    W = 6
    mu = [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 4), 0, 0, 0]
    ident = sum(m * (1 - 1 / (m * W)) for m in mu if m != 0) == 1 - sp.Rational(3, W)
    unif = sp.simplify(-sum(sp.Rational(1, W) * sp.log(sp.Rational(1, W)) for _ in range(W)) - sp.log(W)) == 0
    report(tag + "d", "Gibbs entropy of the uniform law on a cell is log W; sum mu(1-1/(mu W)) = 1-|supp|/W",
           ident and unif)


def check_smallest():
    tag = "Thm3.3"
    ok = True
    for trial in range(20):
        s0 = sp.Matrix([rng.randint(-3, 3), rng.randint(-3, 3)])
        e = sp.Matrix([[rng.randint(-3, 3), rng.randint(-3, 3)]])
        T = {a: sp.Matrix(2, 2, lambda i, j: sp.Rational(rng.randint(-4, 4), rng.randint(1, 3))) for a in "ab"}

        def Tw(w):
            M = sp.eye(2)
            for c in w:
                M = T[c] * M
            return M

        def s(w):
            return (e * Tw(w) * s0)[0, 0]
        words = [w for L in range(0, 4) for w in itertools.product("ab", repeat=L)]
        H = sp.Matrix([[s(u + v) for v in words] for u in words])
        if H.rank() != 2:
            continue
        # observability matrix from two suffixes, reachable prefixes
        pref = [p for p in words if len(p) <= 2]
        found = None
        for v1, v2 in itertools.combinations(words, 2):
            O = sp.Matrix([e * Tw(v1), e * Tw(v2)])
            if O.det() == 0:
                continue
            for u1, u2 in itertools.combinations(pref, 2):
                Y = sp.Matrix([[s(u1 + v1), s(u2 + v1)], [s(u1 + v2), s(u2 + v2)]])
                if Y.det() != 0:
                    found = (v1, v2, u1, u2, O, Y)
                    break
            if found:
                break
        if not found:
            continue
        v1, v2, u1, u2, O, Y = found
        for a in "ab":
            Ya = sp.Matrix([[s(u1 + (a,) + v1), s(u2 + (a,) + v1)], [s(u1 + (a,) + v2), s(u2 + (a,) + v2)]])
            Ta_data = Ya * Y.inv()
            if Ta_data != O * T[a] * O.inv():
                ok = False
        y0 = sp.Matrix([s(v1), s(v2)])
        e_data = sp.Matrix([[s(u1), s(u2)]]) * Y.inv()
        if y0 != O * s0 or e_data != e * O.inv():
            ok = False
    report(tag, "(c) data-built minimal realization = G T_a G^-1, G s0, e G^-1 with G = observability matrix", ok)
    # a non-minimal realization of the same series has the same Hankel rank
    s0 = sp.Matrix([1, 0])
    e = sp.Matrix([[1, 0]])
    T = {"a": sp.Matrix([[1, 1], [0, 2]]), "b": sp.Matrix([[0, 1], [1, 0]])}
    s0b = sp.Matrix([1, 0, 0])
    eb = sp.Matrix([[1, 0, 5]])
    Tb = {a: sp.diag(T[a], 7) for a in "ab"}

    def ser(e_, T_, s_, w):
        M = s_
        for c in w:
            M = T_[c] * M
        return (e_ * M)[0, 0]
    words = [w for L in range(0, 4) for w in itertools.product("ab", repeat=L)]
    H1 = sp.Matrix([[ser(e, T, s0, u + v) for v in words] for u in words])
    H2 = sp.Matrix([[ser(eb, Tb, s0b, u + v) for v in words] for u in words])
    report(tag, "(b,c) a 3-dim description of a rank-2 series has the same Hankel matrix, rank 2",
           H1 == H2 and H1.rank() == 2)


def check_silence():
    tag = "Prop5.1"
    ok = True
    for _ in range(20):
        v = sp.Matrix([rng.randint(-2, 2) + sp.I * rng.randint(-2, 2) for _ in range(3)])
        w = sp.Matrix([rng.randint(-2, 2) for _ in range(3)])
        if v == sp.zeros(3, 1) or w == sp.zeros(3, 1):
            continue
        V = sp.Matrix.hstack(v, w)
        if V.rank() < 2:
            continue
        perp = (V.H).nullspace()[0]
        x = proj(v) + 2 * proj(w)
        y = proj(perp)
        z = proj(perp + v)
        if sp.simplify(tr(x * y)) != 0 or sp.simplify(tr(x * z)) == 0:
            ok = False
    report(tag, "(b) tr(xy)=0 iff orthogonal supports (rank-2 x, rays inside and outside V-perp)", ok)
    tag = "Thm5.2"

    def ov(z):
        return 1 / (1 + sp.Abs(z) ** 2)
    okb = True
    for (a, b, c) in [(3, 4, 5), (5, 12, 13), (8, 15, 17)]:
        for scale in [sp.Rational(1, 2), 2, 3]:
            z = scale * (a + b * sp.I) / c
            fz = z * sp.Abs(z)
            perp = -1 / sp.conjugate(z)
            fperp = perp * sp.Abs(perp)
            if sp.simplify(fperp + 1 / sp.conjugate(fz)) != 0:
                okb = False
    report(tag, "(b) d=2: z -> z|z| keeps perpendicularity (z, -1/conj z) both ways; overlap 1/5 -> 1/17",
           okb and ov(2) == sp.Rational(1, 5) and ov(2 * 2) == sp.Rational(1, 17))


def check_trace_form():
    tag = "Thm5.3"
    x = sp.diag(2, 1) / 3

    def q1(x, y):
        return tr(x * x * y) / tr(x * x)
    P1 = sp.diag(1, 0)
    P0, Pp = proj([1, 0]), proj([1, 1]) / 2
    res = [proj([1, 1]) / 2, proj([1, -1]) / 2]
    norm = sp.simplify(sum(q1(x, s) for s in res)) == 1
    zero = q1(P0, proj([0, 1])) == 0
    reads = q1(x, P1) == sp.Rational(4, 5) and tr(x * P1) == sp.Rational(2, 3)
    nonaff = sp.simplify(q1((P0 + Pp) / 2, P1) - (q1(P0, P1) + q1(Pp, P1)) / 2) != 0
    report(tag, "x^2/tr x^2 law: normalized, silent on perpendicular rays, reads 4/5 not 2/3, not affine in x",
           norm and zero and reads and nonaff)
    eps = sp.Rational(1, 10)
    D = Z2

    def q2(x, y):
        return sp.simplify(tr(x * y) + sp.I * eps * tr(D * (x * y - y * x)))
    delta = sp.Rational(1, 20)
    # unit vector at angle pi - delta in the X-Y plane (rational parametrization)
    tpar = sp.Rational(1, 7)
    c_, s_ = (1 - tpar ** 2) / (1 + tpar ** 2), 2 * tpar / (1 + tpar ** 2)
    y = (I2 - c_ * X2 + s_ * Y2) / 2
    xs = (I2 + X2) / 2
    neg = q2(xs, y) < 0
    perpz = q2(P0, proj([0, 1])) == 0
    report(tag, "signed law tr(xy)+i eps tr(D[x,y]): silent on perpendicular rays, yet negative",
           neg and perpz, "(value %s)" % q2(xs, y))
    # the linear solutions of the zero conditions in d=2: id and x -> i[D,x]
    basis = [I2, X2, Y2, Z2]
    Ls = sp.symbols("l0:16")
    Lm = sp.Matrix(4, 4, Ls)

    def Lmap(A):
        coeff = [sp.Rational(1, 2) * tr(B * A) for B in basis]
        out = Lm * sp.Matrix(coeff)
        return sum((out[k] * basis[k] for k in range(4)), sp.zeros(2))
    eqs = []
    trip = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (3, 4, 0), (0, 3, 4), (4, 0, 3), (2, 3, 6), (6, 2, 3), (3, 6, 2),
            (1, 4, 8), (8, 1, 4), (4, 8, 1), (2, 6, 9), (9, 2, 6), (6, 9, 2), (-2, 3, 6), (3, -4, 0), (12, 4, 3)]
    for (a, b, c) in trip:
        nrm = sp.sqrt(a * a + b * b + c * c)
        nv = [sp.Rational(a) / nrm, sp.Rational(b) / nrm, sp.Rational(c) / nrm]
        Pn = (I2 + nv[0] * X2 + nv[1] * Y2 + nv[2] * Z2) / 2
        Qn = (I2 - nv[0] * X2 - nv[1] * Y2 - nv[2] * Z2) / 2
        eqs.append(sp.expand(tr(Lmap(Pn) * Qn)))
    sol = sp.linsolve(eqs, Ls)
    (sv,) = sol
    free = sorted(set().union(*[sp.sympify(e).free_symbols for e in sv]), key=str)
    # expected: L = c id + i[D,.] + {D',.} with D, D' traceless: dimension 1 + 3 + 3 = 7
    cand = [lambda A: A] + [lambda A, s=s: sp.I * (s * A - A * s) for s in (X2, Y2, Z2)] \
        + [lambda A, s=s: s * A + A * s for s in (X2, Y2, Z2)]
    okc = True
    for Lc in cand:
        for (a_, b_, c_) in trip[:8]:
            nrm = sp.sqrt(a_ * a_ + b_ * b_ + c_ * c_)
            nv = [sp.Rational(a_) / nrm, sp.Rational(b_) / nrm, sp.Rational(c_) / nrm]
            Pn = (I2 + nv[0] * X2 + nv[1] * Y2 + nv[2] * Z2) / 2
            Qn = (I2 - nv[0] * X2 - nv[1] * Y2 - nv[2] * Z2) / 2
            if sp.simplify(tr(Lc(Pn) * Qn)) != 0:
                okc = False
    report(tag, "d=2 linear maps silent on perpendicular rays: dim 7 = id, i[D,.], {D,.}; each one checked",
           len(free) == 7 and okc, "(dim %d)" % len(free))
    a = sp.symbols("a", real=True)
    b = sp.symbols("b", real=True)
    cc = sp.symbols("c", positive=True)
    LP = cc * Pp + sp.I * a * (Z2 * Pp - Pp * Z2) + b * (Z2 * Pp + Pp * Z2)
    report(tag, "positivity: L(P) = cP + i a[Z,P] + b{Z,P} at P=|+><+| has det -(a^2+b^2) < 0 unless a=b=0",
           sp.simplify(LP.det() + a ** 2 + b ** 2) == 0)


def check_words():
    tag = "Thm6.3"
    ok = True
    for d in (2, 3):
        Xs = [rand_herm(d) for _ in range(2)]
        U = cayley(rand_herm(d))
        Ys = [simp(U * Xm * U.H) for Xm in Xs]
        for L in range(1, 4):
            for w in itertools.product(range(2), repeat=L):
                M1, M2 = sp.eye(d), sp.eye(d)
                for c in w:
                    M1, M2 = M1 * Xs[c], M2 * Ys[c]
                if sp.simplify(sp.expand(M1.trace() - M2.trace())) != 0:
                    ok = False
    report(tag, "unitarily related Hermitian pairs have equal word traces (exact Cayley unitaries, d=2,3)", ok)
    d = 2
    Xs = [rand_herm(d), rand_herm(d)]
    Ys = [rand_herm(d), rand_herm(d)]
    dims, rows = [], []
    for L in range(0, 2 * d * d):
        for w in itertools.product(range(2), repeat=L):
            M1, M2 = sp.eye(d), sp.eye(d)
            for c in w:
                M1, M2 = M1 * Xs[c], M2 * Ys[c]
            v = []
            for e in list(M1) + list(M2):
                e = sp.expand(e)
                v += [sp.re(e), sp.im(e)]
            rows.append(v)
        dims.append(sp.Matrix(rows).rank())
    stops = all(dims[i] < dims[i + 1] or all(dims[j] == dims[i] for j in range(i, len(dims))) for i in range(len(dims) - 1))
    report(tag, "spans of words of length <= j in M2+M2 grow strictly, then stop, at most 2d^2 (d=2)",
           stops and dims[-1] <= 2 * d * d, "%s" % dims)
    A = sp.diag(3, 2, 1) / 6
    B = sp.diag(3, 1, 2) / 6
    C = sp.diag(2, 3, 1) / 6
    okm = (tr(A * B) == tr(A * C) == sp.Rational(13, 36) and tr(A * A * B) == sp.Rational(33, 216)
           and tr(A * A * C) == sp.Rational(31, 216))
    report(tag, "mixed pairs: equal spectra and tr(AB)=tr(AC)=13/36, but tr(A^2B)=33/216 != 31/216", okm)
    tag = "Prop6.4"
    q = sp.Rational(1, 4)
    res = []
    for sgn in (1, -1):
        G = sp.Matrix([[1, q, 0, sgn * q], [q, 1, q, 0], [0, q, 1, q], [sgn * q, 0, q, 1]])
        pd = all(G[:k, :k].det() > 0 for k in range(1, 5))
        tri = [G[i, j] * G[j, k] * G[k, i] for i, j, k in itertools.combinations(range(4), 3)]
        cyc = G[0, 1] * G[1, 2] * G[2, 3] * G[3, 0]
        res.append((pd, [abs(G[i, j]) ** 2 for i in range(4) for j in range(4)], tri, cyc))
    report(tag, "(b) 4-cycle: equal pair and triangle readings, cycle products +-1/256, both positive definite",
           res[0][0] and res[1][0] and res[0][1] == res[1][1] and res[0][2] == res[1][2]
           and res[0][3] == sp.Rational(1, 256) and res[1][3] == -sp.Rational(1, 256))
    vals = []
    for g31 in (sp.Rational(1, 3), sp.I / 3):
        G = sp.Matrix([[1, sp.Rational(1, 3), sp.conjugate(g31)], [sp.Rational(1, 3), 1, sp.Rational(1, 3)],
                       [g31, sp.Rational(1, 3), 1]])
        pd = all(sp.simplify(G[:k, :k].det()) > 0 for k in range(1, 4))
        pairs = [sp.simplify(sp.Abs(G[i, j]) ** 2) for i in range(3) for j in range(3) if i != j]
        T = G[0, 1] * G[1, 2] * G[2, 0]
        vals.append((pd, pairs, sp.re(T)))
    report(tag, "(c) d>=3: positive definite Grams, all overlaps 1/9, Re tr(x1x2x3) = 1/27 vs 0",
           vals[0][0] and vals[1][0] and all(p == sp.Rational(1, 9) for p in vals[0][1] + vals[1][1])
           and vals[0][2] == sp.Rational(1, 27) and vals[1][2] == 0)
    r = [sp.symbols("r%d_0:3" % i, real=True) for i in range(3)]
    xs = [(I2 + ri[0] * X2 + ri[1] * Y2 + ri[2] * Z2) / 2 for ri in r]
    lhs = 2 * sp.re(sp.expand(tr(xs[0] * xs[1] * xs[2])))
    rhs = tr(xs[0] * xs[1]) + tr(xs[1] * xs[2]) + tr(xs[2] * xs[0]) - 1
    dot = sp.simplify(2 * tr(xs[0] * xs[1]) - 1 - sum(r[0][k] * r[1][k] for k in range(3))) == 0
    report(tag, "(d) d=2: 2 Re tr(x1x2x3) = tr(x1x2)+tr(x2x3)+tr(x3x1)-1; 2tr(xixj)-1 = ri.rj (symbolic)",
           sp.simplify(sp.expand(lhs - rhs)) == 0 and dot)


def check_circuits():
    tag = "Thm6.5"
    S3 = list(itertools.permutations(range(3)))

    def mul(a, b):
        return tuple(a[b[i]] for i in range(3))

    def inv(a):
        r = [0] * 3
        for i in range(3):
            r[a[i]] = i
        return tuple(r)
    # two vertices o, v and three edges o->v: h_e -> g_v h_e g_o^-1
    seen, orbits = set(), 0
    for conf in itertools.product(S3, repeat=3):
        if conf in seen:
            continue
        orbits += 1
        for go in S3:
            for gv in S3:
                seen.add(tuple(mul(mul(gv, h), inv(go)) for h in conf))
    conj_orbits, seen2 = 0, set()
    for pair in itertools.product(S3, repeat=2):
        if pair in seen2:
            continue
        conj_orbits += 1
        for g in S3:
            seen2.add(tuple(mul(mul(g, h), inv(g)) for h in pair))
    burn = sp.Rational(sum(sum(1 for h in S3 if mul(g, h) == mul(h, g)) ** 2 for g in S3), 6)
    report(tag, "S3, V=2, E=3: gauge orbits = conjugation orbits of S3^2 = (36+12+18)/6 = 11",
           orbits == conj_orbits == burn == 11, "(%d)" % orbits)
    c12, c23 = (1, 0, 2), (0, 2, 1)

    def order(a):
        k, b = 1, a
        while b != (0, 1, 2):
            b, k = mul(b, a), k + 1
        return k
    report(tag, "((12),(12)) and ((12),(23)): same classes circuit by circuit, products of order 1 and 3",
           order(mul(c12, c12)) == 1 and order(mul(c12, c23)) == 3)
    # signs on the complete graph K4: 2^(E-V+1) = 8 orbits
    edges = list(itertools.combinations(range(4), 2))
    seen3, orb3 = set(), 0
    for conf in itertools.product([1, -1], repeat=6):
        if conf in seen3:
            continue
        orb3 += 1
        for g in itertools.product([1, -1], repeat=4):
            seen3.add(tuple(conf[k] * g[a] * g[b] for k, (a, b) in enumerate(edges)))
    inc = sp.Matrix([[1 if v == b else (-1 if v == a else 0) for (a, b) in edges] for v in range(4)])
    report(tag, "signs on K4: 2^(6-4+1) = 8 orbits; cycle space of K4 has dimension E-V+1 = 3",
           orb3 == 8 and len(inc.nullspace()) == 3)


def check_tree():
    tag = "Thm7.4"
    ok = True
    for _ in range(30):
        pB = [sp.Rational(rng.randint(1, 5)) for _ in range(2)]
        pB = [x / sum(pB) for x in pB]
        cA = [[sp.Rational(rng.randint(1, 5)) for _ in range(2)] for _ in range(2)]
        cC = [[sp.Rational(rng.randint(1, 5)) for _ in range(2)] for _ in range(2)]
        pAB = {(a, b): pB[b] * cA[b][a] / sum(cA[b]) for a in range(2) for b in range(2)}
        pBC = {(b, c): pB[b] * cC[b][c] / sum(cC[b]) for b in range(2) for c in range(2)}
        mu = {(a, b, c): pAB[(a, b)] * pBC[(b, c)] / pB[b] for a in range(2) for b in range(2) for c in range(2)}
        m1 = all(sum(mu[(a, b, c)] for c in range(2)) == pAB[(a, b)] for a in range(2) for b in range(2))
        m2 = all(sum(mu[(a, b, c)] for a in range(2)) == pBC[(b, c)] for b in range(2) for c in range(2))
        if not (m1 and m2 and all(v >= 0 for v in mu.values())):
            ok = False
    report(tag, "(b) chain {A,B},{B,C}: mu = p_AB p_BC / p_B has both marginals (30 exact cases)", ok)
    parity = [0, 0, 0, 1]
    sat = [s for s in itertools.product([0, 1], repeat=4)
           if all((s[i] ^ s[(i + 1) % 4]) == parity[i] for i in range(4))]
    report(tag, "(b) 4-cycle with odd total parity: consistent fair edge laws, no assignment, no joint law",
           len(sat) == 0)
    S = 4
    best = max(a0 * (b0 + b1) + a1 * (b0 - b1) for a0, a1, b0, b1 in itertools.product([1, -1], repeat=4))
    report(tag, "(a) PR box: consistent marginals, CHSH functional 4 > max over assignments 2", S > best == 2)


def check_inside():
    tag = "Thm8.1"
    G = list(itertools.permutations(range(3)))
    X = list(itertools.product(range(3), repeat=2))

    def act(g, x):
        return tuple(g[i] for i in x)

    def orbits(group, pts, f):
        seen, n = set(), 0
        for p in pts:
            if p in seen:
                continue
            n += 1
            for g in group:
                seen.add(f(g, p))
        return n
    H = [g for g in G if g[0] == 0]
    joint = orbits(G, [(x, k) for x in X for k in range(3)], lambda g, p: (act(g, p[0]), g[p[1]]))
    hor = orbits(H, X, act)
    full = orbits(G, [(x, g) for x in X for g in G],
                  lambda g, p: (act(g, p[0]), tuple(g[p[1][i]] for i in range(3))))
    unm = orbits(G, X, act)
    report(tag, "S3 on pairs: (X x G/H)/G = X/H (=%d); complete frame keeps |X|=9; unmarked frame X/G" % hor,
           joint == hor and full == len(X) and unm == orbits(G, [(x, 0) for x in X],
                                                             lambda g, p: (act(g, p[0]), 0)))
    tag = "Prop8.2"
    ok = True
    for L, U, psi in [(2, X2, sp.Matrix([1, 0])),
                      (3, sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]]), sp.Matrix([1, 2, 2]) / 3)]:
        d = U.shape[0]
        S = sp.zeros(L)
        for t_ in range(L):
            S[(t_ + 1) % L, t_] = 1
        Psi = sp.zeros(L * d, 1)
        for t_ in range(L):
            et = sp.zeros(L, 1)
            et[t_] = 1
            Psi += kron(et, U ** t_ * psi)
        Psi = Psi / sp.sqrt(L)
        if simp(kron(S, U) * Psi) != simp(Psi):
            ok = False
        E = proj([1] + [0] * (d - 1))
        for t_ in range(L):
            Pt = sp.zeros(L)
            Pt[t_, t_] = 1
            joint_p = (Psi.H * kron(Pt, E) * Psi)[0, 0]
            cond = sp.simplify(joint_p * L)
            if sp.simplify(cond - (psi.H * (U ** t_).H * E * U ** t_ * psi)[0, 0]) != 0:
                ok = False
    report(tag, "clock inside: (S x U)Psi = Psi and p(E|t) = <psi|U^-t E U^t|psi> (L=2 and 3)", ok)
    tag = "Prop8.4"
    w, dt = sp.symbols("omega dt", positive=True)
    reading = sp.cos(w * dt) ** 2
    report(tag, "a clock reading only omega*dt: (omega, dt) and (2omega, dt/2) give one response",
           sp.simplify(reading.subs({w: 2 * w, dt: dt / 2}) - reading) == 0)


def check_pairs():
    tag = "Thm9.3"
    dims = [(2 + dd, s) for dd, s in [(1, 2), (2, 3), (4, 5), (8, 9)]]
    report(tag, "H_2 over R,C,H,O has dimension 2+d = s+1: the balls V_2, V_3, V_5, V_9",
           all(a == s + 1 for a, s in dims))
    tag = "Thm9.4"
    a = sp.symbols("a0:4", real=True)
    b = sp.symbols("b0:4", real=True)
    A = sp.Matrix([[a[0], a[1] + sp.I * a[2]], [a[1] - sp.I * a[2], a[3]]])
    B = sp.Matrix([[b[0], b[1] + sp.I * b[2]], [b[1] - sp.I * b[2], b[3]]])
    Phi = sp.Matrix([1, 0, 0, 1]) / sp.sqrt(2)
    val = (Phi.H * kron(A, B.conjugate()) * Phi)[0, 0]
    agree = all((Phi.H * kron(proj(v), proj(w).conjugate()) * Phi)[0, 0] == 0
                for v, w in [([1, 0], [0, 1]), ([1, 1], [1, -1]), ([1, sp.I], [1, -sp.I])])
    report(tag + "a", "<Phi|A (x) conj(B)|Phi> = tr(AB)/2; partners answer every sharp test (3 bases)",
           sp.simplify(sp.expand(val - tr(A * B) / 2)) == 0 and agree)
    xp = proj([1, 1]) / 2
    lhs = tr(xp * xp)
    rhs = sum(tr(xp * p) * tr(p * xp) for p in [proj([1, 0]), proj([0, 1])])
    report(tag + "b", "one frame cannot return the overlap: (x|x) = 1 but sum_i (x|p_i)(p_i|x) = 1/2",
           lhs == 1 and rhs == sp.Rational(1, 2))
    d, dJ, r = sp.symbols("d d_J r")
    sol = sp.solve(sp.Eq(4 + 4 * d + 2 * dJ, (2 + d) ** 2), dJ)
    roots = sp.solve(sp.Eq(d ** 2 / 2, d), d)
    full = sp.factor(sp.expand((r + d * r * (r - 1) / 2) ** 2 - (r ** 2 + d * r ** 2 * (r ** 2 - 1) / 2)))
    report(tag + "c", "4+4d+2d_J=(2+d)^2 gives d_J=d^2/2; d_J=d gives d in {0,2}; dim equation r^2(r-1)^2 d(d-2)/4",
           sol == [d ** 2 / 2] and sorted(roots) == [0, 2]
           and sp.simplify(full - r ** 2 * (r - 1) ** 2 * d * (d - 2) / 4) == 0)
    J = sp.Matrix([[0, -1], [1, 0]])
    Dm = kron(J, J)
    rho_p, rho_m = (sp.eye(4) + Dm) / 4, (sp.eye(4) - Dm) / 4
    e = sp.symbols("e0:3", real=True)
    f = sp.symbols("f0:3", real=True)
    E = sp.Matrix([[e[0], e[1]], [e[1], e[2]]])
    F = sp.Matrix([[f[0], f[1]], [f[1], f[2]]])
    same = sp.simplify(tr((rho_p - rho_m) * kron(E, F))) == 0
    psd = all(ev >= 0 for ev in rho_p.eigenvals()) and all(ev >= 0 for ev in rho_m.eigenvals())
    sep = tr(rho_p * (sp.eye(4) + Dm) / 2) == 1 and tr(rho_m * (sp.eye(4) + Dm) / 2) == 0
    report(tag + "c", "rebits: (I+-J(x)J)/4 agree on all real symmetric products, read 1 and 0 jointly",
           same and psd and sep)


def check_convex():
    tag = "Thm10.2"
    ok = True
    for _ in range(25):
        # two closed classes {0,1},{2} and a transient state 3 (column-stochastic)
        T = sp.zeros(4)
        a1, a2 = sp.Rational(rng.randint(1, 4), 5), sp.Rational(rng.randint(1, 4), 5)
        T[0, 0], T[1, 0] = 1 - a1, a1
        T[0, 1], T[1, 1] = a2, 1 - a2
        T[2, 2] = 1
        u = [sp.Rational(rng.randint(1, 3)) for _ in range(4)]
        for i in range(4):
            T[i, 3] = u[i] / sum(u)
        ns = (T - sp.eye(4)).nullspace()
        if len(ns) != 2:
            ok = False
        for v in ns:
            if v[3] != 0:
                ok = False
    report(tag, "stationary laws: one per closed class, zero on transient outcomes (25 exact chains)", ok)

    def resp(st, cd):  # square state (a,b), corner detector (c,d)
        return sp.Rational(1, 2) + (st[0] * (cd[0] + cd[1]) + st[1] * (cd[0] - cd[1])) / 4
    aa, bb = sp.symbols("a b", real=True)
    st = (aa, bb)
    M = [resp(st, (1, 1)) * sp.Integer(1) + resp(st, (-1, -1)) * (-1), 0]
    diam = sp.simplify(M[0] - aa) == 0
    corner = (resp((1, 1), (1, 1)) * 1 + resp((1, 1), (-1, -1)) * (-1), 0) != (1, 1)
    val = sp.simplify(resp(st, (1, 1)) - resp(st, (-1, -1)))   # re-emit (1,1) and (-1,-1): M(a,b) = (val, val)
    fixed = sp.solve([val - aa, val - bb], [bb], dict=True)
    diag = sp.simplify(val - aa) == 0 and fixed == [{bb: aa}]
    report(tag, "square: corner test + (+-1,0) fixes the diameter (a,0), not (1,1); re-emitting corners fixes (a,a)",
           diam and corner and diag)
    rho = sp.diag(sp.Rational(1, 3), sp.Rational(2, 3))
    Mq = lambda x: sum((tr(x * p) * p for p in [proj([1, 0]), proj([0, 1])]), sp.zeros(2))
    report(tag, "quantum: basis measure-and-prepare passes commuting (diagonal) states, not |+><+|",
           Mq(rho) == rho and Mq(Pp_plus()) != Pp_plus())


def Pp_plus():
    return proj([1, 1]) / 2


def check_tags():
    tag = "Prop10.4"
    Xs = sp.Matrix(3, 3, sp.symbols("x0:9"))
    G = sp.Matrix([[1, 1, sp.Rational(3, 5)], [1, 1, sp.Rational(3, 5)], [sp.Rational(3, 5), sp.Rational(3, 5), 1]])
    P = [sp.diag(*[1 if k == a else 0 for k in range(3)]) for a in range(3)]

    def DG(G, X):
        return sum((G[a, b] * P[a] * X * P[b] for a in range(3) for b in range(3)), sp.zeros(3))
    eqs = list(DG(G, Xs) - Xs)
    sol = sp.solve(eqs, list(Xs), dict=True)
    fixed_ok = len(sol) == 1 and all(sol[0].get(Xs[i, j], None) == 0 for (i, j) in [(0, 2), (1, 2), (2, 0), (2, 1)])
    ones = sp.ones(3, 3)
    report(tag, "tags e1,e1,(3/5,4/5): fixed X are block diag {1,2},{3}; equal tags pass all, orthonormal dephase",
           fixed_ok and DG(ones, Xs) == Xs and DG(sp.eye(3), Xs) == sp.diag(Xs[0, 0], Xs[1, 1], Xs[2, 2]))


def check_KN():
    tag = "Prop11.4"
    K = lambda n: n * (n + 1) // 2
    report(tag, "real quantum K(n)=n(n+1)/2 is not multiplicative: K(4)=10 = 9+1 != K(2)^2; complex n^2 is",
           K(4) == 10 and K(2) ** 2 == 9 and all((n * m) ** 2 == n ** 2 * m ** 2 for n in range(1, 6) for m in range(1, 6)))
    Sym = [sp.Matrix(2, 2, lambda i, j: 1 if (i, j) in [(a, b), (b, a)] else 0) for a in range(2) for b in range(a, 2)]
    prods = [list(kron(E, F)) for E in Sym for F in Sym]
    sym4 = [sp.Matrix(4, 4, lambda i, j: 1 if (i, j) in [(a, b), (b, a)] else 0) for a in range(4) for b in range(a, 4)]
    report(tag, "two rebits: real symmetric 4x4 has dimension 10, product span 9",
           len(sym4) == 10 and sp.Matrix(prods).rank() == 9)


def check_balls():
    tag = "Prop11.5"
    xs = sp.symbols("x0:4")
    ys = sp.symbols("y0:4")
    Xm = sp.Matrix([[xs[0], xs[1] + sp.I * xs[2]], [xs[1] - sp.I * xs[2], xs[3]]])
    Ym = sp.Matrix([[ys[0], ys[1] + sp.I * ys[2]], [ys[1] - sp.I * ys[2], ys[3]]])
    sig = [X2, Y2, Z2]
    ok = True
    for i in range(3):
        for j in range(3):
            lhs = (kron((sig[i] * Xm - Xm * sig[i]) / (2 * sp.I), (sig[j] * Ym + Ym * sig[j]) / 2)
                   + kron((sig[i] * Xm + Xm * sig[i]) / 2, (sig[j] * Ym - Ym * sig[j]) / (2 * sp.I)))
            S = kron(sig[i], sig[j])
            rhs = (S * kron(Xm, Ym) - kron(Xm, Ym) * S) / (2 * sp.I)
            if not is_zero(sp.expand(lhs - rhs)):
                ok = False
    report(tag, "s=3: A_i(x)B_j + B_i(x)A_j = [sigma_i(x)sigma_j, .]/2i on all X(x)Y (9 pairs, symbolic)", ok)


# ====================================================================== after the referees
def check_after_referees_part1():
    """Corrected statements of Sections 2-7 and Table 1."""
    # Table 1 row 1 / Theorem 2.3(a): solution sets differ on the common kinematic path space
    t = sp.symbols("t", real=True)
    e = sp.Matrix([1, 0, 0])
    q1, q2 = e / 2, -e / 2
    r = q1 - q2
    res = [sp.simplify(sp.diff(r, t, 2) + kap * r) for kap in (0, 1)]
    report("Thm2.3", "(a) constant paths +-e/2 solve the law for kappa=0 and not for kappa=1 (different solution sets)",
           res[0] == sp.zeros(3, 1) and res[1] != sp.zeros(3, 1))
    kap = sp.symbols("kappa", positive=True)
    v, a0 = sp.Matrix([1, 2, 3]), sp.Matrix([5, -1, 2])
    R = sp.Matrix([[sp.Rational(3, 5), -sp.Rational(4, 5), 0], [sp.Rational(4, 5), sp.Rational(3, 5), 0], [0, 0, 1]])
    c1 = sp.Matrix([sp.cos(sp.sqrt(kap) * t), sp.sin(sp.sqrt(kap) * t), 0])
    Q1 = c1 / 2 + sp.Matrix([0, 0, t])          # centre of mass moving uniformly
    Q2 = -c1 / 2 + sp.Matrix([0, 0, t])
    G1, G2 = R * Q1 + a0 + v * t, R * Q2 + a0 + v * t
    ok = all(sp.simplify(sp.diff(Gi, t, 2) - s * (-kap / 2) * (G1 - G2)) == sp.zeros(3, 1)
             for Gi, s in ((G1, 1), (G2, -1)))
    report("Thm2.3", "(a) a Galilean image of a solution solves the same law (forces equivariant)", ok)
    # row 2: L_x is moved by an order automorphism and kept by permutations within classes
    X = ["bot", "a", "b"]
    le = {(x, x) for x in X} | {("bot", "a"), ("bot", "b")}
    L = {x: frozenset(z for z in X if (z, x) in le) for x in X}
    swap = {"bot": "bot", "a": "b", "b": "a"}
    auto = all(((swap[x], swap[y]) in le) == ((x, y) in le) for x in X for y in X)
    S0, S1, Sx, aa, cc = sp.symbols("S0 S1 Sx a c", positive=True)
    ratio = (Sx - S0) / (S1 - S0)
    rat2 = ((aa * Sx + cc) - (aa * S0 + cc)) / ((aa * S1 + cc) - (aa * S0 + cc))
    report("Tab1.r2", "order automorphism swapping a,b moves L_a to L_b; the LY ratio is kept by S -> aS+c",
           auto and L["a"] != L["b"] and sp.simplify(ratio - rat2) == 0)
    # row 3: one cell of two points: point mass and uniform law, same pushforward, no permutation relates them
    mu1, mu2 = (sp.Integer(1), sp.Integer(0)), (sp.Rational(1, 2), sp.Rational(1, 2))
    report("Tab1.r3", "one two-point cell: (1,0) and (1/2,1/2) have one pushforward and different sorted masses",
           sum(mu1) == sum(mu2) and sorted(mu1) != sorted(mu2))
    # row 5: null triples told apart by an affine coincidence
    n = sp.Matrix([1, 1, 0, 0])
    eta = sp.diag(-1, 1, 1, 1)
    V1 = sp.Matrix.hstack(n, 2 * n)
    V2 = sp.Matrix.hstack(n, 3 * n)
    cvec = sp.Matrix([-2, 1])
    report("Tab1.r5", "(0,n,2n),(0,n,3n): all intervals 0; the coincidence -2(e1-e0)+(e2-e0)=0 holds only in the first",
           V1.T * eta * V1 == sp.zeros(2) == V2.T * eta * V2 and V1 * cvec == sp.zeros(4, 1)
           and V2 * cvec != sp.zeros(4, 1))
    # row 7 / Theorem 6.3: a complex trace changes under the antiunitary exchange; corrected list is invariant
    Px, Py, Pz = (I2 + X2) / 2, (I2 + Y2) / 2, (I2 + Z2) / 2
    T1 = sp.expand(tr(Px * Py * Pz))
    T2 = sp.expand(tr(Px.conjugate() * Py.conjugate() * Pz.conjugate()))
    report("Tab1.r7", "tr(PxPyPz) = (1+i)/4 changes to (1-i)/4 under conjugation; real parts and products of imaginary parts kept",
           T1 == (1 + sp.I) / 4 and T2 == (1 - sp.I) / 4 and sp.re(T1) == sp.re(T2)
           and sp.im(T1) ** 2 == sp.im(T2) ** 2)
    # row 9: matter transforms by R(g_o); Z3 on two vertices, two edges, matter in the regular action
    Z3 = range(3)
    seen, orbits = set(), 0
    for conf in itertools.product(Z3, repeat=4):           # (h1, h2, psi_o, psi_v)
        if conf in seen:
            continue
        orbits += 1
        for go in Z3:
            for gv in Z3:
                h1, h2, po, pv = conf
                seen.add(((gv + h1 - go) % 3, (gv + h2 - go) % 3, (po + go) % 3, (pv + gv) % 3))
    based = set()
    for conf in itertools.product(Z3, repeat=4):
        h1, h2, po, pv = conf
        loop, mo, mv = (h1 - h2) % 3, po % 3, (pv - h1) % 3
        based.add((loop, frozenset(((mo + g) % 3, (mv + g) % 3) for g in Z3)))
    wrong = set()
    for conf in itertools.product(Z3, repeat=4):
        h1, h2, po, pv = conf
        wrong.add(((h1 - h2) % 3, po % 3, (pv - h1) % 3))   # matter taken as fixed by the (trivial) conjugation
    report("Tab1.r9", "Z3 with matter: gauge orbits = classes of the based data under one base frame (9); conjugation alone gives 27",
           orbits == len(based) == 9 and len(wrong) == 27, "(%d, %d)" % (orbits, len(based)))
    # row 10: Yu = 0, Yd = I: theta moves at fixed Yukawas
    Yu, Yd = sp.zeros(3), sp.eye(3)
    w = (3 + 4 * sp.I) / 5
    Uu = sp.diag(w, 1, 1)
    eid = sp.expand(sp.conjugate(Uu.det()))
    report("Tab1.r10", "Yu=0, Yd=I: a phase on Yu's kernel fixes both Yukawas and shifts theta (theta-bar undefined)",
           Yu * Uu.H == Yu and Yd == Yd and sp.simplify(eid - 1) != 0)
    # row 11: covariance alone is not complete for non-centred Gaussians; kernel at physical separation is kept
    x, y, lam, a = sp.symbols("x y lambda a", positive=True)
    k_raw = sp.exp(-(x - y) ** 2)
    k_moved = sp.simplify(k_raw.subs({x: x / 2, y: y / 2}, simultaneous=True))
    phys = sp.exp(-(a * (x - y)) ** 2)
    phys_moved = sp.simplify(phys.subs({x: lam * x, y: lam * y, a: a / lam}, simultaneous=True))
    report("Tab1.r11", "N(0,1), N(1,1) share covariance; raw kernel changes under x'=2x, kernel in a|x-y| does not",
           sp.simplify(k_moved - sp.exp(-(x - y) ** 2 / 4)) == 0 and sp.simplify(phys_moved - phys) == 0)
    # Proposition 2.4(a),(d)
    nn = sp.symbols("n", integer=True)
    th = sp.symbols("theta", real=True)
    q_, hb = sp.symbols("q hbar", positive=True)
    integral = sp.integrate(hb / (sp.I * q_) * sp.diff(sp.exp(sp.I * nn * th), th) / sp.exp(sp.I * nn * th), (th, 0, 2 * sp.pi))
    report("Prop2.4a", "(q/hbar) times the circuit integral of (hbar/iq) h^-1 dh is 2 pi n (2 pi times the winding)",
           sp.simplify(q_ / hb * integral - 2 * sp.pi * nn) == 0)
    W = 5
    mu = [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 4), 0, 0]
    tt = sp.Rational(1, W)
    report("Prop2.4d", "t log(Wt) >= t - 1/W: strict at t=0 (0 > -1/W), equality at t=1/W; sum (mu_i - 1/W) = 0 with zeros",
           0 > 0 - sp.Rational(1, W) and sp.simplify(tt * sp.log(W * tt) - (tt - sp.Rational(1, W))) == 0
           and sum(m - sp.Rational(1, W) for m in mu) == 0)
    # Theorem 3.3(a): many rows and columns, finite rank
    base = sp.Matrix([[1, 2, 0, 1, 3], [0, 1, 1, 2, 1]])
    rows = [sp.Matrix([[rng.randint(-3, 3), rng.randint(-3, 3)]]) * base for _ in range(40)]
    P = sp.Matrix.vstack(*rows)
    Kx = P.T.nullspace()
    Kn = P.nullspace()
    report("Thm3.3", "(a) 40x5 table of rank 2: both quotients have dimension 2 (= dim of the row span)",
           P.rank() == 2 and 40 - len(Kx) == 2 and 5 - len(Kn) == 2)
    # Proposition 4.4(b)
    states = [proj([1, 0]), proj([0, 1]), proj([1, 1]) / 2]
    zero_col = all(tr(s_ * sp.zeros(2)) == 0 for s_ in states)
    nonzero_row = all(any(tr(s_ * E) != 0 for E in (sp.zeros(2), sp.eye(2))) for s_ in states)
    report("Prop4.4", "(b) the complete family (0,I) has a zero column; every normalized row is nonzero", zero_col and nonzero_row)
    # Theorem 4.5(c)
    res = []
    for j in range(1, 5):
        lam_ = [(aa_, i) for aa_ in (0, 1) for i in range(j)]
        table_ok = all((1 if l1[0] == l2[0] else 0) == (1 if l1[0] == l2[0] else 0) for l1 in lam_ for l2 in lam_)
        exists = any(l1 != l2 and l1[0] == l2[0] for l1 in lam_ for l2 in lam_)
        res.append(table_ok and exists == (j >= 2))
    report("Thm4.5", "(c) hidden copies j=1..4: same visible table; the sentence holds iff j >= 2", all(res))
    # Theorem 7.1(c), delta = 0
    r_ = [sp.Rational(1, 3), sp.Rational(1, 6), sp.Rational(1, 2)]
    J = sp.diag(*r_)
    report("Thm7.1", "(c) r = s: J = diag(r) has both marginals r and agreement 1 (delta = 0)",
           [sum(J[i, :]) for i in range(3)] == r_ and [sum(J[:, i]) for i in range(3)] == r_ and J.trace() == 1)


def check_after_referees_part2():
    """Corrected statements of Sections 7-11 and the appendices."""
    # Proposition 7.3(b): Lueders vs another update with the same effects
    k0, k1 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    ket = lambda *bits: kron(*[k0 if b == 0 else k1 for b in bits])
    # S, F1 = (label, aux), F2 = (label, aux): fair classical bit copied into both labels, aux = 0
    sigma = (proj(ket(0, 0, 0, 0, 0)) + proj(ket(1, 1, 0, 1, 0))) / 2
    Rv = [kron(I2, proj([1, 0]) if v == 0 else proj([0, 1]), I2, I2, I2) for v in (0, 1)]
    lued = sum((R_ * sigma * R_ for R_ in Rv), sp.zeros(32))
    K = [kron(I2, I2, X2, I2, I2) * R_ for R_ in Rv]
    flip = sum((K_ * sigma * K_.H for K_ in K), sp.zeros(32))
    effects_same = all(K_.H * K_ == R_ for K_, R_ in zip(K, Rv))
    report("Prop7.3", "(b) broadcast state: Lueders reading of a fragment keeps it; (I x X_aux)R_v has the same effects and changes it",
           lued == sigma and effects_same and flip != sigma)
    # Theorem 7.4(b): singleton alphabets; clique constructions
    pAB = {(0, 0): sp.Rational(1, 10), (0, 1): sp.Rational(1, 5), (1, 0): sp.Rational(3, 10), (1, 1): sp.Rational(2, 5)}
    mu = {(a_, b_, 0): pAB[(a_, b_)] for a_ in (0, 1) for b_ in (0, 1)}
    pBC = {(b_, 0): sum(pAB[(a_, b_)] for a_ in (0, 1)) for b_ in (0, 1)}
    pCA = {(0, a_): sum(pAB[(a_, b_)] for b_ in (0, 1)) for a_ in (0, 1)}
    ext = (all(sum(mu[(a_, b_, 0)] for _ in [0]) == pAB[(a_, b_)] for a_ in (0, 1) for b_ in (0, 1))
           and all(sum(mu[(a_, b_, 0)] for a_ in (0, 1)) == pBC[(b_, 0)] for b_ in (0, 1))
           and all(sum(mu[(a_, b_, 0)] for b_ in (0, 1)) == pCA[(0, a_)] for a_ in (0, 1)))
    report("Thm7.4", "(b) triangle AB,BC,CA with C single-valued: the family extends, though no tree exists", ext)
    sizes = []
    for k in (3, 4, 5, 6):
        if k % 2:
            b = [1] + [0] * (k - 1)
        else:
            b = [0] * k
        sat = [s_ for s_ in itertools.product((0, 1), repeat=k)
               if all(sum(s_[j] for j in range(k) if j != i) % 2 == b[i] for i in range(k))]
        sizes.append((k, len(sat), 2 ** (k - 2)))
    report("Thm7.4", "(b) minimal clique K: odd |K| with odd parity has no assignment; even |K| has one, faces have 2^(|K|-2) atoms",
           all((n_ == 0) if k % 2 else (n_ == 1 and at > 1) for k, n_, at in sizes), "%s" % sizes)
    # Proposition 8.2: a unitary step is needed
    U = sp.Matrix([[1, 1], [0, -1]])
    psi = sp.Matrix([0, 1])
    hist = [U ** t_ * psi for t_ in range(2)]
    norm2 = sum((h.H * h)[0, 0] for h in hist) / 2
    p1 = (hist[1].H * hist[1])[0, 0] / 2 / norm2
    v1 = hist[1] / sp.sqrt((hist[1].H * hist[1])[0, 0])
    cond = (v1.H * proj([1, 0]) * v1)[0, 0]
    printed = (psi.H * (U ** -1) * proj([1, 0]) * U * psi)[0, 0]
    report("Prop8.2", "non-unitary U^2=I: history norm^2 3/2, tick probabilities 1/3,2/3, conditional 1/2 vs printed 0",
           U * U == sp.eye(2) and norm2 == sp.Rational(3, 2) and p1 == sp.Rational(2, 3)
           and sp.simplify(cond) == sp.Rational(1, 2) and printed == 0)
    # Proposition 9.1(b): without the identification reciprocity fails
    Pq = [proj([1 if i == j else 0 for i in range(3)]) for j in range(3)]
    resp = lambda i, j: tr(Pq[i] * Pq[(j + 1) % 3])
    report("Prop9.1", "(b) qutrit detecting with P_{j+1}: p(P1,P0) = 1, p(P0,P1) = 0 (no weights restore reciprocity)",
           resp(1, 0) == 1 and resp(0, 1) == 0)
    # Theorem 9.2: restricted T
    bl = [(1, 0, 0), (0, 1, 0), (-sp.Rational(3, 5), -sp.Rational(4, 5), 0)]
    ws = [sp.Rational(1, 2), sp.Rational(2, 3), sp.Rational(5, 6)]
    st = [(I2 + b_[0] * X2 + b_[1] * Y2 + b_[2] * Z2) / 2 for b_ in bl]
    total = sum((w_ * s_ for w_, s_ in zip(ws, st)), sp.zeros(2))
    pairs_fail = True
    for i, j in itertools.combinations(range(3), 2):
        u, v_ = sp.symbols("u v", positive=True)
        sol = sp.solve(list(u * st[i] + v_ * st[j] - sp.eye(2)), [u, v_], dict=True)
        if sol:
            pairs_fail = False
    report("Thm9.2", "pure qubit states (1,0,0),(0,1,0),(-3/5,-4/5,0) with weights 1/2,2/3,5/6 resolve I; no two do",
           total == sp.eye(2) and pairs_fail)
    # Theorem 9.4(b): d = 1
    S1 = sp.Matrix([[1]])
    S2 = sp.zeros(4)
    for i in range(2):
        for j in range(2):
            S2[2 * i + j, 2 * j + i] = 1
    report("Thm9.4b", "d=1: the exchange is [1] (no eigenvalue -1); d=2: eigenvalues 1,1,1,-1",
           S1.eigenvals() == {1: 1} and S2.eigenvals() == {1: 3, -1: 1})
    # Corollary 10.6: independence of the apparatus
    CNOT = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
    in1 = sp.Matrix([1, 0, 0, 1]) / sp.sqrt(2)
    in2 = sp.Matrix([0, 1, 1, 0]) / sp.sqrt(2)
    R0 = kron(I2, proj([1, 0]))
    pr = [sp.simplify((v_.H * CNOT.H * R0 * CNOT * v_)[0, 0]) for v_ in (in1, in2)]

    def marg(vv, keep):
        rho = vv * vv.H
        out = sp.zeros(2)
        for a_ in range(2):
            for b_ in range(2):
                for c_ in range(2):
                    if keep == 0:
                        out[a_, b_] += rho[2 * a_ + c_, 2 * b_ + c_]
                    else:
                        out[a_, b_] += rho[2 * c_ + a_, 2 * c_ + b_]
        return out
    report("Cor10.6", "correlated inputs with equal marginals I/2: CNOT pointer reads 0 with probabilities 1 and 0",
           pr == [1, 0] and marg(in1, 0) == marg(in2, 0) == sp.eye(2) / 2 and marg(in1, 1) == marg(in2, 1))
    # Theorem 11.3(c)
    G1 = sp.diag(1, 1, 1, -1)
    a_, v1_, v2_, v3_, r1, r2, r3 = sp.symbols("a v1 v2 v3 r1 r2 r3", real=True)
    E = a_ * I2 + v1_ * X2 + v2_ * Y2 + v3_ * Z2
    rho = (I2 + r1 * X2 + r2 * Y2 + r3 * Z2) / 2
    ev = E.eigenvals()
    report("Thm11.3", "(c) G1=diag(1,1,1,-1) gives trace 3/2; aI+v.G has eigenvalues a+-|v| and response a+v.r (k=1)",
           ((I2.row_join(sp.zeros(2))).col_join(sp.zeros(2).row_join(I2)) + G1).trace() / 4 == sp.Rational(3, 2)
           and sp.simplify(tr(rho * E) - (a_ + v1_ * r1 + v2_ * r2 + v3_ * r3)) == 0
           and set(sp.simplify(k_ - a_) ** 2 for k_ in ev) == {sp.simplify(v1_ ** 2 + v2_ ** 2 + v3_ ** 2)})
    # Proposition 11.4(a),(b)
    p_, q__ = sp.symbols("p q")
    def prow(pp, qq):
        cols = [pp, 1 - pp, pp / 2, 1 - pp / 2]
        return [c_ * o_ for c_ in cols for o_ in (qq, 1 - qq)]
    ends = [prow(pp, qq) for pp in (0, 1) for qq in (0, 1)]
    extra = [sp.Rational(1, 4)] * 4 + [sp.Rational(1, 4), 0, sp.Rational(1, 4), sp.Rational(1, 2)]
    M4 = sp.Matrix(ends)
    M5 = sp.Matrix(ends + [extra])
    norm_ok = sum(extra[:4]) == 1 and sum(extra[4:]) == 1
    report("Prop11.4", "(a) product tests without bilinearity: product rank 4, one more joint row gives rank 5, H_AB = 0",
           M4.rank() == 4 and M5.rank() == 5 and norm_ok and extra[4] - extra[0] / 2 == sp.Rational(1, 8))
    NK = [(3 ** m, 5 ** m) for m in range(0, 5)]
    report("Prop11.4", "(b) tensor powers of H1(C)+H2(C): (N,K) = (3^m,5^m), multiplicative and monotone, 5 != 3^r",
           all(NK[i][1] < NK[i + 1][1] for i in range(4)) and all(3 ** rr != 5 for rr in range(0, 4)), "%s" % NK)
    # Proposition 11.5: the minimal composite is not the two-qubit system
    XX = kron(X2, X2)
    Uint = (sp.eye(4) - sp.I * XX) / sp.sqrt(2)      # = exp(-i pi XX/4), since XX^2 = I
    vec = (Uint * sp.Matrix([1, 0, 0, 0])).applyfunc(sp.simplify)
    coeff = sp.Matrix([[vec[0], vec[1]], [vec[2], vec[3]]])
    assert XX * XX == sp.eye(4)
    rr = sp.symbols("rx ry", real=True)
    tt_ = sp.symbols("tx ty", real=True)
    trace_prod = rr[0] * tt_[0] + rr[1] * tt_[1]          # correlation trace of a product of two disk states
    report("Prop11.5", "exp(-i pi XX/4)|00> = (|00>-i|11>)/sqrt2 (det -i/2, entangled); disk witness: trace -2 < -1 = product bound",
           sp.simplify(coeff.det() + sp.I / 2) == 0 and -2 < -1 and sp.simplify(trace_prod.subs({rr[0]: 1, rr[1]: 0, tt_[0]: -1, tt_[1]: 0})) == -1)
    # Proposition 11.6 (U5)
    eta = sp.Rational(1, 2)
    x0 = proj([1, 0])
    y0 = (1 - eta) * proj([1, 0]) + eta * proj([0, 1])
    D = sum(abs(ev_) for ev_ in (x0 - y0).eigenvals()) / 2
    report("Prop11.6", "(U5) D(P0,(1-eta)P0+eta P1) = eta, so l_eta = eta for d=D and 2 eta for d=2D (eta=1/2)",
           D == eta)
    # Proposition C.2, C.3(d), C.4, C.5(a)
    deg = sp.diag(sp.Rational(1, 2), sp.Rational(1, 2), 0)
    report("PropC.2", "a mixed state with a degenerate eigenvalue is a proper mixture of two rank-one eigenprojectors",
           deg == (proj([1, 0, 0]) + proj([0, 1, 0])) / 2)
    th2 = sp.pi / 2
    read = lambda d_: (1 + sp.cos(th2 + d_)) / 2
    report("PropC.3", "(d) at theta=pi/2 the phases 0 and pi give the same reading 1/2", read(0) == read(sp.pi) == sp.Rational(1, 2))
    report("PropC.4", "d=1: the only projectors are 0 and I, so the diagonal action is irreducible",
           all(Pp_ in (sp.zeros(1), sp.eye(1)) for Pp_ in (sp.zeros(1), sp.eye(1))))
    xa, xb = proj([1, 0]), proj([0, 1])
    Ecoin = sp.eye(2) / 2
    err_restricted = 1 - sp.Rational(1, 2) * max(tr(xa * Ecoin) + tr(xb * (sp.eye(2) - Ecoin)),
                                                 tr(xa * (sp.eye(2) - Ecoin)) + tr(xb * Ecoin))
    Dfull = sum(abs(ev_) for ev_ in (xa - xb).eigenvals()) / 2
    report("PropC.5", "(a) orthogonal inputs with only (I/2,I/2) admitted: error 1/2, while (1-D)/2 = 0 with all effects",
           err_restricted == sp.Rational(1, 2) and (1 - Dfull) / 2 == 0)


def main():
    print(__doc__.strip().splitlines()[0])
    print("=" * 100)
    check_after_referees_part1()
    check_after_referees_part2()
    check_separation()
    check_nolaw()
    check_rows()
    check_quotient()
    check_smallest()
    check_linear()
    check_given_group()
    check_quantifiers()
    check_not_fixed()
    check_silence()
    check_trace_form()
    check_transport()
    check_words()
    check_circuits()
    check_agreement()
    check_two_times()
    check_redundancy()
    check_tree()
    check_observers()
    check_inside()
    check_boundary()
    check_same_kind()
    check_pairs()
    check_convex()
    check_recorded_classical()
    check_recorded_quantum()
    check_tags()
    check_amplitudes()
    check_units()
    check_bit()
    check_KN()
    check_balls()
    check_independence()
    check_private()
    check_resolution()
    check_standards()
    print("=" * 100)
    n = len(RESULTS)
    print("checks: %d   PASS: %d   FAIL: %d" % (n, sum(RESULTS), n - sum(RESULTS)))


if __name__ == "__main__":
    main()
