#!/usr/bin/env python3
"""Finite construction and accepted source completions for round 1532.

Run: python -B SOLVE_1532.py [--output-dir PATH]

The program has no measurement, fitted value, dimensional calibration, network
access, or dependency on another project program.  The only numerical starting
data for the finite carrier are a Pauli chart for the five proved Clifford questions.  Exact arithmetic
constructs their carriers, walks, returns, census and span data.  A separately
labelled layer then evaluates the complete source expressions of the supplied
theory.  This separation is deliberate: checking these expressions does not
claim that the old place-specific constructions have become one new object.

Sources for the inherited expressions:
  PRX/SI.tex: eq:sourceoperations, eq:completeprotonsource,
    eq:gradesourcefunctional, eq:fullstatenorm, eq:W.
  SEATS/R208_PAPER.tex: eq:alpha, eq:strong, eq:WW, eq:GF,
    eq:weakangle, eq:top, eq:G, eq:leptons.
  CARRIER/WHERE_THE_REWRITE_BROKE_2026-11-08.md: complete electric comparison with its own past.

The graph conventions and retained-state census agree with the readable
construction sections of SEATS/R209/CHECK.py.  That program is neither imported
nor run.  Here the first-return functions are derived by exact state reduction
and a certified Krylov recurrence, rather than installed as formulas checked
at selected numerical points.  All output is deterministic for the stated
precision; the harmonic tail bound is separate from arithmetic rounding.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp


PRECISION = 100
HARMONIC_TERMS = 64


def exact(x):
    """A rational/string representation, with no floating-point conversion."""
    return str(sp.simplify(x))


def decimal(x, digits=75):
    return mp.nstr(x, digits, strip_zeros=False)


def mpr(x):
    x = sp.Rational(x)
    return mp.mpf(int(x.p)) / int(x.q)


def matrix_strings(a):
    return [[exact(v) for v in row] for row in a.tolist()]


def bit_members(mask, n):
    return [i for i in range(n) if (mask >> i) & 1]


class Record:
    def __init__(self):
        self.checks = []
        self.lines = []

    def check(self, name, condition, kind="exact"):
        passed = bool(condition)
        self.checks.append({"name": name, "kind": kind, "passed": passed})
        self.say(f"{'PASS' if passed else 'FAIL'} [{kind}] {name}")
        if not passed:
            raise AssertionError(name)

    def say(self, line=""):
        self.lines.append(str(line))
        print(line, flush=True)


def clifford_carriers(log):
    """Native C^4, its sixteen pair relations, and the full Lambda(R^6)."""
    sx = sp.Matrix([[0, 1], [1, 0]])
    sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sz = sp.diag(1, -1)
    i2, i4 = sp.eye(2), sp.eye(4)
    gamma = [sp.kronecker_product(sx, i2),
             sp.kronecker_product(sy, i2),
             sp.kronecker_product(sz, sx),
             sp.kronecker_product(sz, sy),
             sp.kronecker_product(sz, sz)]
    n = len(gamma)
    log.check("five Hermitian Clifford questions", all(
        g == g.H for g in gamma) and all(
        gamma[a] * gamma[b] + gamma[b] * gamma[a]
        == 2 * int(a == b) * i4 for a in range(n) for b in range(n)))
    # This chart's real skew matrix implements the antiunitary partner J K.
    partner = gamma[1] * gamma[3]
    log.check("alternating antiunitary partner squares to minus identity",
              partner.T == -partner and partner * partner.conjugate() == -i4
              and all(partner * g.conjugate() == g * partner for g in gamma))
    omega = sp.zeros(16, 1)
    for j in range(4):
        omega += sp.kronecker_product(i4[:, j], partner * i4[:, j]) / 2
    even = [x for x in range(1 << n) if x.bit_count() % 2 == 0]
    words = {}
    for x in even:
        w = i4
        for s in bit_members(x, n):
            w = w * gamma[s]
        words[x] = w
    # Unphased monomials are a diagonal gauge of the Hermitian relation basis.
    # In this gauge every transported Clifford coefficient is exactly +/-1.
    rel = sp.Matrix.hstack(*[
        sp.kronecker_product(words[x], i4) * omega for x in even])
    pair_l = sp.eye(16)
    for g in gamma:
        pair_l += sp.kronecker_product(g, g)
    ldiag = sp.diag(*[6 - 2 * x.bit_count() for x in even])
    log.check("sixteen orthonormal relations diagonalize the pair comparison",
              rel.H * rel == sp.eye(len(even)) and pair_l * rel == rel * ldiag)
    swap = sp.zeros(16)
    for a in range(4):
        for b in range(4):
            swap[4 * b + a, 4 * a + b] = 1
    eomega = 4 * omega * omega.H
    log.check("one comparison L = 2(P + E_Omega)", pair_l == 2 * (swap + eomega))
    log.check("unique zero of the comparison defect",
              (6 * sp.eye(16) - pair_l).nullspace() == [2 * omega]
              or len((6 * sp.eye(16) - pair_l).nullspace()) == 1)

    dim_v = n + 1
    size = 1 << dim_v
    eps, iota, js = [], [], []
    for a in range(dim_v):
        add = np.zeros((size, size), dtype=np.int64)
        remove = np.zeros((size, size), dtype=np.int64)
        for x in range(size):
            sign = (-1) ** ((x & ((1 << a) - 1)).bit_count())
            if not ((x >> a) & 1):
                add[x | (1 << a), x] = sign
            else:
                remove[x ^ (1 << a), x] = sign
        eps.append(add)
        iota.append(remove)
        js.append(add + remove)
    eye64 = np.eye(size, dtype=np.int64)
    degrees = np.array([x.bit_count() for x in range(size)])
    keep_degree = degrees[:, None] == degrees[None, :]
    log.check("all six exterior addition/removal maps are adjoint",
              all(e.T.tolist() == f.tolist() for e, f in zip(eps, iota)))
    log.check("full 64-dimensional exterior Clifford relations",
              all(np.array_equal(js[a] @ js[b] + js[b] @ js[a],
                                 2 * int(a == b) * eye64)
                  for a in range(dim_v) for b in range(dim_v)))
    log.check("vertical pairs restrict to parallel rotations at every degree",
              all(np.array_equal((js[a] @ js[b]) * keep_degree,
                                 eps[a] @ iota[b] - eps[b] @ iota[a])
                  for a in range(dim_v) for b in range(dim_v) if a != b))
    quarter_factors = []
    for d in range(dim_v // 2 + 1):
        p = sp.diag(*([1] * d + [0] * (dim_v - d)))
        q = sp.eye(dim_v) - p + sp.I * p
        log.check(f"division {d}|{dim_v-d}: equal half preserves norm and sign form",
                  q.H * q == sp.eye(dim_v) and q.T * q == sp.eye(dim_v) - 2*p)
        quarter_factors.append(q.det())
    return dict(gamma=gamma, partner=partner, omega=omega, even=even,
                words=words, pair_l=pair_l, ldiag=ldiag, swap=swap,
                eomega=eomega, exterior=js, degree_counts=Counter(degrees.tolist()),
                quarter_factors=quarter_factors)


def build_walk(c, log):
    n = len(c["gamma"])
    degree = n - 1
    masks = [(1 << n) - 1 - (1 << s) for s in range(n)]
    vertices = c["even"]
    vi = {x: i for i, x in enumerate(vertices)}
    records = [(x, t) for x in vertices for t in range(n)]
    ri = {r: i for i, r in enumerate(records)}
    b = np.zeros((len(records), len(records)), dtype=np.int64)
    signed = np.zeros_like(b)
    reversal = np.zeros_like(b)
    a = sp.zeros(len(vertices))
    a_signed = sp.zeros(len(vertices))
    phases = {}
    for x in vertices:
        for s in range(n):
            y = x ^ masks[s]
            coefficient = sp.simplify(sp.trace(c["words"][y].H * c["gamma"][s]
                                              * c["words"][x]) / 4)
            if coefficient not in (-1, 1):
                raise AssertionError("Clifford transport not a sign in unphased gauge")
            phases[x, s] = int(coefficient)
            a[vi[y], vi[x]] = 1
            a_signed[vi[y], vi[x]] = coefficient
    arcs = []
    successors = [[] for _ in records]
    for j, (x, t) in enumerate(records):
        reversal[ri[x ^ masks[t], t], j] = 1
        for s in range(n):
            if s != t:
                i = ri[x ^ masks[s], s]
                b[i, j] = 1
                signed[i, j] = phases[x, s]
                arcs.append((j, i))
                successors[j].append(i)
    log.check("native walk has four continuations and predecessors per record",
              (b.sum(0) == degree).all() and (b.sum(1) == degree).all())
    log.check("primitive walk: fifth power strictly positive", (np.linalg.matrix_power(b, n) > 0).all())
    log.check("signed adjacency squares to five times identity",
              a_signed * a_signed == n * sp.eye(len(vertices)))

    # Exact Fourier conjugation proves the determinant factorization as a
    # polynomial identity, rather than checking a few values of u.
    f = np.array([[(-1) ** ((s & x).bit_count()) for x in vertices]
                  for s in vertices], dtype=np.int64)
    t = np.kron(f, np.eye(n, dtype=np.int64))
    transformed = t @ b @ t.T
    expected = np.zeros_like(b)
    u = sp.Symbol("u")
    grade_factors = {}
    determinants = []
    for k, s in enumerate(vertices):
        signs = [(-1) ** int(bool(s & (1 << j))) for j in range(n)]
        block = np.diag(signs) @ (np.ones((n, n), dtype=np.int64) - np.eye(n, dtype=np.int64))
        expected[n*k:n*(k+1), n*k:n*(k+1)] = len(vertices) * block
        det = sp.factor((sp.eye(n) - u * sp.Matrix(block)).det())
        determinants.append(det)
        grade = s.bit_count()
        grade_factors[grade] = 1 + degree * u**2 - u * (n - 2*grade)
    log.check("exact Fourier reduction of all eighty records", np.array_equal(transformed, expected))
    counts = Counter(x.bit_count() for x in vertices)
    law = sp.prod(determinants)
    law_expected = (1-u**2)**(n*len(vertices)//2-len(vertices))
    law_expected *= sp.prod(grade_factors[g]**counts[g] for g in counts)
    log.check("Ihara-Bass factorization is an exact polynomial identity",
              sp.cancel(law/law_expected) == 1)
    critical = sp.Rational(1, degree)
    log.check("one simple critical zero in the singlet grade",
              grade_factors[0].subs(u, critical) == 0
              and sp.diff(grade_factors[0], u).subs(u, critical) != 0
              and all(grade_factors[g].subs(u, critical) != 0 for g in counts if g))
    quarter = [phase * critical for phase in c["quarter_factors"]]
    kq = [[sp.simplify(grade_factors[g].subs(u, q)) for g in sorted(counts)] for q in quarter]
    t0, r0 = 1/kq[2][0], kq[2][1]/kq[2][0]
    tv, rv = 1/kq[2][1], kq[2][2]/kq[2][1]
    unitary = sp.Rational(t0) * sp.Matrix(b) - sp.Rational(r0) * sp.Matrix(reversal)
    log.check("norm-preserving continuation U = t B - r R",
              unitary.T * unitary == sp.eye(len(records))
              and unitary * sp.ones(len(records), 1) == sp.ones(len(records), 1))
    # An exact nonconstant vertex gauge; zero and transport must transform together.
    phases_record = sp.diag(*[sp.I ** sum((s+1)*((x>>s)&1) for s in range(n))
                             for x, _ in records])
    b_gauge = phases_record * sp.Matrix(b) * phases_record.H
    log.check("local gauge conjugation preserves the critical normalized mode",
              (sp.eye(len(records)) - critical*b_gauge) * phases_record
              * sp.ones(len(records), 1) == sp.zeros(len(records), 1))
    return dict(n=n, degree=degree, masks=masks, vertices=vertices, vi=vi,
                records=records, ri=ri, b=b, signed=signed, a=a,
                a_signed=a_signed, arcs=arcs, successors=successors,
                critical=critical, quarter=quarter, grade_factors=grade_factors,
                quarter_grade_factors=kq, grade_counts=counts, u=u,
                law=sp.factor(law_expected), t0=t0, r0=r0, tv=tv, rv=rv)


def exact_return_transfer(tmat, v, exit_row):
    """Derive c(I-uT)^(-1)v by an exact Krylov relation.

    The relation T^r v=sum a_j T^j v is checked as an entire vector, so the
    resulting scalar rational function is certified at every order.
    This is finite linear algebra on the original stopped walk, not a fit.
    """
    dim = len(v)
    rows = [[(j, int(tmat[i, j])) for j in range(dim) if tmat[i, j]] for i in range(dim)]
    current = [Fraction(int(x)) for x in v]
    original, echelon, reps, pivots, outputs = [], [], [], [], []
    for step in range(dim+1):
        reduced = current[:]
        coordinates = [Fraction(0) for _ in original]
        for ev, rep, pivot in zip(echelon, reps, pivots):
            factor = reduced[pivot]
            if factor:
                reduced = [x-factor*y for x, y in zip(reduced, ev)]
                for j, coeff in enumerate(rep):
                    coordinates[j] += factor*coeff
        if not any(reduced):
            recurrence = coordinates
            break
        pivot = next(i for i, x in enumerate(reduced) if x)
        scale = reduced[pivot]
        for rep in reps:
            rep.append(Fraction(0))
        reps.append([-x/scale for x in coordinates] + [1/scale])
        echelon.append([x/scale for x in reduced])
        pivots.append(pivot)
        original.append(current[:])
        outputs.append(sum(Fraction(int(a))*b for a, b in zip(exit_row, current)))
        current = [sum((a*current[j] for j, a in row), Fraction(0)) for row in rows]
    else:
        raise AssertionError("Krylov basis exceeded carrier dimension")
    reconstructed = [sum((recurrence[j]*original[j][i] for j in range(len(original))), Fraction(0))
                     for i in range(dim)]
    if reconstructed != current:
        raise AssertionError("Krylov recurrence failed exact reconstruction")
    u = sp.Symbol("u")
    r = len(original)
    qcoeff = [Fraction(1)] + [-recurrence[r-j] for j in range(1, r+1)]
    pcoeff = [sum((qcoeff[j]*outputs[k-j] for j in range(k+1)), Fraction(0))
              for k in range(r)]
    num = sum(sp.Rational(a.numerator, a.denominator)*u**k for k, a in enumerate(pcoeff))
    den = sum(sp.Rational(a.numerator, a.denominator)*u**k for k, a in enumerate(qcoeff))
    return sp.factor(num/den), r


def derive_returns(w, log):
    records, succ, n, d = w["records"], w["successors"], w["n"], w["degree"]
    nonclosing = [i for i, (x, _) in enumerate(records) if x]
    closing = [i for i, (x, _) in enumerate(records) if not x]
    start = w["ri"][0, 0]
    # Exact strong lumping by relation grade and membership of remembered axis.
    def kind(i):
        x, t = records[i]
        return (x.bit_count(), int(bool(x & (1 << t))))
    kinds = sorted({kind(i) for i in nonclosing})
    groups = [[i for i in nonclosing if kind(i) == k] for k in kinds]
    group_index = {i: j for j, group in enumerate(groups) for i in group}
    transitions, exits = [], []
    for group in groups:
        descriptors = []
        for i in group:
            counts = [0] * len(groups)
            leave = 0
            for j in succ[i]:
                if j in group_index:
                    counts[group_index[j]] += 1
                else:
                    leave += 1
            descriptors.append((counts, leave))
        log.check(f"strong return lumping on grade/memory class {kind(group[0])}",
                  all(x == descriptors[0] for x in descriptors))
        transitions.append(descriptors[0][0])
        exits.append(descriptors[0][1])
    z, xf, yl = sp.symbols("z x y")
    marks = [xf if grade == 2 else yl for grade, _ in kinds]
    tq = sp.Matrix([[sp.Rational(transitions[i][j], d)*z*marks[j]
                     for j in range(len(groups))] for i in range(len(groups))])
    out = sp.Matrix([sp.Rational(x, d)*z for x in exits])
    initial = sp.zeros(1, len(groups))
    for j in succ[start]:
        initial[group_index[j]] += sp.Rational(1, d)*z*marks[group_index[j]]
    joint = sp.factor((initial * (sp.eye(len(groups))-tq).inv() * out)[0])
    f = sp.factor(joint.subs({xf: 1, yl: 1}))
    fj = sp.factor(joint.subs(z, 1))
    mean = sp.Matrix([sp.diff(fj, variable).subs({xf: 1, yl: 1}) for variable in (xf, yl)])
    cov = sp.Matrix(2, 2, lambda i,j:
        sp.diff(fj, (xf,yl)[i], (xf,yl)[j]).subs({xf:1,yl:1})
        + (mean[i] if i == j else 0) - mean[i]*mean[j])
    ell = sp.diff(f, z).subs(z, 1)
    var_ell = sp.diff(f, z, 2).subs(z, 1) + ell - ell**2
    log.check("complete first return and Kac mean", f.subs(z,1) == 1 and ell == sp.Rational(len(records),len(closing)))
    log.check("exact visit means and covariance", mean == sp.Matrix([10,5]) and cov == sp.Matrix([[84,30],[30,12]]))
    log.check("length variance agrees with counted visits", var_ell == sum(cov) == 156)

    signed_t = w["signed"][np.ix_(nonclosing, nonclosing)]
    signed_v = w["signed"][nonclosing, start]
    signed_exit = w["signed"][np.ix_(closing, nonclosing)].sum(axis=0)
    transfer, krylov_rank = exact_return_transfer(signed_t, signed_v, signed_exit)
    phi = sp.factor((w["u"]**2 * transfer).subs(w["u"], z/d))
    log.check("signed first return derived by a full-vector Krylov identity",
              sp.factor(phi + z**4/(16+3*z**2)) == 0)

    # Independently count the short original histories, retaining every sign.
    unsigned_state = {start: 1}
    signed_state = {start: 1}
    counts, signs = {}, {}
    for length in range(1, 13):
        nu, ns = {}, {}
        for j, count in unsigned_state.items():
            for i in succ[j]:
                nu[i] = nu.get(i, 0) + count
        for j, count in signed_state.items():
            for i in succ[j]:
                ns[i] = ns.get(i, 0) + int(w["signed"][i,j])*count
        counts[length] = sum(v for i,v in nu.items() if i in closing)
        signs[length] = sum(v for i,v in ns.items() if i in closing)
        unsigned_state = {i:v for i,v in nu.items() if i not in closing}
        signed_state = {i:v for i,v in ns.items() if i not in closing}
    sf = sp.series(f,z,0,13).removeO()
    sp_ = sp.series(phi,z,0,13).removeO()
    log.check("direct signed and unsigned history counts equal both rational functions",
              all(sp.Rational(counts[k], d**k) == sf.coeff(z,k)
                  and sp.Rational(signs[k],d**k) == sp_.coeff(z,k) for k in counts))
    shortest = min(k for k in counts if counts[k])
    return dict(z=z, joint=joint, f=f, phi=phi, mean=mean, covariance=cov,
                ell=ell, var_ell=var_ell, shortest=shortest,
                signed_krylov_rank=krylov_rank, short_counts=counts, short_signs=signs)


def census_and_norm(c, w, r, log):
    h = 0
    hidden = [i for i,(x,t) in enumerate(w["records"]) if x == 0 or (x,t) == (w["masks"][h], h)]
    kept = [i for i in range(len(w["records"])) if i not in hidden]
    p = sp.Matrix(w["b"]) / w["degree"]
    pcc, pcd = p.extract(kept,kept), p.extract(kept,hidden)
    pdc, pdd = p.extract(hidden,kept), p.extract(hidden,hidden)
    log.check("hidden closing block is nilpotent", pdd*pdd == sp.zeros(len(hidden)))
    passages = [pcc, pcd*pdc, pcd*pdd*pdc]
    watched = sum(passages, sp.zeros(len(kept)))
    one = sp.ones(len(kept),1)
    log.check("exact eliminated walk has the uniform critical mode on both sides",
              watched*one == one and one.T*watched == one.T)
    mass = [sum(a) for a in passages]
    tau = sum((i+1)*x for i,x in enumerate(mass)) / sum(mass)
    dep = [(j,i) for j,i in w["arcs"] if j in kept]
    counts = [sum(w["records"][i][1] == s for j,i in dep) for s in range(w["n"])]
    m = len(dep)
    close_count = sum(w["records"][i][0] == 0 for j,i in dep)
    log.check("original retained departures and reconstructed own past",
              m == 296 and counts == [60,59,59,59,59] and tau == sp.Rational(40,37)
              and m*tau == len(w["arcs"]) and sp.Rational(close_count,m)/tau == 1/r["ell"])

    # Native Hermitian comparison pencil: E I - (5I-A), with one vertex retained.
    # This is an exact illustration of the full-state norm theorem on an actual
    # carrier, not a derivation of the later electric completion from the bare walk.
    defect = w["n"]*sp.eye(len(w["vertices"])) - w["a"]
    keep_v, hide_v = [0], list(range(1,len(w["vertices"])))
    k0 = -defect
    dd = k0.extract(hide_v,hide_v)
    cc = k0.extract(hide_v,keep_v)
    bb = k0.extract(keep_v,hide_v)
    dd_inv = dd.inv()
    reconstruction = sp.Matrix.vstack(sp.eye(1), -dd_inv*cc)
    s_energy = sp.eye(1) + bb*dd_inv*dd_inv*cc
    log.check("Schur derivative equals reconstructed whole-state norm exactly",
              s_energy == reconstruction.H*reconstruction
              and reconstruction == sp.ones(len(w["vertices"]),1)
              and s_energy[0] == len(w["vertices"]))
    e,j,a,cl,cr = sp.symbols("E j a c_L c_R", positive=True)
    rest = sp.Matrix([[e*cl,-a],[-a,e*cr]])
    log.check("two orientations have the same rest-zero norm equation",
              sp.expand(rest.det()) == e**2*cl*cr-a**2)

    # Exact vertex Green operator; all ten turn-to-reference differences agree.
    nv = len(w["vertices"])
    common = sp.ones(nv)/nv
    green = (defect+common).inv()-common
    log.check("critical Green inverse on the orthogonal complement",
              defect*green == sp.eye(nv)-common and green*sp.ones(nv,1) == sp.zeros(nv,1))
    differences = []
    for x in w["vertices"]:
        if x.bit_count() == 2:
            delta = sp.zeros(nv,1)
            delta[w["vi"][x]] = 1
            delta[w["vi"][0]] = -1
            differences.append((delta.T*green*delta)[0])
    log.check("one turn-to-singlet resistance on all ten turns", len(set(differences)) == 1 and differences[0] == sp.Rational(7,16))
    return dict(kept=kept, hidden=hidden, departures=dep, m=m, counts=counts,
                close_count=close_count, passage_mass=mass, tau=tau,
                c_l=sp.Rational(counts[h],m), eta_h=sp.Rational(w["n"]*counts[h],m),
                eta_0=sp.Rational(w["n"]*counts[1],m),
                norm_demonstrator=s_energy[0], green=green, resistance=differences[0])


def stiffness_and_spans(w, r, log):
    links = sorted({tuple(sorted((x,x^w["masks"][s]))) for x in w["vertices"] for s in range(w["n"])})
    incidence = sp.zeros(len(links),len(w["vertices"]))
    for j,(a,b) in enumerate(links):
        incidence[j,w["vi"][a]], incidence[j,w["vi"][b]] = -1,1
    cycles = sp.Matrix.hstack(*incidence.T.nullspace())
    log.check("all circulation modes have vanishing first eigenvector term",
              incidence.T*cycles == sp.zeros(len(w["vertices"]),cycles.cols)
              and cycles.cols == len(links)-len(w["vertices"])+1)
    # A(theta)'s second-order uniform expectation is -||theta||^2/nv.
    # A'(theta)1 vanishes on every circulation, as the preceding matrix shows.
    uv, lam = sp.symbols("u lambda")
    equation = 1+w["degree"]*uv**2-uv*lam
    uc = w["critical"]
    dlogu_dlambda = sp.simplify(-sp.diff(equation,lam).subs({uv:uc,lam:w["n"]})
                                /(uc*sp.diff(equation,uv).subs({uv:uc,lam:w["n"]})))
    kappa = -dlogu_dlambda/len(w["vertices"])
    log.check("exact curvature stiffness is the inverse of three mean returns",
              kappa == sp.Rational(1,48) and 1/kappa == (w["n"]-2)*r["ell"])
    mean_d = r["covariance"].trace()*kappa
    var_d = (r["covariance"].trace()**2-4*r["covariance"].det())*kappa**2
    mark_count = w["n"]
    gap_count = sp.binomial(mark_count,2)
    period = r["shortest"]
    mean_steps, var_steps = period*mean_d, period**2*var_d
    intervals = [(a,b) for a,b in combinations(range(mark_count),2)]
    interval_matrix = sp.Matrix([[int(a <= k < b) for k in range(mark_count-1)] for a,b in intervals])
    weights = list((sp.ones(1,len(intervals))*interval_matrix))
    extra = gap_count*mean_steps-sum(weights)
    spacing_vertices = []
    squared_sums = []
    for k in range(mark_count-1):
        spacing = sp.ones(mark_count-1,1)
        spacing[k] += extra/weights[k]
        spacing_vertices.append(spacing)
        squared_sums.append(((interval_matrix*spacing).T*(interval_matrix*spacing))[0])
    needed = gap_count*(var_steps+mean_steps**2)
    maxima = [i for i,s in enumerate(squared_sums) if s == needed]
    gram = interval_matrix.T*interval_matrix
    log.check("gap square is strictly convex and moments force only reversed endpoint vertices",
              gram.is_positive_definite and max(squared_sums) == needed
              and maxima == [0,mark_count-2])
    # Reversal is a symmetry; choose h to be the final endpoint of the ordered marks.
    spacing = spacing_vertices[maxima[-1]]
    marks = [sp.Integer(0)]
    for x in spacing:
        marks.append(marks[-1]+x/period)
    gaps = sorted(marks[b]-marks[a] for a,b in intervals)
    log.check("unit-step span marks and independent signed-return endpoint agree",
              marks[-1] == -1/(period*r["phi"].subs(r["z"],1))
              and sum(gaps)/len(gaps) == mean_d
              and sum(x*x for x in gaps)/len(gaps)-mean_d**2 == var_d)
    return dict(links=links, incidence=incidence, cycle_rank=cycles.cols,
                kappa=kappa, mean_d=mean_d, var_d=var_d,
                spacing_vertices=spacing_vertices, squared_sums=squared_sums,
                marks=marks, gaps=gaps)


def finite_source_data(c,w,r,norm,spans,log):
    """Finite source spaces; no fitted coefficient or external uniform state."""
    records = w["records"]
    turn_departures = [(j,i) for j,i in w["arcs"] if records[j][0].bit_count() == 2]
    retained_turns = [(j,i) for j,i in turn_departures if records[i][0].bit_count() == 2]
    arrivals = Counter(records[i][0] for _,i in retained_turns)
    f = sum(sp.Rational(v,len(turn_departures))**2 for v in arrivals.values())
    nu = f/r["ell"]
    log.check("plane meeting is the exact directed-census contraction",
              len(set(arrivals.values())) == 1 and f == w["r0"]**2/len(arrivals))
    planes = sorted({tuple(sorted((records[j][1],records[i][1]))) for j,i in w["arcs"]})
    plane_counts = Counter(tuple(sorted((records[j][1],records[i][1]))) for j,i in w["arcs"])
    plane_weights = sp.Matrix([sp.Rational(plane_counts[x],len(w["arcs"])) for x in planes])
    c1 = sp.diag(*plane_weights)-plane_weights*plane_weights.T
    log.check("single-arc turn covariance has nine contrast directions",
              c1.rank() == len(planes)-1 and c1.trace() == sp.Rational(9,10))

    # Derive the algebra preserving the two-plus-three split and its action on h.
    split = [[0,1],list(range(2,w["n"]))]
    units = {(i,j):sp.eye(w["n"])[:,i]*sp.eye(w["n"])[j,:]
             for i in range(w["n"]) for j in range(w["n"])}
    gens = []
    for block in split:
        gens += [sp.I*units[i,i] for i in block]
        for i,j in combinations(block,2):
            gens += [(units[i,j]-units[j,i])/sp.sqrt(2),
                     sp.I*(units[i,j]+units[j,i])/sp.sqrt(2)]
    h0 = sp.eye(w["n"])[:,0]
    action = sp.Matrix.hstack(*[sp.Matrix.vstack(sp.re(g*h0),sp.im(g*h0)) for g in gens])
    moved_rank = action.rank()
    moved_share = sp.simplify((1+r["phi"].subs(r["z"],sp.I))/w["degree"])
    log.check("signed return supplies the same moved share as the full vector action",
              moved_share == sp.Rational(moved_rank,len(gens)) == sp.Rational(3,13))
    # Keep the vector phase: its real Gram differs from the projector-line action.
    gram = action.T*action
    log.check("full scalar-vector action retains its phase direction",
              gram.eigenvals() == {sp.Integer(1):1,sp.Rational(1,2):2,sp.Integer(0):10})

    # Three invariant pair contractions derive the proton transfer determinant.
    contractions = [sp.eye(16),-c["swap"],-c["eomega"]]
    pair_gram = sp.Matrix([[sp.trace(x.H*y)/16 for y in contractions] for x in contractions])
    contrast = pair_gram[0,0]-pair_gram[0,1]
    f0 = pair_gram/contrast
    log.check("invariant pair Gram has the same transmission as the norm-preserving step",
              f0.det() == w["t0"])
    colours = len(split[1])
    colour_channels = colours**2-1
    # Odd real partner at C, alternating one at h: exact commuting forms.
    partners = {}
    for axes in ([0],split[1]):
        anti = sp.eye(4)
        for axis in axes:
            anti *= c["gamma"][axis]
        anti *= c["partner"]
        square = sp.simplify(anti*anti.conjugate())
        partners[len(axes)] = int(square[0,0])
    log.check("native retained partners distinguish alternating and real endpoints",
              partners == {1:-1,3:1})
    return dict(f=f,nu=nu,turn_departures=len(turn_departures),
                turn_staying=len(retained_turns),turn_arrivals=arrivals,
                c1=c1,plane_counts=plane_counts,moved_rank=moved_rank,
                rotation_dimension=len(gens),moved_share=moved_share,
                pair_gram=pair_gram,f0=f0,colours=colours,
                colour_channels=colour_channels,partners=partners)


def complete_sources(c,w,r,norm,spans,s,log):
    """Evaluate the accepted complete source expressions, explicitly inherited."""
    z = r["z"]
    dmp = [mpr(x) for x in spans["gaps"]]
    nu = mpr(s["nu"])
    def span_moment(value):
        return mp.fsum(mp.exp(-value*d) for d in dmp)/len(dmp)
    mplus, mminus = span_moment(nu), span_moment(-nu)
    overlap = (mplus*mminus)**(-mp.mpf(s["colours"])/2)
    ap = [mp.exp(-nu*d/2) for d in dmp]
    am = [mp.exp(nu*d/2) for d in dmp]
    axis_overlap = mp.fsum(a*b for a,b in zip(ap,am))/mp.sqrt(mp.fsum(a*a for a in ap)*mp.fsum(a*a for a in am))
    log.check("complete span overlap is normalized endpoint pairing",
              abs(axis_overlap**s["colours"]-overlap) < mp.mpf("1e-90") and 0 < overlap <= 1,
              "100-digit computation")
    pk = []
    for k in range(1,HARMONIC_TERMS+1):
        zk = w["degree"]*w["quarter"][1]**k
        term = -r["phi"].subs(z,zk) if k%2 else r["f"].subs(z,zk)
        pk.append(sp.factor(sp.simplify(term)))
    bound_base = w["degree"]**r["shortest"]
    log.check("all retained repeated-return powers are positive exact rationals",
              all(x.is_Rational and x > 0 and x <= sp.Rational(1,bound_base)**(k-1)
                  for k,x in enumerate(pk,1)))
    # The repeated completion at the hand's point i/4 carries sqrt(H) on every
    # one-sided step of every repetition: N = sum_k p_k(4 (i sqrt(H)/4)^k).
    phi_num = sp.lambdify(z,r["phi"],"mpmath")
    ret_num = sp.lambdify(z,r["f"],"mpmath")
    step_root = mp.sqrt(overlap)
    repeated = mp.mpf(0)
    for k in range(1,HARMONIC_TERMS+1):
        zk = mpr(w["degree"])*(mp.mpc(0,1)*step_root/mpr(w["degree"]))**k
        term = -phi_num(zk) if k%2 else ret_num(zk)
        repeated += mp.re(term)
    contracted = mp.fsum(overlap**k*mpr(p) for k,p in enumerate(pk,1))
    log.check("uncontracted repeated completion lies below the per-repetition form and agrees at H=1",
              repeated < contracted and abs(mp.fsum(mpr(p) for p in pk)
              - mp.fsum(mp.re(-phi_num(mpr(w["degree"])*(mp.mpc(0,1)/mpr(w["degree"]))**k) if k%2
                              else ret_num(mpr(w["degree"])*(mp.mpc(0,1)/mpr(w["degree"]))**k))
                        for k in range(1,HARMONIC_TERMS+1))) < mp.mpf("1e-90"),
              "100-digit computation")
    # Uniform all-orders bound: |y_w| <= degree^(-shortest), sum |y_w|=1.
    # Therefore sum_(k>K) H^k |p_k| <= base^(1-K)/(base-1), 0<=H<=1.
    tail = sp.Rational(1,bound_base)**(HARMONIC_TERMS-1)/(bound_base-1)
    log.check("harmonic truncation bound is below arithmetic precision",
              tail < sp.Rational(1,10)**(PRECISION+20))
    past_complete = mpr(norm["tau"])*(norm["m"]+1+repeated)
    source_complete = nu*mpr(norm["tau"])*overlap
    feedback = source_complete/past_complete
    log.check("completed source and completed own past have exactly one departure conversion",
              abs(feedback-nu*overlap/(norm["m"]+1+repeated)) < mp.mpf("1e-95"),
              "100-digit computation")
    electric_current = mpr(norm["c_l"]*s["f"])
    electric_block = mp.matrix([[1,mp.sqrt(nu*overlap)],
                                [mp.sqrt(nu*overlap),norm["m"]+1+repeated]])
    alpha = electric_current*(electric_block**-1)[0,0]
    log.check("complete electric block equals its exact Schur expression",
              abs(alpha-electric_current/(1-feedback)) < mp.mpf("1e-95"),
              "100-digit computation")
    alpha_s = mpr(w["rv"])/mp.sqrt(s["colour_channels"])
    fn = sp.lambdify(z,r["f"],"mpmath")
    dfn = sp.lambdify(z,sp.diff(r["f"],z),"mpmath")
    root_h = mp.sqrt(overlap)
    weak_return = root_h*dfn(root_h)/mpr(r["ell"])
    gf_ep2 = mpr(s["c1"].trace())*weak_return/norm["m"]**2
    weak_angle = s["colours"]*repeated
    susceptibility = s["moved_share"]*(1-s["moved_share"])
    lambda_h = mp.pi*alpha/mpr(susceptibility)
    yt2 = sp.Rational(norm["counts"][1],norm["counts"][0])
    yt = mp.sqrt(mpr(yt2))

    # Grade-specific completed logarithmic sources are retained exactly, not
    # replaced by the bare rest pencil or by a first-order span expansion.
    lambda_omega = sp.simplify((c["omega"].H*c["pair_l"]*c["omega"])[0])
    plane_step = sp.simplify(w["quarter"][2]/(1+w["degree"]*w["quarter"][2]**2))
    plane_return = sp.simplify(-r["phi"].subs(z,w["degree"]*plane_step)
                              /(w["degree"]**2*plane_step**2))
    log.check("unremembered comparison step retains the plane's signed return",
              plane_return == sp.Rational(1,28))
    grade_sizes = sorted(w["grade_counts"].items())
    lepton_logs = []
    lepton_parts = []
    for grade,count in grade_sizes[1:]:
        eigenvalue = lambda_omega-2*grade
        held = -mp.mpf(count)/2*mp.log(abs(mpr(eigenvalue/lambda_omega)))
        association = -mpr(w["critical"]*plane_return*eigenvalue*(count-1))
        if grade == 2:
            span_term = mp.log(mplus)/mpr(lambda_omega)
        else:
            span_term = mpr(w["critical"]*s["nu"]*spans["mean_d"]*(count-1))
        lepton_logs.append(held+association+span_term)
        # The entries identify the three inherited contractions, not a ranking
        # into main terms and corrections; the final source is evaluated whole.
        lepton_parts.append({"grade":grade,"dimension":count,
                             "source_expression":"held exterior comparison; signed contrast; complete grade spans"})
    mu_e, tau_mu = [mp.exp(x) for x in lepton_logs]

    # The complete colour-singlet source, PRX eq:completeprotonsource.
    response_a = sp.simplify((1-r["phi"].subs(z,1))/(2*c["gamma"][0].rows))
    vector_states = [x for x in w["vertices"] if x.bit_count() == 4]
    unheld_states = [x for x in w["vertices"] if x and not (x & 1)]
    av = sp.Symbol("a",positive=True)
    def oriented_volume(states):
        return sp.prod(av*sp.sign(lambda_omega-2*x.bit_count()) for x in states)
    v_vector = oriented_volume(vector_states)
    v_unheld = oriented_volume(unheld_states)
    stationary_phase = sp.Integer(0)
    for _,i in norm["departures"]:
        direction = w["records"][i][1]
        stationary_phase += (c["omega"].H*(c["pair_l"]
            +sp.kronecker_product(c["gamma"][0],c["gamma"][direction]))*c["omega"])[0]
    rp = (mpr(stationary_phase)-mp.log(mpr(s["f0"].det()))/mpr(lambda_omega)
          +mpr(v_vector.subs(av,response_a))
          +mpr(sp.diff(v_unheld,av).subs(av,response_a)/r["ell"]))
    log.check("proton open volume and native Green response agree",
              sp.diff(v_unheld,av).subs(av,response_a)/r["ell"]
              == -norm["resistance"]*response_a**6)

    # One continuing history's logarithmic transfer, never an annealed product.
    exposure = sp.Rational(norm["counts"][0],len(w["arcs"]))
    rate = mp.log(mpr(w["t0"]))+mpr(exposure)*mp.log(mpr(norm["eta_0"]))
    whole = mp.exp(rate/mpr(spans["kappa"]))
    exponent_t = sp.simplify(1/spans["kappa"])
    exponent_eta = sp.simplify(exposure/spans["kappa"])
    whole_product = mpr(w["t0"])**int(exponent_t)*mpr(norm["eta_0"])**int(exponent_eta)
    log.check("one-history frame determinant equals the complete return transfer",
              abs(whole/whole_product-1) < mp.mpf("1e-90"),"100-digit computation")
    g_ep2 = whole**2

    # One form at the four points D: g_D = [e_D^2 pi_D c_D]^(p_D).  The constraints are the same at every point:
    # pi_D = Tr[P_D (rho x rho)], rho = I/n_D, P_D the swap where the exchanged rotation is kept and I - swap where
    # it is moved; c_D the (1,1) entry of the inverse completion of the emitter's return; p_D = (3 + z_D^2)/4 with
    # z_D = i^|S_D| on the set S_D where the two ends meet.  Their solutions at each point are e_D, n_D, the
    # completion block and S_D below; the four couplings are then computed together by the same expression.
    def swap_share(n, kept):
        swap = sp.zeros(n*n, n*n)
        for i in range(n):
            for j in range(n):
                swap[i*n+j, j*n+i] = 1
        rho = sp.eye(n)/n
        proj = swap if kept else sp.eye(n*n) - swap
        return sp.nsimplify((proj*sp.kronecker_product(rho, rho)).trace())
    def reading_power(meet_size):
        zz = sp.I**meet_size
        return sp.nsimplify(sp.expand((3 + zz**2)/4))
    def completion_entry(block):
        return (block**-1)[0, 0]
    unit_block = mp.matrix([[1]])
    point_data = [
        ("0|6", whole, 1, True, unit_block, 0),
        ("1|5", mp.sqrt(weak_return)/norm["m"], 10, False, unit_block, 2),
        ("2|4", mp.sqrt(mpr(norm["c_l"]))*mpr(w["r0"]), 10, True, electric_block, 2),
        ("3|3", mpr(w["rv"]), s["colour_channels"], True, unit_block, 3),
    ]
    one_form = []
    for name, e_d, n_d, kept, block, meet in point_data:
        pi_d = swap_share(n_d, kept)
        c_d = completion_entry(block)
        p_d = reading_power(meet)
        g_d = (e_d**2*mpr(pi_d)*c_d)**mpr(p_d)
        one_form.append(dict(point=name, e=e_d, n=n_d, kept=kept, pi=pi_d, c=c_d, meet=meet, p=p_d, g=g_d))
    separate = {"0|6": g_ep2, "1|5": gf_ep2, "2|4": alpha, "3|3": alpha_s}
    log.check("one form g_D = [e_D^2 pi_D c_D]^(p_D) gives the four couplings evaluated separately",
              all(abs(x["g"]/separate[x["point"]] - 1) < mp.mpf("1e-90") for x in one_form)
              and [x["pi"] for x in one_form] == [1, sp.Rational(9,10), sp.Rational(1,10), sp.Rational(1,8)]
              and [x["p"] for x in one_form] == [1, 1, 1, sp.Rational(1,2)],
              "100-digit computation")
    v_over_ep = 1/mp.sqrt(mp.sqrt(2)*gf_ep2)
    values = {
        "alpha_0":alpha,"alpha_0_inverse":1/alpha,"alpha_s":alpha_s,
        "G_F_E_p_squared":gf_ep2,"weak_angle_MSbar":weak_angle,
        "lambda_H":lambda_h,"y_t":yt,"y_t_squared":mpr(yt2),
        "m_mu_over_m_e":mu_e,"m_tau_over_m_mu":tau_mu,
        "m_tau_over_m_e":mu_e*tau_mu,"m_p_over_m_e":rp,
        "G_E_p_squared_over_hbar_c":g_ep2,
        "G_F_m_e_squared":gf_ep2/rp**2,
        "G_m_e_squared_over_hbar_c":g_ep2/rp**2,
        "v_over_E_p":v_over_ep,"m_H_over_v":mp.sqrt(2*lambda_h),
        "m_t_over_v":yt/mp.sqrt(2),"M_Planck_over_E_p":1/whole,
    }
    return dict(values=values,H=overlap,axis_overlap=axis_overlap,M_plus=mplus,M_minus=mminus,
                N=repeated,harmonics=pk,harmonic_tail=tail,
                complete_past=past_complete,complete_source=source_complete,
                feedback=feedback,weak_return=weak_return,
                susceptibility=susceptibility,yt2=yt2,plane_step=plane_step,
                plane_return=plane_return,response_a=response_a,
                proton_stationary_phase=stationary_phase,
                proton_vector_volume=v_vector,proton_unheld_volume=v_unheld,
                rate=rate,whole=whole,exponent_t=exponent_t,exponent_eta=exponent_eta,
                lepton_source_descriptions=lepton_parts,one_form=one_form)


def run(output_dir):
    mp.mp.dps = PRECISION
    log = Record()
    log.say("SOLVE_1532: finite carriers and inherited complete source expressions")
    log.say("No measurement or dimensional calibration is an input.")
    log.say("Layer A: exact finite construction")
    c = clifford_carriers(log)
    w = build_walk(c,log)
    r = derive_returns(w,log)
    norm = census_and_norm(c,w,r,log)
    spans = stiffness_and_spans(w,r,log)
    s = finite_source_data(c,w,r,norm,spans,log)
    log.say("Layer B: complete source expressions inherited from the cited theory")
    solved = complete_sources(c,w,r,norm,spans,s,log)
    payload = {
        "schema":"round1532.finite_and_complete_sources.v1",
        "scope":"Finite identities are constructed and checked exactly. Source-completion expressions are inherited explicitly; this program does not assert a new uniqueness theorem for their global assembly.",
        "units":"All outputs are dimensionless. E_p is the proton rest-energy reference of the accepted source convention; no measured proton mass is used.",
        "inputs":{
            "finite_start":"Pauli chart of the five Clifford questions; the six-dimensional exterior carrier includes the scalar direction.",
            "retained_breaking":"The accepted theory's two-plus-three split and a retained scalar vector; permutations of coordinate labels are gauge choices.",
            "precision_decimal_digits":PRECISION,
            "harmonic_terms":HARMONIC_TERMS,
        },
        "provenance":{
            "native_conventions":"SEATS/R209/CHECK.py, readable finite construction sections; never imported or executed by this program.",
            "source_expressions":["PRX/SI.tex eq:sourceoperations, eq:completeprotonsource, eq:gradesourcefunctional, eq:fullstatenorm, eq:W",
                "SEATS/R208_PAPER.tex eq:alpha, eq:strong, eq:WW, eq:GF, eq:weakangle, eq:top, eq:G, eq:leptons",
                "CARRIER/WHERE_THE_REWRITE_BROKE_2026-11-08.md"],
            "status":"Finite carriers and reductions are computed here. Complete source expressions are inherited from accepted theory. Their simultaneous uniqueness from one global normalization object is not asserted by this program.",
        },
        "finite_certificates":{
            "gamma_matrices":[matrix_strings(g) for g in c["gamma"]],
            "partner":matrix_strings(c["partner"]),
            "pair_eigenvalues":dict(Counter([6-2*x.bit_count() for x in c["even"]])),
            "exterior_dimension":len(c["exterior"][0]),
            "exterior_degree_dimensions":dict(c["degree_counts"]),
            "relation_masks":w["vertices"],"record_count":len(w["records"]),
            "arc_count":len(w["arcs"]),"link_count":len(spans["links"]),
            "critical_step":exact(w["critical"]),
            "law":exact(w["law"]),
            "grade_factors":{str(k):exact(v) for k,v in w["grade_factors"].items()},
            "quarter_grade_factors":[[exact(x) for x in row] for row in w["quarter_grade_factors"]],
            "transmission_t0":exact(w["t0"]),"reflection_r0":exact(w["r0"]),
            "axis_transmission":exact(w["tv"]),"axis_reflection":exact(w["rv"]),
            "return_F":exact(r["f"]),"signed_return_Phi":exact(r["phi"]),
            "joint_return":exact(r["joint"]),"signed_krylov_rank":r["signed_krylov_rank"],
            "return_mean":exact(r["ell"]),"return_variance":exact(r["var_ell"]),
            "visit_means":matrix_strings(r["mean"]),"visit_covariance":matrix_strings(r["covariance"]),
            "short_return_counts":r["short_counts"],"short_signed_counts":r["short_signs"],
            "retained_records":len(norm["kept"]),"departures":norm["m"],
            "departures_by_axis":norm["counts"],"passage_weights":list(map(exact,norm["passage_mass"])),
            "steps_per_retained_departure":exact(norm["tau"]),
            "fullnorm_demonstrator":exact(norm["norm_demonstrator"]),
            "c_L":exact(norm["c_l"]),"eta_h":exact(norm["eta_h"]),"eta_0":exact(norm["eta_0"]),
            "critical_resistance":exact(norm["resistance"]),
            "circulation_rank":spans["cycle_rank"],"stiffness":exact(spans["kappa"]),
            "span_spacing_vertices":[[exact(v) for v in x] for x in spans["spacing_vertices"]],
            "span_squared_gap_sums":list(map(exact,spans["squared_sums"])),
            "span_marks":list(map(exact,spans["marks"])),"span_gaps":list(map(exact,spans["gaps"])),
            "span_mean":exact(spans["mean_d"]),"span_variance":exact(spans["var_d"]),
            "meeting_f":exact(s["f"]),"meeting_rate_nu":exact(s["nu"]),
            "weak_covariance":matrix_strings(s["c1"]),
            "scalar_moved_rank":s["moved_rank"],"rotation_dimension":s["rotation_dimension"],
            "moved_share_from_signed_return":exact(s["moved_share"]),
            "pair_contraction_Gram":matrix_strings(s["pair_gram"]),
            "pair_transfer":matrix_strings(s["f0"]),"pair_transfer_determinant":exact(s["f0"].det()),
        },
        "inherited_completion":{
            "sources":["PRX/SI.tex eq:completeprotonsource and eq:gradesourcefunctional",
                       "SEATS/R208_PAPER.tex eq:alpha, eq:strong, eq:WW, eq:GF, eq:weakangle, eq:top, eq:G, eq:leptons",
                       "CARRIER/WHERE_THE_REWRITE_BROKE_2026-11-08.md"],
            "H":decimal(solved["H"]),"M_plus":decimal(solved["M_plus"]),"M_minus":decimal(solved["M_minus"]),
            "N_H":decimal(solved["N"]),"harmonic_terms":HARMONIC_TERMS,
            "first_harmonics":list(map(exact,solved["harmonics"][:8])),
            "uniform_harmonic_tail_bound_exact":exact(solved["harmonic_tail"]),
            "uniform_harmonic_tail_bound_decimal":decimal(mpr(solved["harmonic_tail"]),12),
            "tail_scope":"Bounds truncation only, uniformly for 0<=H<=1; decimal evaluations use the stated mpmath precision.",
            "complete_past_tau_d_times_M_plus_1_plus_N":decimal(solved["complete_past"]),
            "complete_source_nu_times_tau_d_times_H":decimal(solved["complete_source"]),
            "electric_feedback":decimal(solved["feedback"]),
            "weak_return_expression":"sqrt(H)*F'(sqrt(H))/F'(1)",
            "weak_return":decimal(solved["weak_return"]),
            "scalar_susceptibility":exact(solved["susceptibility"]),
            "y_t_squared_exact":exact(solved["yt2"]),
            "plane_comparison_step":exact(solved["plane_step"]),
            "plane_signed_return":exact(solved["plane_return"]),
            "a":exact(solved["response_a"]),
            "proton_complete_source":"stationary singlet comparison - log(det F0)/L(Omega) + V_vector(a) + V_not_h'(a)/mean_return",
            "proton_stationary_phase":exact(solved["proton_stationary_phase"]),
            "proton_vector_volume":exact(solved["proton_vector_volume"]),
            "proton_unheld_volume":exact(solved["proton_unheld_volume"]),
            "one_history_log_rate":decimal(solved["rate"]),
            "whole_frame_transfer":decimal(solved["whole"]),
            "whole_transmission_exponent":exact(solved["exponent_t"]),
            "whole_departure_exponent":exact(solved["exponent_eta"]),
            "lepton_sources":solved["lepton_source_descriptions"],
        },
        "intrinsic":{
            "alpha":decimal(solved["values"]["alpha_0"]),
            "alpha_inverse":decimal(solved["values"]["alpha_0_inverse"]),
            "alpha_s":decimal(solved["values"]["alpha_s"]),
            "GF_E2":decimal(solved["values"]["G_F_E_p_squared"]),
            "sin2theta_W":decimal(solved["values"]["weak_angle_MSbar"]),
            "lambda_H":decimal(solved["values"]["lambda_H"]),
            "y_t":decimal(solved["values"]["y_t"]),
            "mu_e":decimal(solved["values"]["m_mu_over_m_e"]),
            "tau_mu":decimal(solved["values"]["m_tau_over_m_mu"]),
            "proton_e":decimal(solved["values"]["m_p_over_m_e"]),
            "G_E2":decimal(solved["values"]["G_E_p_squared_over_hbar_c"]),
            "H":decimal(solved["H"]),"N":decimal(solved["N"]),
            "W_weak":decimal(solved["weak_return"]),
        },
        "additional_dimensionless_solution":{k:decimal(v) for k,v in solved["values"].items()},
        "one_form":[{"point":x["point"],"e_D":decimal(x["e"]),"n_D":x["n"],"P_D":"swap" if x["kept"] else "I - swap",
                     "pi_D":exact(x["pi"]),"c_D":decimal(x["c"]),"meet_size":x["meet"],"p_D":exact(x["p"]),
                     "g_D":decimal(x["g"])} for x in solved["one_form"]],
        "checks":log.checks,
    }
    log.say()
    log.say("Native exact return and span data")
    for key in ("return_F","signed_return_Phi","joint_return","visit_covariance","steps_per_retained_departure",
                "stiffness","span_marks","span_gaps","meeting_f","meeting_rate_nu"):
        log.say(f"{key} = {payload['finite_certificates'][key]}")
    log.say()
    log.say("Complete source values; no experimental comparison")
    for key in ("H","N_H","weak_return","whole_frame_transfer"):
        log.say(f"{key} = {payload['inherited_completion'][key]}")
    log.say(f"harmonic truncation <= {payload['inherited_completion']['uniform_harmonic_tail_bound_decimal']}")
    log.say()
    log.say("One form at the four points: g_D = [e_D^2 pi_D c_D]^(p_D)")
    for x in solved["one_form"]:
        log.say(f"{x['point']}: e_D = {mp.nstr(x['e'], 30)}, n_D = {x['n']}, P_D = {'swap' if x['kept'] else 'I - swap'}, "
                f"pi_D = {x['pi']}, c_D = {mp.nstr(x['c'], 30)}, |S_D| = {x['meet']}, p_D = {x['p']}, g_D = {mp.nstr(x['g'], 30)}")
    log.say()
    for key,value in payload["additional_dimensionless_solution"].items():
        log.say(f"{key} = {value}")
    log.say()
    log.say(f"All {len(log.checks)} checks passed. Exact identities and decimal evaluations are labelled above.")
    output_dir.mkdir(parents=True,exist_ok=True)
    json_path = output_dir/"INTRINSIC_1532.json"
    out_path = output_dir/"SOLVE_1532.out"
    json_path.write_text(json.dumps(payload,indent=2,sort_keys=True)+"\n",encoding="ascii")
    out_path.write_text("\n".join(log.lines)+"\n",encoding="ascii")
    return payload


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir",type=Path,default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    run(args.output_dir)
