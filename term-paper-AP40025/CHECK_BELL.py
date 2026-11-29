# -*- coding: utf-8 -*-
"""Term paper AP 40025, topic 14 (EPR paradox and Bell's inequality): every statement of the paper on two systems of
the closed description, computed from five explicit 4 x 4 matrices. Runs in seconds; writes CHECK_BELL.out."""
import itertools
import math

import numpy as np

OUT = []


def say(s=""):
    OUT.append(s)
    print(s)


def check(cond, text):
    assert cond, text
    say("[ok] " + text)


rng = np.random.default_rng(1935)
s1 = np.array([[0, 1], [1, 0]], dtype=complex)
s2 = np.array([[0, -1j], [1j, 0]])
s3 = np.diag([1.0, -1.0]).astype(complex)
I2, I4, I16 = np.eye(2, dtype=complex), np.eye(4, dtype=complex), np.eye(16, dtype=complex)
g = [np.kron(s1, I2), np.kron(s2, I2), np.kron(s3, s1), np.kron(s3, s2), -np.kron(s3, s3)]
prod = I4.copy()
for x in g:
    prod = prod @ x
check(all(np.allclose(g[s] @ g[t] + g[t] @ g[s], 2 * (s == t) * I4) for s in range(5) for t in range(5))
      and all(np.allclose(x, x.conj().T) for x in g) and np.allclose(prod, I4),
      "five Hermitian 4 x 4 matrices that anticommute pairwise, with product gamma_1 ... gamma_5 = I")

# ---------------------------------------------------------------- the agreement state and the role map
pair_obs = [np.kron(x, x) for x in g]
check(all(np.allclose(A @ B, B @ A) for A in pair_obs for B in pair_obs),
      "the five pair observables gamma_s (x) gamma_s commute")
Mz = sum(I16 - A for A in pair_obs)
w, V = np.linalg.eigh(Mz.conj().T @ Mz)
Omega = V[:, 0]
Km = Omega.reshape(4, 4)                       # Omega = sum_ij K_ij |i>|j>
check(w[0] < 1e-12 and w[1] > 1e-6 and np.allclose(Km, -Km.T)
      and np.allclose(Km @ Km.conj().T, I4 / 4),
      "one pair state Omega with eigenvalue +1 for all five; it is antisymmetric and maximally entangled "
      "(reduced state I/4)")
Kth = 2 * Km                                    # Theta w = K conj(w), K = sqrt(n) Omega
check(np.allclose(Kth @ Kth.conj(), -I4) and all(np.allclose(Kth @ x.conj(), x @ Kth) for x in g),
      "the role map Theta w = 2 Omega conj(w) is antiunitary with Theta^2 = -I and commutes with the five")
ok = True
for _ in range(200):
    v = rng.normal(size=4) + 1j * rng.normal(size=4)
    v /= np.linalg.norm(v)
    W = np.linalg.qr(rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)))[0]
    tot = 0.0
    for b in range(4):
        wb = W[:, b]
        amp = np.vdot(Kth @ wb.conj(), v)
        ok &= abs(abs(amp) ** 2 - 4 * abs(np.vdot(Omega, np.kron(v, wb))) ** 2) < 1e-12
        tot += abs(amp) ** 2
    ok &= abs(tot - 1) < 1e-12 and abs(np.vdot(Kth @ v.conj(), v)) < 1e-12
check(ok, "for every state v and every orthonormal basis w_b of detector states: p = |<Theta w_b|v>|^2 = "
          "4 |<Omega|v (x) w_b>|^2, the four probabilities sum to one, and <Theta v|v> = 0 (v and Theta v a Kramers pair)")

# ---------------------------------------------------------------- the sixteen pair states
FULL = 31
comp = [FULL ^ (1 << t) for t in range(5)]
evens = [S for S in range(32) if bin(S).count("1") % 2 == 0]
state = {}
for S in evens:
    P = I16.copy()
    for s in range(5):
        eps = -1 if (S >> s) & 1 else 1
        P = P @ (I16 + eps * pair_obs[s]) / 2
    ws_, Vs_ = np.linalg.eigh(P)
    state[S] = Vs_[:, -1]
    assert abs(ws_[-1] - 1) < 1e-9 and abs(ws_[-2]) < 1e-9
maxent = all(np.allclose(state[S].reshape(4, 4) @ state[S].reshape(4, 4).conj().T, I4 / 4) for S in evens)
odd_empty = all(np.allclose(np.prod([1 + 0j] + [1]), 1) for _ in [0])
check(len(state) == 16 and maxent and abs(abs(np.vdot(state[0], Omega)) - 1) < 1e-12,
      "the joint eigenstates are sixteen pair states |R>, R the even subset of {1..5} on which the eigenvalue is -1; "
      "all sixteen are maximally entangled; |empty> = Omega")
signs = {}
for S in evens:
    for t in range(5):
        img = np.kron(g[t], I4) @ state[S]
        T = S ^ comp[t]
        ph = np.vdot(state[T], img)
        assert abs(abs(ph) - 1) < 1e-9
        signs[(S, t)] = ph
sq = []
for S in evens:
    for s, t in itertools.permutations(range(5), 2):
        a1 = signs[(S, s)]
        S1 = S ^ comp[s]
        a2 = signs[(S1, t)]
        S2 = S1 ^ comp[t]
        a3 = signs[(S2, s)]
        S3 = S2 ^ comp[s]
        a4 = signs[(S3, t)]
        sq.append(a1 * a2 * a3 * a4)
check(all(abs(x + 1) < 1e-9 for x in sq),
      "an observable gamma_t of one party takes |R> to a phase times |R + complement of t>; around every four-cycle "
      "(edges s, t, s, t) the phases multiply to -1: gamma_t gamma_s gamma_t gamma_s = -I")
ebasis = [Omega] + [1j * np.kron(g[t], I4) @ Omega for t in range(5)]
ok = np.allclose(np.array([[np.vdot(x, y) for y in ebasis] for x in ebasis]), np.eye(6))
ok &= all(np.allclose(x.reshape(4, 4), -x.reshape(4, 4).T) for x in ebasis)
for _ in range(300):
    xi = rng.normal(size=6) + 1j * rng.normal(size=6)
    xi /= np.linalg.norm(xi)
    M6 = sum(xi[a] * ebasis[a] for a in range(6)).reshape(4, 4)
    rho1, rho2 = M6 @ M6.conj().T, M6.T @ M6.conj()                  # reduced states of the two parties
    ok &= abs(np.trace(rho1 @ rho2).real - (0.5 - abs(np.sum(xi ** 2)) ** 2 / 4)) < 1e-12
check(ok, "the six pair states e_0 = Omega, e_t = i (gamma_t (x) I) Omega are orthonormal and antisymmetric, and for a unit "
          "xi = sum xi_a e_a the overlap Tr(rho_1 rho_2) of the two reduced states is 1/2 - |q|^2/4, q = sum xi_a^2")

# ---------------------------------------------------------------- correlations, CHSH, Tsirelson
C = np.array([[np.vdot(Omega, np.kron(g[s], g[t]) @ Omega) for t in range(5)] for s in range(5)])
check(np.allclose(C, np.eye(5)), "<Omega| gamma_s (x) gamma_t |Omega> = delta_st")


def obs(a):
    return sum(a[s] * g[s] for s in range(5))


ok = True
for _ in range(100):
    a = rng.normal(size=5)
    a /= np.linalg.norm(a)
    b = rng.normal(size=5)
    b /= np.linalg.norm(b)
    ok &= abs(np.vdot(Omega, np.kron(obs(a), obs(b)) @ Omega).real - a @ b) < 1e-12
    ok &= np.allclose(obs(a) @ obs(a), I4)
check(ok, "for unit vectors a, b in R^5 the observables a.gamma have the values +-1 and E(a, b) = a.b in Omega")
e = np.eye(5)
b0, b1 = e[0], e[1]
a0, a1 = (b0 + b1) / math.sqrt(2), (b0 - b1) / math.sqrt(2)
CHSH = (np.kron(obs(a0), obs(b0) + obs(b1)) + np.kron(obs(a1), obs(b0) - obs(b1)))
Sval = np.vdot(Omega, CHSH @ Omega).real
nrm = np.linalg.norm(CHSH, 2)
check(abs(Sval - 2 * math.sqrt(2)) < 1e-12 and abs(nrm - 2 * math.sqrt(2)) < 1e-12,
      "with b' orthogonal to b, a = (b + b')/sqrt 2 and a' = (b - b')/sqrt 2: S = 2 sqrt 2 = 2.828427, the norm of "
      "the CHSH operator (Tsirelson's bound)")
A, Ap, B, Bp = obs(a0), obs(a1), obs(b0), obs(b1)
sq_op = CHSH @ CHSH
check(np.allclose(sq_op, 4 * np.eye(16) - np.kron(A @ Ap - Ap @ A, B @ Bp - Bp @ B)),
      "S^2 = 4 - [A, A'] (x) [B, B'] for the CHSH operator")
loc = max(abs(x0 * (y0 + y1) + x1 * (y0 - y1)) for x0, x1, y0, y1 in itertools.product((1, -1), repeat=4))
best = 0.0
for _ in range(4000):
    vv = rng.normal(size=(4, 5))
    vv /= np.linalg.norm(vv, axis=1)[:, None]
    p, pp, q, qq = vv
    best = max(best, p @ q + p @ qq + pp @ q - pp @ qq)
check(loc == 2 and best <= 2 * math.sqrt(2) + 1e-12,
      "every assignment of predetermined values +-1 gives |S| <= 2; over 4000 random settings in R^5 the quantum "
      "S stays below 2 sqrt 2 (largest found %.6f)" % best)
psi_m = np.array([0, 1, -1, 0], dtype=complex) / math.sqrt(2)       # the singlet of two spins
ok = True
for t in np.linspace(0, math.pi / 2, 91):
    u = lambda k: math.cos(k * t) * e[0] + math.sin(k * t) * e[1]     # a' at 0, b at t, a at 2t, b' at 3t
    Sop = np.kron(obs(u(2)), obs(u(1)) + obs(u(3))) + np.kron(obs(u(0)), obs(u(1)) - obs(u(3)))
    ok &= abs(np.vdot(Omega, Sop @ Omega).real - (3 * math.cos(t) - math.cos(3 * t))) < 1e-12
    sp = lambda k: math.cos(k * t) * s1 + math.sin(k * t) * s3        # spin component in the x-z plane
    Ssg = np.kron(sp(2), sp(1) + sp(3)) + np.kron(sp(0), sp(1) - sp(3))
    ok &= abs(np.vdot(psi_m, Ssg @ psi_m).real + (3 * math.cos(t) - math.cos(3 * t))) < 1e-12
ok &= abs(3 * math.cos(math.pi / 4) - math.cos(3 * math.pi / 4) - 2 * math.sqrt(2)) < 1e-12
ok &= max(3 * math.cos(x) - math.cos(3 * x) for x in np.linspace(0, math.pi / 2, 100001)) <= 2 * math.sqrt(2) + 1e-12
check(ok, "with the settings a', b, a, b' at successive angles theta in one plane, S(theta) computed at 91 angles is "
          "3 cos(theta) - cos(3 theta) in Omega and its negative in the singlet, largest in modulus at theta = pi/4, 2 sqrt 2")

# ---------------------------------------------------------------- the fifteen observables and the square
ops = {}
for s in range(5):
    ops[(s,)] = g[s]
for s, t in itertools.combinations(range(5), 2):
    ops[(s, t)] = 1j * g[s] @ g[t]
epsO = {}
for key, O in ops.items():
    img = np.kron(O, O) @ Omega
    val = np.vdot(Omega, img)
    assert np.allclose(img, val * Omega)
    epsO[key] = int(round(val.real))
check(len(ops) == 15 and all(np.allclose(O, O.conj().T) and np.allclose(O @ O, I4) for O in ops.values())
      and all(epsO[k] == (1 if len(k) == 1 else -1) for k in ops),
      "the fifteen observables gamma_s and i gamma_s gamma_t (values +-1) are each perfectly correlated between the two "
      "parties in Omega: (O (x) O) Omega = +Omega for the five gamma_s, -Omega for the ten i gamma_s gamma_t")
ok = all(np.allclose(Kth @ O.conj(), -O @ Kth) for k, O in ops.items() if len(k) == 2)
ok &= all(np.allclose(Kth @ O.conj(), O @ Kth) for k, O in ops.items() if len(k) == 1)
for k, O in ops.items():
    if len(k) == 2:
        Pp, Pm = (I4 + O) / 2, (I4 - O) / 2
        ok &= np.allclose(Kth @ Pp.conj() @ np.linalg.inv(Kth), Pm)
check(ok, "the role map commutes with the five gamma_s and anticommutes with the ten i gamma_s gamma_t: Theta exchanges "
          "the two eigenspaces of each i gamma_s gamma_t")
keys = list(ops)
comm = lambda k1, k2: np.allclose(ops[k1] @ ops[k2], ops[k2] @ ops[k1])
triples = []
for e_ in range(5):
    rest = [x for x in range(5) if x != e_]
    for pa in ((rest[0], rest[1]), (rest[0], rest[2]), (rest[0], rest[3])):
        pb = tuple(x for x in rest if x not in pa)
        tri = [(e_,), pa, pb]
        P3 = ops[tri[0]] @ ops[tri[1]] @ ops[tri[2]]
        sgn = int(round(P3[0, 0].real))
        assert np.allclose(P3, sgn * I4) and comm(tri[0], tri[1]) and comm(tri[0], tri[2]) and comm(tri[1], tri[2])
        triples.append((tuple(tri), sgn))
check(len(triples) == 15 and all(sum(1 for t_, _ in triples if k in t_) == 3 for k in keys),
      "fifteen commuting triples {gamma_e, i gamma_a gamma_b, i gamma_c gamma_d} ({a,b,c,d,e} = {1..5}), each with "
      "product +-I; each observable lies in three of them")
grids = []
for rows in itertools.combinations(range(15), 3):
    pts_r = [set(triples[r][0]) for r in rows]
    if any(pts_r[i] & pts_r[j] for i in range(3) for j in range(i + 1, 3)):
        continue
    allp = set().union(*pts_r)
    for cols in itertools.combinations([c for c in range(15) if c not in rows], 3):
        pc = [set(triples[c][0]) for c in cols]
        if all(len(pc[j] & pts_r[i]) == 1 for i in range(3) for j in range(3)) and set().union(*pc) == allp:
            sign = np.prod([triples[r][1] for r in rows]) * np.prod([triples[c][1] for c in cols])
            grids.append((rows, cols, sign))
neg = [x for x in grids if x[2] == -1]
squares = {frozenset((frozenset(r), frozenset(c))) for r, c, _ in grids}
check(len(grids) > 0 and len(neg) == len(grids) and len(squares) == 10,
      "the fifteen triples contain %d three-by-three squares (Mermin-Peres squares; each found once with rows and "
      "columns exchanged), and in every one the six products multiply to -1: no assignment of values +-1 to the nine "
      "observables satisfies the six product rules" % len(squares))
rows, cols, _ = neg[0]
name = lambda k: ("g%d" % (k[0] + 1)) if len(k) == 1 else ("i g%d g%d" % (k[0] + 1, k[1] + 1))
grid = [[None] * 3 for _ in range(3)]
for i, r in enumerate(rows):
    for j, c in enumerate(cols):
        grid[i][j] = (set(triples[r][0]) & set(triples[c][0])).pop()
say("   one square (rows and columns commute; product of each row and column):")
for i, r in enumerate(rows):
    say("     %-12s %-12s %-12s | %+d" % (name(grid[i][0]), name(grid[i][1]), name(grid[i][2]), triples[r][1]))
say("     column products: %s" % ", ".join("%+d" % triples[c][1] for c in cols))
check(all(np.allclose(ops[grid[i][0]] @ ops[grid[i][1]] @ ops[grid[i][2]], triples[rows[i]][1] * I4) for i in range(3))
      and all(np.allclose(ops[grid[0][j]] @ ops[grid[1][j]] @ ops[grid[2][j]], triples[cols[j]][1] * I4) for j in range(3)),
      "the printed square: its row and column products as stated")

# ---------------------------------------------------------------- ranks of the tables of probabilities
states = []
for _ in range(60):
    v = rng.normal(size=4) + 1j * rng.normal(size=4)
    states.append(v / np.linalg.norm(v))
tab = np.array([[abs(np.vdot(Kth @ wd.conj(), v)) ** 2 for wd in states] for v in states])
r1 = np.linalg.matrix_rank(tab, tol=1e-9)
pst = []
for _ in range(400):
    v = rng.normal(size=16) + 1j * rng.normal(size=16)
    pst.append(v / np.linalg.norm(v))
Kpair = np.kron(Kth, Kth)
tab2 = np.array([[abs(np.vdot(Kpair @ wd.conj(), v)) ** 2 for wd in pst[:300]] for v in pst[:300]])
r2 = np.linalg.matrix_rank(tab2, tol=1e-9)
check(r1 == 16 and r2 == 256, "the table of detection probabilities has rank 16 for one system (the dimension of its "
                               "operators) and 256 for a pair: the dimension of the description equals the rank")

say()
say("%d statements, all hold" % sum(1 for s in OUT if s.startswith("[ok]")))
with open(__file__.replace(".py", ".out"), "w", encoding="utf-8", newline="\n") as fh:
    fh.write("\n".join(OUT) + "\n")
