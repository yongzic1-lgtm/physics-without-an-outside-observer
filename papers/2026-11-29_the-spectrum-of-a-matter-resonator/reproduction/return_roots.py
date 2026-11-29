"""Standing roots of the original one-line hold, including its sixth strength.

This calculation uses the R338 b22 scale and contact. Its terminal reversed
pair uses the two-line memory prescribed in SEAT_OP10 section 6. The ordinary
hold is the propagation used by b22 for an F closing. The powers of their
characteristic polynomials count all states, before choosing a positive root.

For an unmarked line the positive root obeys
    lambda^4 = t (3 lambda + eta)(3 lambda + eta t),  t=exp(-S).
The ordinary path has eta=4 and the terminal reversed pair has eta=3/(1+j).
For additional turning directions, root_factor gives eight blocks. With four
non-held lines set M=diag(sigma_s v_s)(J-I). For the ordinary path NT is
diag(sigma_s v_s)J. For the terminal reversed pair NT=M(I+beta R^{-1})^{-1}.
The product of the eight determinants acquires lambda**(-48) on 80 states or
lambda**192 on 320 states. Signed paths use the two eigenspaces of H gamma_r.
These logarithms measure propagation. A rest mass assigned to a particular
two- or three-end state also uses that state's other terms.
"""

from decimal import Decimal, localcontext
from collections import Counter
from fractions import Fraction
from itertools import product
from math import exp, log, prod

import os

for backend in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[backend] = '1'

import numpy as np
from b22_equations import two_systems
from mass_solver import evaluate, upstream
from mass_register import full_ratio
import sympy as sp


axes = tuple(range(5))
other = axes[1:]
points = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
shift = tuple(31 ^ (1 << s) for s in axes)
identity = np.eye(4)
ones = np.ones((4, 4))
off = ones - identity
characters = tuple((1, *rest) for rest in product((1, -1), repeat=3))


def dense_walk(t, turns, remembered, contact, signs=None):
    if remembered:
        states = [(x, p, a) for x in points for p in axes for a in axes if p != a]
    else:
        states = [(x, a) for x in points for a in axes]
    index = {state: i for i, state in enumerate(states)}
    b = np.zeros((len(states), len(states)))
    for i, state in enumerate(states):
        x, a = state[0], state[-1]
        for s in axes:
            if s == a or (remembered and a == 0 and state[1] == s):
                continue
            w = (t if x & 1 else 1) * turns[s]
            if signs is not None:
                w *= signs[x,s]
            y = x ^ shift[s]
            if remembered and s == 0:
                for before in other:
                    b[index[y, before, 0], i] += w * contact[before-1, a-1]
            elif remembered:
                b[index[y, a, s], i] += w
            else:
                b[index[y, s], i] += w
    return b


def four_axes(character, turns, remembered, contact):
    signed_steps = np.diag(np.multiply(character, turns[1:]))
    m = signed_steps @ off
    n = m if remembered else signed_steps @ ones
    return m, n @ contact if remembered else n


def root_factor(lam, t, turns, character, remembered, contact):
    m, nt = four_axes(character, turns, remembered, contact)
    a = prod(character) * turns[0]
    # The held line leaves the held bit unchanged. Each other line flips it.
    return lam**4 * identity - t * (lam*m + a*t*nt) @ (lam*m + a*nt)


def ordinary_factor(lam, t, character):
    a, c = prod(character), sum(character)
    return (lam**2-t)**2 * ((lam**3+3*t*lam+4*a*t)
                            * (lam**3+3*t*lam+4*a*t**2)
                            - c**2*t*lam**2*(lam+a)*(lam+a*t))


def compare_full_determinants(t, turns, remembered, contact):
    b = dense_walk(t, turns, remembered, contact)
    multiplicity = 192 if remembered else -48
    worst = 0.0
    for lam in (1.17+0.73j, -0.37+0.94j, 2.1-0.53j):
        s_full, l_full = np.linalg.slogdet(lam*np.eye(len(b)) - b)
        s_red, l_red = (lam / abs(lam))**multiplicity, multiplicity*log(abs(lam))
        for character in characters:
            block = root_factor(lam, t, turns, character, remembered, contact)
            s_block, l_block = np.linalg.slogdet(block)
            s_red *= s_block
            l_red += l_block
            if not remembered and np.array_equal(turns, np.ones(5)):
                p = ordinary_factor(lam, t, character)
                assert abs(np.linalg.det(block)/(lam**6*p) - 1) < 1e-11
        worst = max(worst, abs(s_full - s_red), abs(l_full-l_red))
    assert worst < 1e-9, worst
    return worst


def signed_blocks(c):
    """Reduce the native signed point algebra by H*gamma_r, using both signs.

    H is the sign of the held bit. H and gamma_r commute; each anticommutes
    with all four other point moves. Their product is therefore conserved.
    """
    nxt = c['holds_'].__globals__['nxt']
    masks = [sum(1<<s for s in axes if c['holds_'](x,s)) for x in range(16)]
    assert sorted(masks) == list(points)
    signs, gammas = {}, [np.zeros((16,16)) for s in axes]
    for x in range(16):
        for s in axes:
            y, sign = nxt[x,s]
            assert masks[x] ^ shift[s] == masks[y]
            signs[masks[x],s] = sign
            gammas[s][y,x] = sign
    h = np.diag([1-2*(x&1) for x in masks])
    q = h@gammas[0]
    for s in axes:
        assert np.array_equal(q@gammas[s], gammas[s]@q)
    blocks = {}
    for a in (1,-1):
        columns = []
        for bit in (0,1):
            pos = [i for i,x in enumerate(masks) if x&1 == bit]
            eig, vectors = np.linalg.eigh(q[np.ix_(pos,pos)])
            keep = np.isclose(eig, a)
            assert keep.sum() == 4
            columns.append(np.eye(16)[:,pos] @ vectors[:,keep])
        u = [[columns[1-b].T@gammas[s]@columns[b] for s in other] for b in (0,1)]
        assert np.max(abs(columns[0].T@gammas[0]@columns[0]-a*identity)) < 1e-14
        assert np.max(abs(columns[1].T@gammas[0]@columns[1]+a*identity)) < 1e-14
        blocks[a] = u
    return signs, blocks


def signed_check(t, turns, remembered, contact, signs, blocks):
    b = dense_walk(t, turns, remembered, contact, signs)
    multiplicity = 192 if remembered else -48
    contrast = np.kron(off,identity)
    every = np.kron(ones,identity)
    boundary = np.kron(contact,identity)
    worst = 0.
    for lam in (1.17+.73j, -.37+.94j, 2.1-.53j):
        sign0, log0 = np.linalg.slogdet(lam*np.eye(len(b))-b)
        sign, norm = (lam/abs(lam))**multiplicity, multiplicity*log(abs(lam))
        for a,u in blocks.items():
            links = []
            for bit in (0,1):
                g = np.zeros((16,16))
                for s in other:
                    cells = slice(4*(s-1),4*s)
                    g[cells,cells] = turns[s]*u[bit][s-1]
                m = g@contrast
                nt = m@boundary if remembered else g@every
                links.append(lam*m + a*(1-2*bit)*turns[0]*(t if bit else 1)*nt)
                if bit == 0:
                    first_contact = nt
                else:
                    # At lambda=t**(1/3)*y the leading product is m_1 N_0 T.
                    # In the ordinary signed path its square vanishes by the
                    # pairwise anticommutation, for arbitrary turning weights.
                    leading = m@first_contact
                    if remembered:
                        assert np.linalg.matrix_rank(leading) == len(leading)
                    else:
                        assert np.max(abs(leading@leading)) < 2e-13
            small = lam**4*np.eye(16) - t*links[1]@links[0]
            ss, ll = np.linalg.slogdet(small)
            sign *= ss
            norm += ll
            if not remembered and np.array_equal(turns,np.ones(5)):
                poly = (lam**2-t)**2 * ((lam**3+3*t*lam+4*a*t)
                      * (lam**3+3*t*lam-4*a*t*t)
                      -4*t*lam**2*(lam+a)*(lam-a*t))
                assert abs(np.linalg.det(small)/(lam**24*poly**4)-1) < 1e-10
        worst = max(worst,abs(sign0-sign),abs(log0-norm))
    assert worst < 1e-9, worst
    return worst


def positive_root(strength, eta):
    """Solve at finite exp(-strength) without feeding an underflowed t to eig.

    q=lambda/exp(-strength/3) stays of order one for every strength here.
    The cut at 1e-65 limits the printed log to far beyond input precision.
    """
    with localcontext() as dc:
        dc.prec = 82
        s, eta = Decimal(str(strength)), Decimal(str(eta))
        z = (-s/3).exp()
        lo, hi = Decimal(0), Decimal(5)
        while hi-lo > Decimal('1e-68'):
            q = (lo+hi)/2
            if q**4 < (3*z*q + eta)*(3*q + eta*z*z):
                lo = q
            else:
                hi = q
        q = (lo+hi)/2
        residual = abs(q**4 / ((3*z*q+eta)*(3*q+eta*z*z))-1)
        assert residual < Decimal('1e-65')
        lam = z*q
        own_free = (3+(9+4*eta).sqrt())/2
        rate, own_rate = (Decimal(4)/lam).ln(), (own_free/lam).ln()
        # Implicit derivative of the same simple root with respect to strength.
        b = 3*z*q/(3*z*q+eta)
        c = 3*q/(3*q+eta*z*z)
        slope = (1 + (b + 2*(1-c))/(4-b-c))/3
        return float(rate), float(own_rate), float(slope)


def positive_joint(t, turns, remembered, contact):
    # Positive matrix crossing in the trivial character, before smoothing or
    # any character or mode truncation. Intended for representable t.
    m, nt = four_axes((1,)*4, turns, remembered, contact)
    lo, hi = 0., 4.1
    a = turns[0]
    for _ in range(95):
        lam = (hi+lo)/2
        positive = t * (lam*m+a*t*nt) @ (lam*m+a*nt)
        if lam**4 < max(np.linalg.eigvals(positive).real):
            lo = lam
        else:
            hi = lam
    return (hi+lo)/2


def original_inputs():
    c = two_systems(0, 1, 1j, joint=True)
    fixed = upstream(c)
    matter = fixed[1]
    _, ratio = full_ratio(c, matter)
    _, _, _, scale = evaluate(c, fixed, float(ratio))
    log_laws = fixed[-1]
    beta = exp(2*log_laws[c['d_all']])/c['n8']
    j = beta*c['j_unit']
    holds = c['held_of'](scale, j, log_laws, c['f'], matter)['S']
    s6 = scale * exp(matter[32] - matter[27])
    assert abs(s6/holds[4] - 17/37*(3/2)**12) < 5e-11
    boundary = c['R_cc_inv']
    contact = np.linalg.inv(identity+beta*boundary)
    assert np.allclose(contact.sum(axis=1), 1/(1+j), rtol=0, atol=3e-15)
    mean_mode = np.trace(contact @ (ones/4))
    other_mode = np.trace(contact @ (identity-ones/4))/3
    assert np.max(abs(contact-mean_mode*ones/4-other_mode*(identity-ones/4))) < 8e-15
    assert abs(j - c['kept_factors'](beta)[0]) < 4e-15
    return c, holds, s6, j, contact


def least_visits(signs):
    # Outside the held half only r preserves membership. Two r's cannot be
    # consecutive. A closed (r,p,q)^2 attains the lower bound of one in three.
    for x in points:
        if x & 1 == 0:
            assert [s for s in axes if (x ^ shift[s]) & 1 == 0] == [0]
    for p in other:
        for q in other:
            if p == q:
                continue
            x, sign = 0, 1
            occupied = 0
            for s in (0,p,q)*2:
                occupied += x & 1
                sign *= signs[x,s]
                x ^= shift[s]
            assert x == 0 and sign == -1 and occupied == 2
    for last in other:
        assert sum(p != q for p in other for q in other) == 12
        assert sum(p != last and p != q for p in other for q in other) == 9


def newton_slopes(polynomial, lam, t):
    # A lower edge of horizontal length n and slope -a gives n roots of
    # order t**a as t tends to zero through positive values.
    smallest = {}
    for (i,j), coeff in sp.Poly(polynomial,lam,t).terms():
        if coeff:
            smallest[i] = min(j,smallest.get(i,j))
    hull = []
    for x,y in sorted(smallest.items()):
        while len(hull) >= 2:
            (r,s),(u,v) = hull[-2:]
            if (u-r)*(y-v) > (v-s)*(x-u):
                break
            hull.pop()
        hull.append((x,y))
    slopes = Counter()
    for ((r,s),(u,v)) in zip(hull,hull[1:]):
        slopes[Fraction(s-v,u-r)] += u-r
    return slopes


def limiting_slopes():
    lam,t = sp.symbols('lambda t')
    unsigned,signed = Counter(),Counter()
    for character in characters:
        unsigned.update(newton_slopes(ordinary_factor(lam,t,character),lam,t))
    for a in (1,-1):
        poly = (lam**2-t)**2 * ((lam**3+3*t*lam+4*a*t)*(lam**3+3*t*lam-4*a*t*t)
                                  -4*t*lam**2*(lam+a)*(lam-a*t))
        for _ in range(4):
            signed.update(newton_slopes(poly,lam,t))
    assert unsigned == {Fraction(1,3):12,Fraction(2,5):20,Fraction(1,2):40,1:8}
    assert signed == {Fraction(2,5):40,Fraction(1,2):32,1:8}
    for name,counts in [('ordinary',unsigned),('ordinary signed',signed)]:
        print(name+' root slopes: '+', '.join(f'{k} ({v})' for k,v in sorted(counts.items())))
    # Both signed and unsigned memory blocks have invertible M_b and N_b T.
    # lambda=t**(1/3)*y gives 3d nonzero y's per block; lambda=t*y gives
    # the remaining d. The eight d=4 or the two d=16 blocks both total 32.
    print('remembered signed and unsigned root slopes: 1/3 (96), 1 (32); identically zero (192)')


def main():
    c, holds, s6, j, contact = original_inputs()
    nxt = c['holds_'].__globals__['nxt']
    signs, blocks = signed_blocks(c)
    least_visits(signs)
    limiting_slopes()
    bare_memory = dense_walk(1., np.ones(5), True, identity)
    assert int(bare_memory.sum()) == 1280-64
    missing = [(x,p) for x in points for p in other]
    assert len(missing) == 64 and sum(x == 0 for x,p in missing) == 4
    # With the source's own Clifford signs, a rejected p,r,p displacement is
    # indeed the displacement of r. Its signed transport is minus gamma_r.
    for p in other:
        for x in range(16):
            y, e1 = nxt[x,p]
            z, e2 = nxt[y,0]
            last, e3 = nxt[z,p]
            direct, direct_sign = nxt[x,0]
            assert last == direct and abs(e1*e2*e3+direct_sign) < 1e-12
    print(f"S(k2)={s6:.15g}; j={j:.15g}; contact eigenvalues={np.linalg.eigvalsh(contact)}")
    worst = 0.
    for remembered in (False, True):
        g = contact if remembered else identity
        for t, turns in ((1., np.ones(5)), (exp(-holds[2]), np.ones(5)),
                         (exp(-2*holds[2]), np.exp(-np.array([0, holds[0], 0, 0, 0]))),
                         (exp(-holds[2]), np.exp(-np.array([holds[1], 0, holds[2], 0, 0])))):
            worst = max(worst, compare_full_determinants(t, turns, remembered, g))
            worst = max(worst, signed_check(t, turns, remembered, g, signs, blocks))
            direct = max(np.linalg.eigvals(dense_walk(t, turns, remembered, g)).real)
            assert abs(positive_joint(t, turns, remembered, g)-direct) < 2e-12
        eta = 3/(1+j) if remembered else 4
        for s in (0, holds[2], 2*holds[4]):
            native = c['kept_zero'](s,j) if remembered else c['hold_zero'](s)
            assert abs(positive_root(s, eta)[0]-native) < 3e-11
        for n in (1,2,3):
            rate, own, slope = positive_root(n*s6, eta)
            # Exact positive-root identity gives |E-S/3-log(4)+log(3 eta)/3|
            # <= (36z + eta**2*z**2/(3*eta)**(1/3) + 3*eta*z**3)/(9*eta)
            # at z=exp(-S/3), since (3*eta)**(1/3) <= q <= 4.
            assert abs(rate-n*s6/3-log(4)+log(3*eta)/3) < 3e-13
            print(f"{'remembered' if remembered else 'ordinary':10s} n={n}: "
                  f"log(4/lambda)={rate:.12f}; log(free_own/lambda)={own:.12f}; dE/dS={slope:.12f}")
    moving = np.exp(-np.array([0,holds[0],0,0,0]))
    two_held = positive_joint(exp(-2*holds[2]), moving, False, identity)
    assert abs(log(4/two_held) - c['pair_held_one_turns'](holds[2],holds[0])) < 3e-14
    print(f"Unsigned and signed full 80/320 determinants: largest phase/log residual {worst:.3g}")


if __name__ == '__main__':
    main()
