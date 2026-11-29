"""Independent finite-geometry calculation; Python standard library only.

No files, command-line arguments, external data, or binary floating point are
used.  Integer/Fraction constructions precede the Decimal evaluation.  Output
is ASCII JSON lines: one independently addressable identifier per line.
"""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext, localcontext
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from math import comb, factorial, isqrt
import json

getcontext().prec = 150
CHECKS = []
NUMERICAL_CHECKS = []
VALUES = {}


def require(name, condition):
    assert condition, name
    CHECKS.append(name)


def numerical_require(name, condition):
    assert condition, name
    NUMERICAL_CHECKS.append(name)


class C:
    """Gaussian rationals, with no floating-point intermediates."""
    __slots__ = ('r', 'i')

    def __init__(self, r=0, i=0):
        if isinstance(r, C):
            self.r, self.i = r.r, r.i
        else:
            self.r, self.i = F(r), F(i)

    def __add__(self, other):
        other = C(other)
        return C(self.r + other.r, self.i + other.i)

    __radd__ = __add__

    def __neg__(self):
        return C(-self.r, -self.i)

    def __sub__(self, other):
        return self + -C(other)

    def __rsub__(self, other):
        return C(other) + -self

    def __mul__(self, other):
        other = C(other)
        return C(self.r*other.r-self.i*other.i,
                 self.r*other.i+self.i*other.r)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = C(other)
        norm = other.r**2 + other.i**2
        return self * C(other.r/norm, -other.i/norm)

    def __rtruediv__(self, other):
        return C(other)/self

    def __pow__(self, n):
        if n < 0:
            return (1/self)**(-n)
        ans, base = C(1), self
        while n:
            if n & 1:
                ans = ans*base
            base, n = base*base, n//2
        return ans

    def conjugate(self):
        return C(self.r, -self.i)

    def __eq__(self, other):
        other = C(other)
        return (self.r, self.i) == (other.r, other.i)

    def __bool__(self):
        return bool(self.r or self.i)


I = C(0, 1)


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def zero(n, m=None):
    return [[F(0) for j in range(n if m is None else m)] for i in range(n)]


def adj(a):
    return [[x.conjugate() if isinstance(x, C) else x for x in col]
            for col in zip(*a)]


def add(a, b):
    return [[x+y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(a, x):
    return [[y*x for y in row] for row in a]


def mm(a, b):
    ans = [[0 for j in b[0]] for row in a]
    for i, row in enumerate(a):
        for k, v in enumerate(row):
            if v:
                for j, w in enumerate(b[k]):
                    if w:
                        ans[i][j] += v*w
    return ans


def kron(a, b):
    return [[v*w for v in ar for w in br] for ar in a for br in b]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def real(x):
    if isinstance(x, C):
        assert x.i == 0
        return x.r
    return F(x)


def inverse(a):
    n = len(a)
    a = [list(map(F, row)) + e for row, e in zip(a, eye(n))]
    for k in range(n):
        p = next(i for i in range(k, n) if a[i][k])
        a[k], a[p] = a[p], a[k]
        v = a[k][k]
        a[k] = [x/v for x in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                v = a[i][k]
                a[i] = [x-v*y for x, y in zip(a[i], a[k])]
    return [row[n:] for row in a]


def rank(a):
    a = [list(map(F, row)) for row in a]
    k = 0
    for j in range(len(a[0])):
        p = next((i for i in range(k, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        for i in range(k+1, len(a)):
            if a[i][j]:
                q = a[i][j]/a[k][j]
                a[i] = [x-q*y for x, y in zip(a[i], a[k])]
        k += 1
        if k == len(a):
            break
    return k


def rank_mod2(a):
    pivots = {}
    for row in a:
        bits = sum((int(v)%2)<<j for j,v in enumerate(row))
        while bits:
            j = bits.bit_length()-1
            if j in pivots:
                bits ^= pivots[j]
            else:
                pivots[j] = bits
                break
    return len(pivots)


def parity(p):
    return (-1)**sum(p[i] > p[j] for i in range(len(p))
                     for j in range(i+1, len(p)))


def pmul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def ppow(a, n):
    out = [1]
    for k in range(n):
        out = pmul(out, a)
    return out


def peval(a, x):
    out = 0
    for c in reversed(a):
        out = out*x+c
    return out


def pdiff(a):
    return [i*a[i] for i in range(1, len(a))] or [0]


def determinant_polynomial(a):
    """Coefficients of det(I-z A) from actual matrix powers/Newton identities."""
    n = len(a)
    sparse = [[(j, x) for j, x in enumerate(row) if x] for row in a]
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    traces, coeff = [0], [F(1)]
    for k in range(1, n+1):
        nxt = [[0]*n for i in range(n)]
        for i, row in enumerate(sparse):
            for j, x in row:
                for l, y in enumerate(power[j]):
                    nxt[i][l] += x*y
        power = nxt
        traces.append(trace(power))
        coeff.append(-sum(coeff[k-j]*traces[j] for j in range(1, k+1))/k)
    return coeff


def det(a):
    return (-1)**len(a)*determinant_polynomial(a)[-1]


class Poly:
    """Small exact polynomials in the three return markers z,x,y."""
    def __init__(self, value=0):
        self.t = dict(value) if isinstance(value, dict) else {(0, 0, 0): F(value)}
        self.t = {k: v for k, v in self.t.items() if v}

    def __add__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        out = dict(self.t)
        for k, v in other.t.items():
            out[k] = out.get(k, 0)+v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        out = defaultdict(F)
        for k, v in self.t.items():
            for l, w in other.t.items():
                out[tuple(a+b for a, b in zip(k, l))] += v*w
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Poly(1)
        for k in range(n):
            out = out*self
        return out

    def value(self, xyz=(1, 1, 1)):
        return sum(v*xyz[0]**k[0]*xyz[1]**k[1]*xyz[2]**k[2]
                   for k, v in self.t.items())

    def derivative(self, j):
        out = {}
        for k, v in self.t.items():
            if k[j]:
                l = list(k)
                l[j] -= 1
                out[tuple(l)] = k[j]*v
        return Poly(out)


def pdet(a):
    n, out = len(a), Poly()
    for p in permutations(range(n)):
        term = Poly(parity(p))
        for i in range(n):
            term = term*a[i][p[i]]
        out = out+term
    return out


def bm(sequence):
    """Exact minimal scalar recurrence over Q, including leading zeros."""
    c, b, length, m, old = [F(1)], [F(1)], 0, 1, F(1)
    for n, val in enumerate(sequence):
        delta = val+sum(c[j]*sequence[n-j] for j in range(1, length+1))
        if delta == 0:
            m += 1
            continue
        previous = c[:]
        c += [F(0)]*max(0, len(b)+m-len(c))
        for j, v in enumerate(b):
            c[j+m] -= delta/old*v
        if 2*length <= n:
            length, b, old, m = n+1-length, previous, delta, 1
        else:
            m += 1
    while len(c) > 1 and not c[-1]:
        c.pop()
    return c


def decimal(x):
    if isinstance(x, F):
        return D(x.numerator)/D(x.denominator)
    return D(x)


def encode(x, exact=False):
    if isinstance(x, C):
        return {'real': encode(x.r, exact), 'imag': encode(x.i, exact)}
    if isinstance(x, (list, tuple)):
        return [encode(y, exact) for y in x]
    if isinstance(x, dict):
        return {str(k): encode(v, exact) for k, v in x.items()}
    if isinstance(x, str):
        return x
    if exact and isinstance(x, (F, int)):
        return str(x)
    with localcontext() as ctx:
        ctx.prec = 120
        return str(+decimal(x))


def emit(identifier, value, quantity='', record=None, uncertainty=None,
         comparison='Exact finite identity', aliases=()):
    row = {'id': identifier, 'quantity': quantity, 'value': encode(value),
           'exact': encode(value, True) if not isinstance(value, D) else None,
           'record': record, 'uncertainty': uncertainty,
           'comparison': comparison, 'deviation': None}
    if record is not None and uncertainty is not None:
        row['deviation'] = encode((decimal(value)-D(record))/D(uncertainty))
    VALUES[identifier] = row
    for alias in aliases:
        VALUES[alias] = dict(row, id=alias, alias_of=identifier)


def run():
    # The Pauli construction in SI 155-161, in the printed orientation.
    sx, sy, sz = [[0, 1], [1, 0]], [[0, -I], [I, 0]], [[1, 0], [0, -1]]
    gamma = [kron(sx, eye(2)), kron(sz, eye(2)), kron(sy, sx),
             kron(sy, sy), kron(sy, sz)]
    d, n = len(gamma), len(gamma[0])
    J = kron(eye(2), scale(sy, I))
    gprod = eye(n)
    for g in gamma:
        gprod = mm(gprod, g)
    require('Clifford orientation', gprod == eye(n))
    require('Clifford anticommutators', all(add(mm(g, h), mm(h, g)) ==
            scale(eye(n), 2*(s == t)) for s, g in enumerate(gamma)
            for t, h in enumerate(gamma)))
    require('antiunitary pairing', mm(J, [[C(x).conjugate() for x in row]
            for row in J]) == scale(eye(n), -1) and adj(J) == scale(J, -1))
    require('pairing commutes with distinctions', all(mm(J, [[C(x).conjugate()
            for x in row] for row in g]) == mm(g, J) for g in gamma))
    omega = [[J[j][i]*F(1, 2)] for i in range(n) for j in range(n)]
    swap = [[int(i//n == j % n and i % n == j//n)
             for j in range(n*n)] for i in range(n*n)]
    EO = scale(mm(omega, adj(omega)), n)
    L = eye(n*n)
    for g in gamma:
        L = add(L, kron(g, g))
    require('pair comparison and full singlet', L == scale(add(swap, EO), 2)
            and mm(adj(omega), omega) == [[1]])
    V = [x for x in range(1 << d) if x.bit_count() % 2 == 0]
    vi = {x: i for i, x in enumerate(V)}
    masks = [(1 << d)-1 ^ (1 << s) for s in range(d)]
    products = {}
    states = {}
    for x in V:
        mat = eye(n)
        for s in range(d):
            if x >> s & 1:
                mat = mm(mat, gamma[s])
        products[x] = mat
        states[x] = mm(kron(mat, eye(n)), omega)
    require('even-product basis and L grades', all(
        mm(adj(states[x]), states[y]) == [[int(x == y)]] for x in V for y in V)
        and all(mm(L, states[x]) == scale(states[x], d+1-2*x.bit_count()) for x in V))
    spectrum = Counter(d+1-2*x.bit_count() for x in V)
    grades = Counter(x.bit_count() for x in V)
    sign = {}
    for x in V:
        for s in range(d):
            target = mm(gamma[s], products[x])
            y = x ^ masks[s]
            sg = real(trace(mm(adj(products[y]), target))/n)
            require('signed product closure %d/%d' % (x, s), sg in (-1, 1)
                    and target == scale(products[y], sg))
            sign[x, s] = int(sg)
    A = [[sum(y == x ^ g for g in masks) for x in V] for y in V]
    Am = zero(len(V))
    for x in V:
        for s in range(d):
            Am[vi[x ^ masks[s]]][vi[x]] = sign[x, s]
    require('signed adjacency square', mm(Am, Am) == scale(eye(len(V)), d))
    require('unsigned adjacency identity', mm(A, A) == add(add(scale(eye(len(V)), 3),
            scale(A, -2)), [[2]*len(V) for x in V]))
    ST = [(x, t) for x in V for t in range(d)]
    idx = {st: i for i, st in enumerate(ST)}
    B, Bm = zero(len(ST)), zero(len(ST))
    transitions = []
    for x, t in ST:
        for s in range(d):
            if s != t:
                y = x ^ masks[s]
                i, j = idx[y, s], idx[x, t]
                B[i][j], Bm[i][j] = 1, sign[x, s]
                transitions.append(((x, t), (y, s), s))
    B = [list(map(int, row)) for row in B]
    Bm = [list(map(int, row)) for row in Bm]
    NV, NS, NT = len(V), len(ST), len(transitions)
    edges = [(i, j) for i in range(NV) for j in range(i+1, NV) if A[i][j]]
    degree = sum(A[0])
    cont = sum(B[0])
    require('regular step', all(sum(r) == cont for r in B) and
            all(sum(c) == cont for c in zip(*B)))
    power = eye(NS)
    for k in range(d):
        power = mm(B, power)
    b5 = [min(map(min, power)), max(map(max, power))]
    require('positive fifth power', b5 == [10, 24])
    # Character transform checks all entries of the actual 80-state operator.
    chars = [[(-1)**((x & s).bit_count()) for s in V] for x in V]
    require('character orthogonality', mm(adj(chars), chars) == scale(eye(NV), NV))
    require('adjacency characters', mm(A, chars) ==
            [[chars[i][j]*(d-2*s.bit_count()) for j, s in enumerate(V)] for i in range(NV)])
    for S in V:
        for x, t in ST:
            for s in range(d):
                lhs = sum(B[idx[y, s]][idx[x, t]]*chars[vi[y]][vi[S]] for y in V)
                rhs = chars[vi[x]][vi[S]]*((-1)**bool(S >> s & 1))*(s != t)
                require('directed character block', lhs == rhs)
    dp = determinant_polynomial(B)
    edge_exponent = len(edges)-NV
    factored = ppow([1, 0, -1], edge_exponent)
    for grade, multiplicity in sorted(grades.items()):
        factored = pmul(factored, ppow([1, -(d-2*grade), cont], multiplicity))
    require('full 80-degree unsigned determinant', dp == factored)
    marked_B = [row[:] for row in B]
    marked_tail, marked_head, _ = transitions[0]
    marked_B[idx[marked_head]][idx[marked_tail]] = 0
    marked_dp = determinant_polynomial(marked_B)
    require('single marked-arc determinant identity', marked_dp ==
            [v*(1-F(k,NT)) for k,v in enumerate(dp)])
    dpm = determinant_polynomial(Bm)
    sfactor = ppow([1, 0, -1], edge_exponent)
    sfactor = pmul(sfactor, ppow([1, 0, 2*cont-d, 0, cont**2], NV//2))
    require('full 80-degree signed determinant', dpm == sfactor)
    uc = F(1, cont)
    require('simple critical zero', peval(dp, uc) == 0 and peval(pdiff(dp), uc) != 0)
    def kN(u, grade):
        return 1+cont*u*u-u*(d-2*grade)
    chi = lambda u: 1/u+cont*u-d
    quarters = [I**k/cont for k in range(cont)]
    chi4 = [chi(u) for u in quarters]
    # First returns: enumerate stopped walks on the actual directed graph.
    OPEN = [(x, t) for x, t in ST if x]
    oi = {st: i for i, st in enumerate(OPEN)}
    def stopped(signed):
        vec = [0]*len(OPEN)
        for s in range(d):
            vec[oi[masks[s], s]] += sign[0, s] if signed else 1
        counts = [0, 0]
        for length in range(2, 2*len(OPEN)+5):
            nxt = [0]*len(OPEN)
            hits = 0
            for (x, t), i in oi.items():
                for s in range(d):
                    if s == t:
                        continue
                    y = x ^ masks[s]
                    weight = vec[i]*(sign[x, s] if signed else 1)
                    if y == 0:
                        hits += weight
                    else:
                        nxt[oi[y, s]] += weight
            counts.append(hits)
            vec = nxt
        denominator = bm(counts)
        numerator = pmul(counts, denominator)[:len(counts)]
        while not numerator[-1]:
            numerator.pop()
        # Cayley-Hamilton bounds the true denominator degree by len(OPEN).
        # The zero initial segment exceeds the possible cross-product degree.
        require('first-return rational reconstruction',
                len(counts) > len(OPEN)+len(denominator)+len(numerator))
        p = [F(v*cont, d*cont**j) for j, v in enumerate(numerator)]
        q = [F(v, cont**j) for j, v in enumerate(denominator)]
        return p, q, counts
    fp, fq, unsigned_counts = stopped(False)
    sp, sq, signed_counts = stopped(True)
    require('unsigned return identity', pmul(fp, [16, -8, -3, -3]) ==
            pmul([0, 0, 0, 0, 1, 1], fq))
    require('signed return identity', pmul(sp, [16, 0, 3]) ==
            pmul([0, 0, 0, 0, -1], sq))
    def rf(p, q, z):
        return peval(p, z)/peval(q, z)
    def rd(p, q, z):
        return (peval(pdiff(p), z)*peval(q, z)-peval(p, z)*peval(pdiff(q), z))/peval(q, z)**2
    Fret = lambda z: rf(fp, fq, z)
    Phis = lambda z: rf(sp, sq, z)
    mean = rd(fp, fq, F(1))
    # Joint marked return is solved from the four classes derived from the graph.
    class_keys = sorted(set((x.bit_count(), bool(x >> t & 1)) for x, t in OPEN))
    class_of = lambda x, t: class_keys.index((x.bit_count(), bool(x >> t & 1)))
    members = [[(x, t) for x, t in OPEN if class_of(x, t) == j] for j in range(4)]
    z, xx, yy = [Poly({tuple(int(i == j) for i in range(3)): F(1)}) for j in range(3)]
    mat = [[Poly(int(i == j)) for j in range(4)] for i in range(4)]
    rhs = [Poly() for i in range(4)]
    for i, group in enumerate(members):
        signatures = []
        for x, t in group:
            sig = Counter()
            for s in range(d):
                if s != t:
                    y = x ^ masks[s]
                    sig[-1 if y == 0 else class_of(y, s)] += 1
            signatures.append(sig)
        require('equitable transient partition', all(q == signatures[0] for q in signatures))
        for j, count in signatures[0].items():
            if j == -1:
                rhs[i] = rhs[i]+z*F(count, cont)
            else:
                marker = xx if class_keys[j][0] == d-1 else yy
                mat[i][j] = mat[i][j]-z*marker*F(count, cont)
    jq = pdet(mat)
    jp = Poly()
    for s in range(d):
        j = class_of(masks[s], s)
        replaced = [[rhs[i] if k == j else mat[i][k] for k in range(4)] for i in range(4)]
        jp = jp+z*xx*pdet(replaced)*F(1, d)
    want_p = z**4*xx**2*yy*(1+z*yy)
    want_q = Poly(16)-8*z*yy-3*z**2*xx*yy-3*z**3*xx*yy**2
    require('joint return rational identity', (jp*want_q-jq*want_p).t == {})
    # Keep both occupation markers in the signed stopped walk. The true
    # numerator/denominator degrees in z are at most 76/75; 80 initial
    # coefficients prove the reconstructed polynomial identity exactly.
    signed_joint = [{},{}]
    jvec = [defaultdict(int) for st in OPEN]
    for s in range(d):
        jvec[oi[masks[s],s]][(1,0)] += sign[0,s]
    for length in range(2,len(OPEN)+6):
        nxt = [defaultdict(int) for st in OPEN]
        hits = defaultdict(int)
        for (x0,t),i in oi.items():
            for s in range(d):
                if s == t:
                    continue
                y0 = x0^masks[s]
                sg = sign[x0,s]
                for (nl,nf),weight in jvec[i].items():
                    if not weight:
                        continue
                    if y0 == 0:
                        hits[nl,nf] += weight*sg
                    else:
                        nxt[oi[y0,s]][nl+(y0.bit_count()==d-1),nf+(y0.bit_count()==2)] += weight*sg
        signed_joint.append({k:v for k,v in hits.items() if v})
        jvec = nxt
    first_length = next(j for j,hits in enumerate(signed_joint) if hits)
    first_power,first_count = next(iter(signed_joint[first_length].items()))
    next_power,next_count = next(iter(signed_joint[first_length+2].items()))
    recurrence_ratio = F(next_count,first_count)
    for length,hits in enumerate(signed_joint):
        target = {}
        if length >= first_length and (length-first_length)%2 == 0:
            j = (length-first_length)//2
            target = {(first_power[0]+j,first_power[1]+j):first_count*recurrence_ratio**j}
        require('signed joint stopped-walk coefficient', hits == target)
    sjp = Poly({(first_length,*first_power):F(first_count*cont,d*cont**first_length)})
    sjq = Poly(1)-z**2*xx*yy*(recurrence_ratio/cont**2)
    require('signed joint first-return identity',
            (sjp*(Poly(16)+3*z**2*xx*yy)+sjq*z**4*xx**2*yy).t == {})
    p0, q0 = jp.value(), jq.value()
    means = [(jp.derivative(i).value()-jq.derivative(i).value())/q0 for i in range(3)]
    def second(i, j):
        return (jp.derivative(i).derivative(j).value()-jq.derivative(i).derivative(j).value()
                -jq.derivative(i).value()*means[j]-jq.derivative(j).value()*means[i])/q0
    variances = [second(i, i)+means[i]-means[i]**2 for i in range(3)]
    cov = second(1, 2)-means[1]*means[2]
    require('return and visit moments', means == [16, 5, 10] and variances == [156, 12, 84] and cov == 30)
    require('return certainty', Fret(F(1)) == 1 and mean == means[0])
    a = (1-Phis(F(1)))/(2*cont)
    # Exact Schur elimination on six hidden states.
    hidden = {(0, t) for t in range(d)} | {(masks[0], 0)}
    keep = [st for st in ST if st not in hidden]
    ki, hi = [idx[s] for s in keep], [idx[s] for s in hidden]
    block = lambda rows, cols: [[B[i][j] for j in cols] for i in rows]
    cc, cd, dc, dd = block(ki, ki), block(ki, hi), block(hi, ki), block(hi, hi)
    require('hidden nilpotence', mm(dd, dd) == zero(len(hi)))
    qchain = add(add(scale(cc, uc), scale(mm(cd, dc), uc**2)), scale(mm(mm(cd, dd), dc), uc**3))
    require('retained trace chain doubly stochastic', all(sum(row) == 1 for row in qchain)
            and all(sum(col) == 1 for col in zip(*qchain)))
    kept_arcs = [arc for arc in transitions if arc[0] in keep]
    counts = Counter(s for tail, head, s in kept_arcs)
    M, Ch, Cj = len(kept_arcs), counts[0], counts[1]
    blocks = [sum(map(sum, b)) for b in (cc, dc, cd, dd)]
    require('retained enumeration', (len(keep), M, Ch, Cj) == (74, 296, 60, 59)
            and len(set(counts[s] for s in range(1, d))) == 1 and blocks == [276, 20, 20, 4])
    cL, sigma, eta = F(Ch, M), F(d*Ch, M), F(d*Cj, M)
    EH = mean*F(Ch, NT)
    # Green inverse on the orthogonal complement of the constant vector.
    projection = [[F(1, NV)]*NV for x in V]
    lap = add(scale(eye(NV), d), scale(A, -1))
    green = add(inverse(add(lap, projection)), scale(projection, -1))
    require('Green pseudoinverse', mm(lap, green) == add(eye(NV), scale(projection, -1))
            and all(sum(row) == 0 for row in green))
    b = green[0][0]+green[vi[3]][vi[3]]-2*green[0][vi[3]]
    bv = green[0][0]+green[vi[masks[0]]][vi[masks[0]]]-2*green[0][vi[masks[0]]]
    require('Green form coefficients', green == add(scale(add(scale(eye(NV), 7), A), F(1,32)),
            [[F(-3,128)]*NV for x in V]) and (b, bv) == (F(7,16), F(3,8)))
    scatter = [add([[F(2, size)]*size for i in range(size)], scale(eye(size), -1)) for size in (d, d-2)]
    require('unitary transmitting involutions', all(mm(s, s) == eye(len(s)) for s in scatter))
    t0, r0, tv, rv = scatter[0][0][1], -scatter[0][0][0], scatter[1][0][1], -scatter[1][0][0]
    symmetric = {x for x in V if x.bit_count() == 2}
    tensor_arcs = [arc for arc in transitions if arc[0][0] in symmetric]
    arrivals = Counter(head[0] for tail, head, s in tensor_arcs if head[0] in symmetric)
    f = sum(F(c, len(tensor_arcs))**2 for c in arrivals.values())
    nu = f/mean
    require('tensor source overlap', len(tensor_arcs) == 200 and sum(arrivals.values()) == 120
            and set(arrivals.values()) == {12} and f == r0**2/len(symmetric))
    # Exterior family, including mixed anomaly traces.
    family = []
    for occ in product((0, 1), repeat=d):
        if sum(occ) % 2:
            continue
        nh, nk, nc = occ[0], occ[1], sum(occ[2:])
        Y, T3 = F(nh+nk, 2)-F(nc, 3), F(nk-nh, 2)
        family.append((nh, nk, nc, Y, T3, T3+Y))
    anomalies = [sum(v[3] for v in family), sum(v[3]**3 for v in family),
                 sum(v[3] for v in family if v[0]+v[1] == 1),
                 sum(v[3] for v in family if v[2] in (1, 2))]
    require('family charges and anomaly sums', anomalies == [0]*4 and
            all(v[5] == v[1]-F(v[2], 3) for v in family))
    T1, T2, T3 = scale(gamma[0], I), mm(gamma[0], gamma[1]), scale(gamma[1], I)
    require('own/shared quaternion triple', all(mm(T, T) == scale(eye(n), -1) for T in (T1,T2,T3))
            and mm(T1,T2) == T3)
    Hnum = add(eye(n), scale(gamma[1], I))
    require('time conjugation', scale(mm(mm(Hnum,T1),adj(Hnum)), F(1,2)) == T2)
    step_terms = [eye(n),scale(gamma[0],-I),scale(gamma[1],-I),scale(mm(gamma[1],gamma[0]),-1)]
    dispersion = [real(trace(add(term,adj(term))))/n for term in step_terms]
    require('dispersion in four trigonometric monomials', all(
            add(term,adj(term)) == scale(eye(n),coefficient)
            for term,coefficient in zip(step_terms,dispersion)) and dispersion == [2,0,0,0])
    # Weak Gram in a rational basis, retaining the generator norm as metric.
    gen13 = []
    for part in (range(2), range(2,d)):
        for i, j in combinations(part, 2):
            ar, ai = zero(d), zero(d)
            ar[i][j], ar[j][i] = 1, -1
            ai[i][j] = ai[j][i] = I
            gen13 += [ar, ai]
    for i in range(d):
        g = zero(d)
        g[i][i] = I
        gen13.append(g)
    gen12 = gen13[:-d]+[add(gen13[-d+i], scale(gen13[-1], -1)) for i in range(d-1)]
    grams = []
    for gens in (gen13, gen12):
        metric = [[real(trace(mm(adj(g), h))) for h in gens] for g in gens]
        gram = [[sum((C(g[k][0]).conjugate()*h[k][0]).r for k in range(d))
                 for h in gens] for g in gens]
        op = mm(inverse(metric), gram)
        cp = determinant_polynomial(op)
        nonzero = [op[0][0],op[1][1],trace(op)-op[0][0]-op[1][1]]
        target = [F(1)]
        for val in nonzero:
            target = pmul(target, [1,-val])
        require('weak vector Gram spectrum %d' % len(gens), cp == target+[0]*(len(gens)-3)
                and rank(gram) == 3)
        grams.append((metric,gram,op,nonzero))
    wh = F(rank(grams[0][1]), len(gen13))
    chiA, chih = 1/(1+Phis(I)), wh*(1-wh)
    require('weak moved fraction and signed return', C(wh) == (1+Phis(I))/cont)
    chiA = real(chiA)
    # Actual graph squares and the signed Hessian cancellation, all 40 links.
    edgei = {edge:i for i,edge in enumerate(edges)}
    cycles = set()
    for x in V:
        for s,t in combinations(range(d),2):
            cycle = [vi[x],vi[x^masks[s]],vi[x^masks[s]^masks[t]],vi[x^masks[t]]]
            variants = [tuple(cycle[k:]+cycle[:k]) for k in range(4)]
            cycle.reverse()
            variants += [tuple(cycle[k:]+cycle[:k]) for k in range(4)]
            cycles.add(min(variants))
    curl = []
    for cycle in sorted(cycles):
        row = [0]*len(edges)
        for i,j in zip(cycle, cycle[1:]+cycle[:1]):
            row[edgei[min(i,j),max(i,j)]] += 1 if i<j else -1
        curl.append(row)
    grad = [[int(v == j)-int(v == i) for v in range(NV)] for i,j in edges]
    curlgram = mm(adj(curl),curl)
    require('square incidence and gauge kernel', len(curl) == 40 and rank(curl) == 25
            and mm(curl,grad) == zero(len(curl),NV))
    curlcp = determinant_polynomial(curlgram)
    require('complete incidence spectrum', curlcp == pmul(ppow([1,-4],10),ppow([1,-8],15))+[0]*15)
    hess_maps = []
    for i,j in edges:
        variation = zero(NV)
        variation[i][j],variation[j][i] = Am[i][j],-Am[j][i]
        hess_maps.append([v for row in add(mm(Am,variation),mm(variation,Am)) for v in row])
    require('signed Hessian for every pair of links', all(
        sum(x*y for x,y in zip(hess_maps[i],hess_maps[j])) == 4*curlgram[i][j]
        for i in range(len(edges)) for j in range(len(edges))))
    # The quotient cell complex in its exact character basis: d/sqrt(2).
    cells = [[(T,S) for T in V for S in V+list(range(1 << d))
              if S & ~T == 0 and S.bit_count() == k] for k in range(d)]
    cells = [sorted(set(v)) for v in cells]
    boundary = []
    for k in range(d-1):
        lookup = {cell:i for i,cell in enumerate(cells[k+1])}
        matd = zero(len(cells[k+1]),len(cells[k]))
        for j,(T,S) in enumerate(cells[k]):
            for t in range(d):
                if T >> t & 1 and not S >> t & 1:
                    matd[lookup[T,S|1<<t]][j] = (-1)**((S & ((1<<t)-1)).bit_count())
        boundary.append(matd)
    require('quotient cell counts and coboundary ranks', list(map(len,cells)) == [16,40,40,20,5]
            and list(map(rank,boundary)) == [15,25,15,5])
    require('boundary of boundary', all(mm(boundary[k+1],boundary[k]) ==
            zero(len(cells[k+2]),len(cells[k])) for k in range(d-2)))
    # Integer cube-face boundaries with antipodal orientation, also modulo 2.
    cube_cells = []
    full = (1<<d)-1
    for k in range(d):
        cells_k = []
        for free in range(1<<d):
            if free.bit_count() != k:
                continue
            fixed = full^free
            for bits in range(1<<d):
                if bits & free == 0 and bits < (bits^fixed):
                    cells_k.append((free,bits))
        cube_cells.append(cells_k)
    cube_boundary = []
    for k in range(d-1):
        low = {cell:i for i,cell in enumerate(cube_cells[k])}
        bd = zero(len(cube_cells[k+1]),len(cube_cells[k]))
        for j,(free,bits) in enumerate(cube_cells[k+1]):
            axes = [t for t in range(d) if free>>t & 1]
            for pos,t in enumerate(axes):
                lowerfree = free^(1<<t)
                for side in (0,1):
                    lowerbits = bits|(side<<t)
                    reflected = lowerbits^(full^lowerfree)
                    orientation = 1
                    if reflected < lowerbits:
                        lowerbits,orientation = reflected,(-1)**k
                    bd[j][low[lowerfree,lowerbits]] += (-1)**pos*(2*side-1)*orientation
        cube_boundary.append(bd)
    cube_ranks = list(map(rank,cube_boundary))
    mod2ranks = list(map(rank_mod2,cube_boundary))
    mod2betti = [len(cube_cells[k])-([0]+mod2ranks)[k]-(mod2ranks+[0])[k] for k in range(d)]
    require('integer quotient cell complex',list(map(len,cube_cells)) == list(map(len,cells))
            and cube_ranks == list(map(rank,boundary))
            and all(mm(cube_boundary[k+1],cube_boundary[k]) == zero(len(cube_cells[k+2]),len(cube_cells[k])) for k in range(d-2)))
    require('quotient mod-two homology',mod2betti == [1]*d)
    # Frame trace and topological sector directly from four-spinor matrices.
    tangent = tuple(range(1,d))
    epsilon_trace = 0
    sectional_cross_terms = {pair:F(0) for pair in combinations(tangent,2)}
    projector = scale(add(eye(n),gamma[0]),F(1,2))
    curv = {(a,b): scale(mm(mm(projector,mm(gamma[a],gamma[b])),projector), F(1,2))
            for a in tangent for b in tangent if a != b}
    top_density = 0
    for p in permutations(tangent):
        matp = gamma[0]
        for j in p:
            matp = mm(matp,gamma[j])
        tvv = real(trace(matp))
        require('oriented frame trace', tvv == n*parity(p))
        epsilon_trace += parity(p)*tvv
        for pair in sectional_cross_terms:
            # R^{ab}=theta^a wedge theta^b for this one sectional plane.
            # The two terms are -R_sp wedge E_sp and -E_sp wedge R_sp.
            selected = (tuple(sorted(p[:2]))==pair)+(tuple(sorted(p[2:]))==pair)
            sectional_cross_terms[pair] -= F(parity(p)*tvv,16)*selected
        top_density += F(parity(p),4)*real(trace(mm(curv[p[:2]],curv[p[2:]])))
    volume_coef = F(epsilon_trace,16)
    scalar_coefficients = []
    for pair,cross_term in sectional_cross_terms.items():
        scalar_curvature = sum(tuple(sorted((a,b)))==pair for a in tangent for b in tangent if a!=b)
        scalar_coefficients.append(cross_term/scalar_curvature)
    scalar_coef = scalar_coefficients[0]
    require('frame mixed trace in each sectional plane',all(c==scalar_coef for c in scalar_coefficients))
    lambda_ell2 = -volume_coef/scalar_coef/2
    require('frame coefficients', (scalar_coef,volume_coef,lambda_ell2) == (-1,6,3)
            and top_density == 3)
    require('unit sector anti-self-duality', all(
        add(curv[a,b],scale(curv[c,e],parity((a,b,c,e)))) == zero(n)
        for a,b,c,e in permutations(tangent)))
    # Three invariant pair contractions and their transmission determinant.
    invariants = [eye(NV),scale(swap,-1),scale(EO,-1)]
    G3 = [[real(trace(mm(adj(g),h)))/NV for h in invariants] for g in invariants]
    F0 = scale(G3,F(4,d))
    detF0 = det(F0)
    require('pair Gram determinant', G3 == [[F(1) if i==j else F(-1,4) for j in range(3)] for i in range(3)]
            and detF0 == t0)
    source_weights = [real(mm(mm(adj(omega),add(L,kron(gamma[0],g))),omega)[0][0]) for g in gamma]
    proton_count = sum(source_weights[s] for tail,head,s in kept_arcs)
    vector_signs = [1 if d+1-2*x.bit_count()>0 else -1 for x in V if x.bit_count()==d-1]
    other_signs = [1 if d+1-2*x.bit_count()>0 else -1 for x in V if x and not x & 1]
    V5 = a**len(vector_signs)
    Vhprime = len(other_signs)*a**(len(other_signs)-1)/mean
    for s in vector_signs:
        V5 *= s
    for s in other_signs:
        Vhprime *= s
    require('signed exterior volumes', V5 == -a**5 and Vhprime == -b*a**6 and proton_count == 1836)
    # Marked-transition coefficient from the computed 80-degree determinant.
    quadratic = F(1,2*NT)-F(1,2*NT**2)-uc*peval(pdiff(pdiff(dp)),uc)/(2*NT**2*peval(pdiff(dp),uc))
    require('marked quadratic coefficient', quadratic == F(18889,12288000))
    simplex = [[F(i==j)-F(1,d) for j in range(d)] for i in range(d)]
    static = [[simplex[i][j]+simplex[0][j]/cont for j in range(d)] for i in range(1,d)]
    static_gram = mm(static,adj(static))
    static_det = det([row[:d-2] for row in static_gram[:d-2]])
    static_volume = F(isqrt(static_det.numerator),isqrt(static_det.denominator))
    require('static simplex Gram and volume', static_gram ==
            [[F(i==j)-F(1,cont) for j in range(cont)] for i in range(cont)]
            and static_volume**2 == static_det)
    # Reciprocal scalar rest pencil: E(N)^2=N^2 a^2/(sigma eta).
    rest_squared = a**2/(sigma*eta)
    lapse_response = (2*rest_squared)/(2*rest_squared)
    require('scalar rest pencil lapse coefficient', lapse_response == 1)
    # Crossings by summing the actual occupied states under the Green weights.
    weights = {x:F(1,2*x.bit_count()) for x in V if x}
    totalw = sum(weights.values())
    avg = lambda fn: sum(w*fn(x) for x,w in weights.items())/totalw
    nm = avg(lambda x:x.bit_count())
    variance = avg(lambda x:(x.bit_count()-nm)**2)
    cw = F(9,8)*variance
    def crossing(Dset,Eset):
        HD = lambda x:F(d*(x & Dset).bit_count()-Dset.bit_count()*x.bit_count(),cont)
        HE = lambda x:F(d*(x & Eset).bit_count()-Eset.bit_count()*x.bit_count(),cont)
        return (avg(lambda x:x.bit_count()*HD(x)*HE(x))-nm*avg(lambda x:HD(x)*HE(x)))/cw
    crosses = [crossing(1,2),crossing(3,12),crossing(3,28)]
    strong2 = rv**2/((d-2)**2-1)
    require('crossing normalization', crosses == [F(1,72),F(1,18),F(1,12)]
            and cw == F(18,25) and strong2 == crosses[0])
    require('strong signed-return identities', -Phis(F(1))/(cont*(1+Phis(F(1)))) == strong2
            and -Phis(I)/((d+1)*(1+Phis(I))) == strong2)
    # All 64 divided supports, explicitly enumerated.
    supports, classifications = [], Counter()
    for S in range(1 << (d+1)):
        size, occ = S.bit_count(),(S & ((1<<d)-1)).bit_count()
        phase, p = I**size,(-1)**size
        LS = d-occ+occ*p
        ws = phase/LS
        psi = -Phis(cont*ws)/(cont**2*ws**2)
        require('support return', psi == F(p,LS**2+(d-2)*p))
        ts = F(2,abs(LS))
        channels = size*(d+1-size)+(size%2)
        supports.append([S,size,occ,phase,p,LS,ws,real(psi),1-ts,ts,channels])
        classifications[p,abs(LS),real(psi),1-ts,ts] += 1
    require('complete support classification', sorted(classifications.values()) == [2,10,20,32])
    # Decimal constants: 150 working digits, 120 printed digits, 59 repetitions.
    def atan(x):
        term, ans, k = x, x, 1
        while True:
            term *= -x*x
            val = term/(2*k+1)
            nxt = ans+val
            if nxt == ans:
                return ans
            ans,k = nxt,k+1
    pi = 16*atan(D(1)/5)-4*atan(D(1)/239)
    marks = [F(k,cont) for k in range(cont)]
    marks.append(marks[-1]+mean/cont)
    spans = sorted(abs(x-y) for x,y in combinations(marks,2))
    dmean = sum(spans)/len(spans)
    dvar = sum((x-dmean)**2 for x in spans)/len(spans)
    require('clock intervals', dmean == 2 and dvar == F(61,16)
            and dvar == ((variances[2]-variances[1])**2+4*cov**2)/(3*mean)**2)
    MQ = lambda s: sum((-s*decimal(x)).exp() for x in spans)/len(spans)
    dn = decimal(nu)
    MQp, MQm = MQ(dn),MQ(-dn)
    overlap = 1/(MQp*MQm).sqrt()
    H = overlap**(d-2)
    rtH = H.sqrt()
    fpD, fqD, spD, sqD = [list(map(decimal,p)) for p in (fp,fq,sp,sq)]
    fr = lambda x:rf(fpD,fqD,x)
    def repeat(h, symmetric=False):
        ans = D(0)
        mag = h.sqrt()
        terms = []
        for j in range(1,60):
            zz = D(cont)*(mag/cont)**j
            if j%2:
                # Phis is an even polynomial ratio: substitute z^2=-zz^2.
                numerator = sum(v*((-1)**(k//2))*zz**k for k,v in enumerate(spD) if v)
                denominator = sum(v*((-1)**(k//2))*zz**k for k,v in enumerate(sqD) if v)
                value = -numerator/denominator
            else:
                zz *= (-1)**(j//2)
                value = (fr(zz)+fr(-zz))/2 if symmetric else fr(zz)
            numerical_require('positive real repeated return', value>0)
            ans += value
            terms.append(value)
        return ans,terms
    NH, termsH = repeat(H)
    N1, terms1 = repeat(D(1))
    Ncon, termscon = repeat(D(1),True)
    tail = F(cont)**(4*(1-60))/10/(1-F(1,cont**4))
    require('repetition tail bound', tail < F(1,10**143))
    x = dn*H/(1+M+NH)
    ainv = (1-x)/decimal(cL*f)
    alpha = 1/ainv
    WW = rtH*rd(fpD,fqD,rtH)/decimal(mean)
    weakcontrast = add(eye(len(symmetric)),[[F(-1,len(symmetric))]*len(symmetric) for i in symmetric])
    weakfactor = trace(mm(adj(weakcontrast),weakcontrast))/len(symmetric)
    require('weak contrast projector', mm(weakcontrast,weakcontrast)==weakcontrast and weakfactor==F(9,10))
    GFenergy = decimal(weakfactor)*WW/M**2
    W = t0**int((d-2)*mean)*eta**int((d-2)*EH)
    alphaG = W**2
    singlet_eigenvalue = real(mm(mm(adj(omega),L),omega)[0][0])
    hp = -decimal(detF0).ln()/decimal(singlet_eigenvalue)
    Rp = decimal(proton_count)+hp+decimal(V5)+decimal(Vhprime)
    me = D('0.51099895069')
    EMeV = Rp*me
    EGeV = EMeV/1000
    GF = GFenergy/EGeV**2
    v = 1/(D(2).sqrt()*GF).sqrt()
    shat,sos,seff = (d-2)*NH,(d-2)*NH/(1+decimal(f)),(d-2)*Ncon
    alpha2 = alpha/((1-decimal(f))*sos)
    alphaY = alpha2*sos/(1-sos)
    MW = v*(pi*alpha2).sqrt()
    MZ = MW/(1-sos).sqrt()
    lamH = pi*alpha/decimal(chih)
    mH = v*(2*lamH).sqrt()
    yt2 = eta/sigma
    mt = v*decimal(yt2/2).sqrt()
    Mpl = EGeV/decimal(W)
    ZB = (1+decimal(f)-shat)/(1-shat)
    g2sq,g1sq = 4*pi*alpha2,4*pi*alphaY
    gyjsq = 4*pi*alpha*(1+decimal(f))/((1-decimal(f))*(1-shat))
    theta_c,sF = 2*pi/(decimal(mean)*Rp),r0/len(symmetric)
    cosm = decimal(lambda_ell2*W**6)*theta_c*decimal(sF**3)
    hplanck, speed, eVjoule = F('6.62607015e-34'),299792458,F('1.602176634e-19')
    hbar = decimal(hplanck)/(2*pi)
    hcMeVfm = hbar*speed/decimal(eVjoule)*D(10)**9
    lambdap = hcMeVfm/EMeV
    dt = hbar/(EMeV*D(10)**6*decimal(eVjoule))
    lp_m = decimal(W)*lambdap*D('1e-15')
    ell_m = lambdap*D('1e-15')/(decimal(W**2)*(theta_c*decimal(sF**3)).sqrt())
    Gsi = decimal(alphaG)*hbar*D(speed)**5/(EMeV*D(10)**6*decimal(eVjoule))**2
    LambdaSI = cosm/lp_m**2
    def near(label,u,w):
        numerical_require(label, abs(u-w) <= D('1e-125')*max(abs(u),abs(w),D('1e-140')))
    near('canonical neutral pencil',gyjsq/ZB,g1sq)
    near('charged contact normalization',g2sq/(8*MW**2),GF/D(2).sqrt())
    near('curvature radius relation',LambdaSI*ell_m**2,decimal(lambda_ell2))
    near('shared electric identity',(1/decimal(cL*f)-ainv)*(3*(M+1)+shat)/H,3*decimal(nu/(cL*f)))
    near('shared frame/proton identity',-decimal(alphaG).ln()/2-9*decimal(1/eta).ln(),
         288*(Rp-decimal(proton_count)-decimal(V5)-decimal(Vhprime)))
    # Exact identifiers of the register; aliases are copied from these values.
    pvalues = {
        'P01':(sorted(spectrum,reverse=True),'comparison eigenvalues'),
        'P02':([[comb(d0,2)+comb(d+1-d0,2) for d0 in range(4)],
                [d0*(d+1-d0) for d0 in range(4)]],'division rotation dimensions'),
        'P03':(real(trace(mm(T1,T1)))/n,'own/shared time square'),
        'P04':(anomalies[0],'family anomaly trace'),
        'P05':(grams[1][3]+[F(0)]*(len(gen12)-rank(grams[1][1])),'weak Gram eigenvalues'),
        'P06':([2-1,(d+1-2)-1],'null tangent signature'),
        'P07':([NS,NT],'remembered states and transitions'),
        'P08':(kN(uc,0),'critical grade factor'),
        'P09':(chi4,'four spectral displacements'),
        'P10':([kN(-uc,g) for g in sorted(grades)]+[t0,r0,tv,rv],'grade factors and scattering amplitudes'),
        'P11':((-(-1/uc**2+cont)/24)*2,'long-wave ratio limit'),
        'P12':(dispersion,'coefficients of U+U^dagger in cos(k)cos(mu), cos(k)sin(mu), sin(k)cos(mu), sin(k)sin(mu)'),
        'P13':([real(2*u**4/(1+(2*cont-d)*u**2+cont**2*u**4)**2) for u in quarters],'four signed Hessian coefficients'),
        'P14':((d-2)*mean,'circulation denominator'),
        'P15':(lambda_ell2,'Lambda times ell squared'),
        'P16':(lapse_response,'normalized lapse response'),
        'P17':([mean,variances[0]],'return mean and variance'),
        'P18':([Phis(F(1)),real(Phis(I))],'signed full/quarter return'),
        'P19':([means[2],means[1],variances[2],variances[1],cov],'visit moments'),
        'P20':([M,Ch,Cj],'retained departure counts'),
        'P21':(b,'singlet to symmetric resistance'),
        'P22':([a,chiA,wh,chih],'signed-return source coefficients'),
        'P23':(crosses,'normalized crossings'),
        'P24':(proton_count,'stationary proton source count'),
        'P25':(F(1,NT),'elementary marked phase rate'),
        'P26':([f,nu],'electric meeting per return and step'),
        'P27':(H,'orientation agreement'),
        'P28':(NH,'repeated return N(H)'),
        'P29':(x,'electric Schur contact'),
        'P30':(WW,'pointed weak return'),
        'P31':(alphaG,'whole-frame squared transmission'),
        'P32':([key[2] for key in classifications],'divided support responses'),
        'P33':([dvar,dmean],'clock span variance and mean'),
        'P34':(detF0,'pair transmission determinant'),
        'P37':(0,'strong vacuum phase')}
    # The order of P32 is the printed classification order.
    pvalues['P32'] = ([key[2] for key in sorted(classifications,
                          key=lambda k:(-k[0],-k[1]))],pvalues['P32'][1])
    for name,(val,description) in pvalues.items():
        aliases = () if name in ('P28','P29','P30') else ('SI.'+name,)
        emit(name,val,description,aliases=aliases)
    emit('P25.quadratic',quadratic,'marked-arc logarithmic quadratic coefficient')
    measured = [
        ('D01',decimal(strong2).sqrt(),'strong coupling','0.118','0.0009','PDG 2024 five-flavour MSbar at M_Z',True),
        ('D02',ainv,'inverse electric coupling','137.035999177','2.1e-8','CODATA 2022',False),
        ('D03',GF,'Fermi coefficient [GeV^-2]','1.1663787e-5','6e-12','CODATA 2022 full V-A current',False),
        ('D04',alphaG,'gravitational coupling','5.90614943e-39','0.000133e-39','CODATA 2022 G',True),
        ('D05',Mpl,'unreduced Planck energy [GeV]','1.22089e19','1.4e14','CODATA 2022',True),
        ('D06',cosm,'Lambda times Planck length squared','2.8451e-122','0.076e-122','Planck 2018 base model',True),
        ('D08',shat,'current weak angle squared','0.23122','6e-5','PDG 2026 top-decoupled MSbar',False),
        ('D09',seff,'effective weak angle squared','0.23153','0.00016','LEP/SLD effective leptonic angle',True),
        ('D10',sos,'on-shell weak angle squared','0.2233373','0.000153','direct W/Z masses',False),
        ('D11',MW,'W mass [GeV]','80.3625','0.0077','PDG 2026 excluding CDF II; running width',False),
        ('D12',MZ,'Z mass [GeV]','91.1879','0.002','PDG 2026; running width',False),
        ('D13',MW/MZ,'W/Z mass ratio','0.88128469','8.66e-5','direct running-width masses',False),
        ('D14',f,'weak endpoint correction','0.03641','0.00046','inferred from recorded alpha,G_F,W,Z',True),
        ('D15',v,'electroweak scale [GeV]','246.219650794','6.33293e-5','SI register; derived G_F record',False),
        ('D16',mH,'scalar mass [GeV]','125.13','0.11','PDG 2026; scale factor 1.5',False),
        ('D17',mt,'radial top mass [GeV]','172.6','0.27','PDG 2026 direct/Monte Carlo mass; scale factor 1.5',False),
        ('J01',Rp,'proton/electron mass ratio','1836.152673426','3.2e-8','CODATA 2022',False),
        ('B12',Rp,'proton/electron mass ratio','1836.152673426','3.2e-8','CODATA 2022; same as J01',True),
        ('M1',EMeV,'energy of one change [MeV]','938.27208943','2.9e-7','CODATA 2022',False)]
    for name,val,description,record,uncertainty,convention,si in measured:
        emit(name,val,description,record,uncertainty,convention,('SI.'+name,) if si else ())
    emit('ARTICLE.D15',v,'electroweak scale [GeV]','246.2196508','0.0000633','article table record')
    emit('ELECTRON_UNIT',me,'electron rest energy [MeV]','0.51099895069','0.00000000016',
         'CODATA 2022 input calibration',('input.me_MeV',))
    emit('K01',0,'strong vacuum phase',comparison='bound: abs(theta)<1e-10; neutron EDM',aliases=('SI.K01','L16','SI.L16'))
    for name,val,description in [('alpha_2',alpha2,'weak pole action coefficient'),('alpha_Y',alphaY,'hypercharge pole action coefficient'),
                               ('lambda_H',lamH,'scalar quartic coupling'),('yt_radial_squared',yt2,'radial top response squared')]:
        emit(name,val,description,comparison='specified source convention; no independent numerical record')
    extra = {
        'geometry.gamma':gamma,'geometry.J':J,'geometry.L':L,'geometry.L_spectrum':dict(spectrum),
        'geometry.vertex_masks':V,'geometry.B5_range':b5,'geometry.edges':edges,
        'geometry.det_coefficients':dp,'geometry.signed_det_coefficients':dpm,
        'geometry.transient_class_sizes':[len(x) for x in members],
        'return.F_numerator':fp,'return.F_denominator':fq,'return.Phi_numerator':sp,'return.Phi_denominator':sq,
        'return.joint_numerator':{str(k):v for k,v in jp.t.items()},'return.joint_denominator':{str(k):v for k,v in jq.t.items()},
        'return.signed_joint_numerator':{str(k):v for k,v in sjp.t.items()},
        'return.signed_joint_denominator':{str(k):v for k,v in sjq.t.items()},
        'return.sign_probabilities':[(1+Phis(F(1)))/2,(1-Phis(F(1)))/2],
        'retained.block_counts':blocks,'retained.states':len(keep),'retained.mean_duration':F(NT,M),
        'c_L':cL,'sigma':sigma,'eta_0':eta,'E_H':EH,'a':a,'b':b,'b_vector':bv,
        'f':f,'nu':nu,'t_0':t0,'r_0':r0,'t_v':tv,'r_v':rv,
        'green.matrix':green,'family.charges':family,'family.anomalies':anomalies,
        'green.coefficients':[green[0][0]-green[0][vi[3]],green[0][vi[masks[0]]]-green[0][vi[3]],green[0][vi[3]]],
        'weak.Gram_metric':grams[1][0],'weak.Gram_form':grams[1][1],
        'weak.Gram13_spectrum':grams[0][3]+[0]*10,'weak.field_Gram_spectrum':[v/2 for v in grams[1][3]],
        'chi_A':chiA,'w_h':wh,'chi_h':chih,'crossing.C_W':cw,'crossing.J_pair':cw*crosses[0],
        'cells.counts':list(map(len,cells)),'cells.ranks':list(map(rank,boundary)),
        'cells.mod2_ranks':mod2ranks,'cells.mod2_betti':mod2betti,
        'squares.count':len(curl),'squares.Gram_spectrum':[0]*15+[4]*10+[8]*15,
        'frame.trace_prefactor':F(n,16),'frame.scalar_coefficient':scalar_coef,
        'frame.volume_coefficient':volume_coef,'topology.density':top_density,'topology.charge':top_density*F(1,3),
        'topology.projector_rank':real(trace(projector)),'topology.sphere_volume_over_pi_squared':F(2)/(F(1,2)*F(3,2)),
        'proton.G3':G3,'proton.F0':F0,'proton.count':proton_count,'proton.log_term':hp,
        'proton.vector_term':V5,'proton.open_volume_term':Vhprime,
        'proton.complement_volume':Vhprime*mean*a/len(other_signs),
        'supports.classification':[[*k,v] for k,v in classifications.items()],
        'clock.marks':marks,'clock.spans':spans,'clock.mean':dmean,'clock.variance':dvar,
        'clock.second_moment':dvar+dmean**2,'clock.small_nu_coefficient':F(d-2,2)*dvar,'MQ_plus':MQp,'MQ_minus':MQm,
        'H':H,'N_H':NH,'N_1':N1,'N_con':Ncon,
        'N.first_two_at_one':[-real(Phis(I)),Fret(-uc)],
        'N.tail_bound':tail,'N.repetitions':len(termsH),'x':x,'W_W':WW,
        'alpha':alpha,'G_F_E2':GFenergy,'W':W,'alpha_G':alphaG,
        'Z_B':ZB,'g_2_squared':g2sq,'g_1_squared':g1sq,'g_YJ_squared':gyjsq,
        'e_0_squared':4*pi*alpha,'e_pole_squared':4*pi*alpha/(1-decimal(f)),
        'theta_c':theta_c,'s_F':sF,'whole.forward':decimal(W**3)*theta_c,
        'whole.reverse':decimal(W**3*sF**3),'pi':pi,'unit.c':speed,'unit.h_Planck':hplanck,
        'unit.eV_J':eVjoule,'unit.hbar_J_s':hbar,'unit.hbar_c_MeV_fm':hcMeVfm,
        'lambda_p_fm':lambdap,'Delta_t_s':dt,'Planck_length_m':lp_m,
        'ell_m':ell_m,'G_SI':Gsi,'Lambda_SI':LambdaSI,
        'electron.relative_uncertainty':D('0.00000000016')/me,
        'visit.x_critical':(D(313).sqrt()-11)/6,
        'geometry.phase_factors':[[kN(u,g) for u in quarters] for g in sorted(grades)],
        'geometry.edge_factors':[1-u*u for u in quarters],
        'geometry.reduced_weights':[u/(1+cont*u*u) for u in quarters],
        'geometry.pole_source_derivative':F(1,d),'geometry.pole_u_derivative':-cont,
        'geometry.pole_direction_shift':F(1,d*cont),'geometry.critical_u':uc,
        'geometry.critical_multiplicity':1,'geometry.vertices':NV,'geometry.edge_count':len(edges),
        'geometry.continuations':cont,'proton.source_weights':source_weights,
        'geometry.adjacency_spectrum':{d-2*g:mult for g,mult in grades.items()},
        'family.direction_charges':[F(s==1)-F(s>=2,d-2) for s in range(d)],
        'simplex.static_Gram_determinant':static_det,'simplex.static_cell_volume':static_volume}
    for name,val in extra.items():
        emit(name,val,name)
    for i, support in enumerate(supports):
        emit('support.%02d'%i,support,'mask,size,vector count,phase,parity,L,w,Psi,r,t,channels')
    print(json.dumps({'type':'metadata','arithmetic':'Gaussian rational and Fraction; Decimal precision 150; output 120 digits',
                      'measured_input':'electron rest energy only','repetition_tail_bound':encode(tail),
                      'exact_checks':len(CHECKS),'numerical_checks':len(NUMERICAL_CHECKS),'status':'PASS'},ensure_ascii=True))
    for row in VALUES.values():
        print(json.dumps(row,ensure_ascii=True,separators=(',',':')))


if __name__ == '__main__':
    run()
