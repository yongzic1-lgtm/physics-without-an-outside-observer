"""Two constructions of the same return. Run with python -B word_check.py.

Requires Python 3.10+, NumPy, SymPy and mpmath. No input files or measured values.
The signed word group is generated first, without any matrices. A second construction
starts with four-dimensional spinors and recovers every signed edge by inner products.
Exact cyclic-subspace identities give the whole generating functions. The spinor walk
checks them independently at real and complex arguments. Exterior matrix elements
and Dirac matrices give independent checks of the charged chirality selection rule.

The constructions share the five-generator relations and the uniform walk conditional on
a change of line. The charged-end removal of the common amplitude, the three reciprocal
material contractions, the field-strength equations, the analytic transmission clock
and the alternating odd-word source are the physical comparisons taken from the paper.
The two calculations check their consequences in both representations.
"""
from itertools import combinations, permutations
from math import comb

import mpmath as mp
import numpy as np
import sympy as sp


def multiply(left, right):
    """Ordered, distinct letters with e_i^2=1, e_i e_j=-e_j e_i, e_0...e_4=1."""
    a, sign_a = left
    b, sign_b = right
    crossings = sum((b & ((1 << i)-1)).bit_count() for i in range(5) if a >> i & 1)
    c = a ^ b
    if c & 16:  # Multiply by the volume word on the right to remove its last letter.
        crossings += sum(i for i in range(5) if c >> i & 1)
        c ^= 31
    return c, sign_a * sign_b * (-1)**crossings


one = (0, 1)
letters = tuple(multiply(one, (1 << i, 1)) for i in range(5))
lines = range(len(letters))


def word_graph():
    elements = [one]
    for g in elements:
        for letter in letters:
            v = multiply(g, letter)
            if v not in elements:
                elements.append(v)
    points = sorted({x for x, sign in elements})
    edges = [[multiply((x, 1), j) for j in letters] for x in points]
    assert points == list(range(len(points))) and len(elements) == 2*len(points)
    return elements, edges


def agreement_state(gam):
    """The normalized sum of Theta f_j tensor f_j in the spinor basis."""
    conjugation = gam[2] @ gam[3]
    q = len(conjugation)
    assert np.array_equal(conjugation @ conjugation.conj(), -np.eye(q))
    return conjugation.flatten() / np.sqrt(q)


def spin_graph():
    """Find an orthonormal matrix representative per point, allowing either sign."""
    eye = np.eye(2, dtype=complex)
    x = np.array([[0, 1], [1, 0]], complex)
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    gam = [np.kron(z, eye), np.kron(x, eye), np.kron(y, z), np.kron(y, x)]
    gam.append(np.linalg.multi_dot(gam))   # The positive volume relation.
    q = len(gam[0])
    identity = np.eye(q)
    omega = agreement_state(gam)
    # A preceding pair supplies the registering state for each outcome of
    # a mixed POVM. The second effect changes under role conjugation.
    conjugation = omega.reshape(q, q) * np.sqrt(q)
    signed_plane = 1j * gam[0] @ gam[1]
    effects = [(identity + gam[0])/6, (identity + signed_plane)/4]
    effects.append(identity - sum(effects))
    assert min(np.linalg.eigvalsh(effects[-1])) > 0
    for state in [(identity + gam[0])/q, (identity + signed_plane)/q]:
        joint = []
        for effect in effects:
            trace = np.trace(effect).real
            register = (conjugation.conj().T @ effect @ conjugation).conj()/trace
            result = (trace/q) * np.vdot(omega, np.kron(state, register) @ omega)
            assert np.isclose(q*q*result, np.trace(state @ effect), atol=1e-15, rtol=0)
            joint.append(result)
        assert np.isclose(sum(joint), 1/q**2, atol=1e-15, rtol=0)
    for direction in gam:
        positive = (identity + direction)/2
        at_first = np.kron(positive, identity) @ omega
        at_second = np.kron(identity, positive) @ omega
        assert np.array_equal(at_first, at_second) and np.vdot(at_first, at_first) == 0.5
    # At the recurrent turn a rotation on the departure line mixes these
    # two states. The two local arrival-line readings distinguish them.
    for departure, arrival in permutations(gam, 2):
        turn = np.kron(departure, identity) @ omega
        arrival_parity = np.kron(arrival, arrival)
        assert np.array_equal(arrival_parity @ turn, -turn)
        assert np.array_equal(arrival_parity @ omega, omega)
    basis, edges = [np.eye(q)], []
    for u in basis:
        row = []
        for g in gam:
            v = u @ g
            overlaps = np.array([np.vdot(b, v)/q for b in basis])
            hits = np.flatnonzero(overlaps)
            if len(hits):
                assert len(hits) == 1 and overlaps[hits[0]] in (-1, 1)
                row.append((int(hits[0]), int(overlaps[hits[0]].real)))
            else:
                row.append((len(basis), 1))
                basis.append(v)
        edges.append(row)
    return gam, basis, edges


def check_fixed_charge_helicities(h, k, spatial, chirality, omega, raising, occupied_k):
    """Resolve both charges of the colour-singlet doublet on the massless shell."""
    identity = np.eye(len(h))
    pair_identity = np.eye(len(omega))
    triple = np.linalg.multi_dot(spatial)
    charged = np.kron(h @ triple, identity) @ omega
    neutral = np.kron(k @ triple, identity) @ omega
    occupied_triple = sum((pair_identity - np.kron(g, g)) / 2 for g in spatial)
    three_charge = 3 * occupied_k - occupied_triple
    assert np.array_equal(three_charge @ charged, -3 * charged)
    assert np.array_equal(three_charge @ neutral, np.zeros_like(neutral))
    assert np.array_equal(raising @ charged, neutral)

    # Trace the common second index of the fixed-charge transition.
    transition = np.outer(neutral, charged.conj()).reshape([len(h)] * 4)
    local = np.trace(transition, axis1=1, axis2=3)
    coefficient = np.trace(chirality @ local) / len(h)
    assert np.array_equal(local, coefficient * chirality)
    assert np.array_equal(local.conj().T @ local, identity / 16)
    for record, rest_sign in ((charged, -1), (neutral, 1)):
        assert np.array_equal(np.kron(h, h) @ record, rest_sign * record)
        for g in spatial:
            spin = chirality @ g
            assert np.array_equal(np.kron(spin, identity) @ record,
                                  -np.kron(identity, spin) @ record)

    # At positive energy the helicity projector along n is P_sigma(I+n.g)/2.
    # Check every coefficient of 1, n_i, m_j, n_i m_j for arbitrary n and m.
    helicity_terms = {}
    for sign in (-1, 1):
        chiral = (identity + sign * chirality) / 2
        left = np.kron(chiral, identity)
        first, second = left @ charged, left @ neutral
        assert np.array_equal(np.outer(first, first.conj()), np.outer(second, second.conj()))
        helicity_terms[sign] = [chiral / 2] + [chiral @ g / 2 for g in spatial]
    angular_form = np.diag([1, -1, -1, -1])
    for sigma, terms_a in helicity_terms.items():
        for tau, terms_b in helicity_terms.items():
            for i, term_a in enumerate(terms_a):
                for j, term_b in enumerate(terms_b):
                    observable = np.kron(term_a, term_b)
                    expected = (sigma == tau) * angular_form[i, j] / 8
                    for record in (charged, neutral):
                        assert np.vdot(record, observable @ record) == expected


def check_rest_transfer(h, k, spatial, omega, rate):
    """Use the two carriers' clock and charge on the same oriented transition."""
    identity = np.eye(len(h))
    pair_identity = np.eye(len(omega))
    left = np.kron(h, identity)
    shared = (left + np.kron(identity, h)) / 2
    three_charge = 3 * (pair_identity - np.kron(k, k)) / 2
    three_charge -= sum((pair_identity - np.kron(g, g)) / 2 for g in spatial)
    face = np.kron(h @ k, identity) @ omega
    after_h = left @ omega
    assert np.array_equal(three_charge @ face, 3 * face)
    assert np.array_equal(three_charge @ (left @ face), -3 * (left @ face))

    phase, duration = np.pi / 2, 1 / 256   # Duration in elementary-turn units.
    charges, basis = np.linalg.eigh(three_charge / 3)
    electric = (basis * np.exp(1j * phase * charges)) @ basis.conj().T

    def clock(angle):
        return np.cos(angle) * identity - 1j * np.sin(angle) * h

    half = clock(rate * duration / 2)
    combined = electric @ np.kron(half, half)
    for sign in (-1, 1):
        neutral = (omega + sign * after_h) / np.sqrt(2)
        transfer = np.outer(face, neutral.conj())
        assert np.allclose(three_charge @ transfer - transfer @ three_charge, 3 * transfer,
                           atol=2e-15, rtol=0)
        assert np.allclose(shared @ transfer - transfer @ shared, -sign * transfer,
                           atol=2e-15, rtol=0)
        expected = np.exp(1j * (phase + sign * rate * duration)) * transfer
        assert np.allclose(combined @ transfer @ combined.conj().T, expected,
                           atol=2e-15, rtol=0)

    # Rotate, insert the electric phase, undo the clock, then compare at b.
    reference = (face - omega) / np.sqrt(2)
    for share, probability in ((0, 1/4), (1/2, 1/2), (1, 1/4)):
        operation = np.kron(clock(share * np.pi/4), clock((1-share) * np.pi/4))
        state = operation @ reference
        assert np.isclose(abs(np.vdot(state, electric @ state))**2, probability,
                          atol=2e-15, rtol=0)


def check_weak_chiralities(gam, rest_rate=1.0):
    """Compare the charged exterior transitions with the two spinors' chiralities."""
    omega = agreement_state(gam)
    identity = np.eye(len(gam[0]))
    pair_identity = np.eye(len(omega))
    for h_line, k_line in permutations(range(len(gam)), 2):
        h, k = gam[h_line], gam[k_line]
        spatial = [g for i, g in enumerate(gam) if i not in (h_line, k_line)]
        check_rest_transfer(h, k, spatial, omega, rest_rate)
        dirac = [h] + [h @ direction for direction in spatial]
        chirality = 1j * np.linalg.multi_dot(dirac)
        volume = np.linalg.multi_dot([h, k, *spatial])
        assert np.array_equal(chirality, -1j * np.linalg.multi_dot(spatial))
        assert np.array_equal(chirality, 1j * volume @ h @ k)

        # Exterior raising replaces h with k for each odd spectator subset.
        raising = np.zeros_like(pair_identity, dtype=complex)
        for size in (1, 3):
            for subset in combinations(spatial, size):
                spectator = identity
                for direction in subset:
                    spectator = spectator @ direction
                initial = np.kron(h @ spectator, identity) @ omega
                final = np.kron(k @ spectator, identity) @ omega
                raising += np.outer(final, initial.conj())
        lowering = raising.conj().T
        forward, reverse = lowering @ raising, raising @ lowering
        occupied_h = (pair_identity - np.kron(h, h)) / 2
        occupied_k = (pair_identity - np.kron(k, k)) / 2
        assert np.array_equal(forward, occupied_h @ (pair_identity - occupied_k))
        assert np.array_equal(reverse, occupied_k @ (pair_identity - occupied_h))
        same_chirality = (pair_identity + np.kron(chirality, chirality)) / 2
        assert np.array_equal(forward + reverse, same_chirality)
        check_fixed_charge_helicities(h, k, spatial, chirality, omega, raising, occupied_k)

        first_chirality = np.kron(chirality, identity)
        assert np.array_equal(first_chirality @ omega, -np.kron(identity, chirality) @ omega)
        assert not np.array_equal(raising @ first_chirality, first_chirality @ raising)
        for sigma in (-1, 1):
            for tau in (-1, 1):
                pair = np.kron((identity + sigma * chirality) / 2,
                               (identity + tau * chirality) / 2)
                expected = (1 + sigma * tau) * pair / 4
                assert np.array_equal(pair @ forward @ pair, expected)
                assert np.array_equal(pair @ reverse @ pair, expected)


def intertwine(group, spin):
    """Transport one basis sign per point, then test all edges in this gauge."""
    chart, frame, todo = {0: 0}, {0: 1}, [0]
    for x in todo:
        for j, (y, s) in enumerate(group[x]):
            target, sign = spin[chart[x]][j]
            lift = s * sign * frame[x]
            if y not in chart:
                chart[y], frame[y] = target, lift
                todo.append(y)
            assert (chart[y], frame[y]) == (target, lift)
    assert len(set(chart.values())) == len(group) == len(spin)
    return chart


def generating(op, initial, reads, y):
    """Exact read^T(I-y op)^-1 initial, from the first vector dependence."""
    columns = [initial]
    while True:
        new = op * columns[-1]
        relations = sp.Matrix.hstack(*columns, new).nullspace()
        if relations:
            relation, = relations
            assert relation[-1] and sum((r*v for r,v in zip(relation,columns+[new])),
                                        sp.zeros(initial.rows, 1)) == sp.zeros(initial.rows, 1)
            break
        columns.append(new)
    degree = len(columns)
    den = sum(r*y**(degree-i) for i,r in enumerate(relation)) / relation[-1]
    result = []
    for read in reads:
        moments = sum(read.dot(col) * y**i for i,col in enumerate(columns))
        num = sp.rem(sp.Poly(den*moments, y), sp.Poly(y**degree, y)).as_expr()
        result.append(sp.factor(num/den))
    return result


def first_returns(elements, z):
    """Lift the sign to a real group point. Kill on first reaching either central sign."""
    states = [(g,k) for g in elements if g[0] for k in lines]
    index = {v:i for i,v in enumerate(states)}
    n = len(states)
    transfer = sp.MutableSparseMatrix.zeros(n,n)
    v = sp.zeros(n,1)
    exits = {s:sp.zeros(n,1) for s in (-1,1)}
    for j,g in enumerate(letters):
        v[index[g,j]] += 1
    for col,(g,k) in enumerate(states):
        for j in lines:
            if j == k:
                continue
            end = multiply(g, letters[j])
            if end[0]:
                transfer[index[end,j],col] += 1
            else:
                exits[end[1]][col] += 1
    y = sp.Symbol('y')
    plus, minus = generating(transfer,v,[exits[1],exits[-1]],y)
    d = len(lines)
    scale = z**2/(d*(d-1))
    return tuple(sp.factor(scale*expr.subs(y,z/(d-1))) for expr in (plus+minus,plus-minus))


def spin_return(edges, z, signed):
    states = [(x,k) for x in range(1,len(edges)) for k in lines]
    index = {state:i for i,state in enumerate(states)}
    transfer = np.zeros((len(states),len(states)))
    v, exit_row = np.zeros(len(states)), np.zeros(len(states))
    for j,(x,s) in enumerate(edges[0]):
        v[index[x,j]] += s if signed else 1
    for col,(x,k) in enumerate(states):
        for j,(y,s) in enumerate(edges[x]):
            if k != j:
                value = s if signed else 1
                if y:
                    transfer[index[y,j],col] += value
                else:
                    exit_row[col] += value
    unit = z/(len(lines)-1)
    return z*unit/len(lines) * exit_row @ np.linalg.solve(np.eye(len(states))-unit*transfer,v)


def endpoints(edges, gam, basis, chart, y):
    """A field face survives exactly if it commutes with the carried letter."""
    faces = [multiply(a,b) for a,b in combinations(letters,2)]
    common = sp.ones(len(faces),1)
    contrast = sp.eye(len(faces)) - common*common.T/common.dot(common)
    # Rephase every face. The surviving component and its two eigenvalues
    # can be checked without choosing the real equal-amplitude coordinates.
    phases = (1, sp.I, -1, -sp.I, (3 + 4*sp.I)/5)
    rephased = sp.Matrix([phases[i % len(phases)] for i in range(len(faces))])
    contrast_phased = sp.eye(len(faces)) - rephased*rephased.H/len(faces)
    responses = set()
    for h in letters:
        keep = [i for i,f in enumerate(faces) if multiply(h,f)==multiply(f,h)]
        field = contrast.extract(keep,keep)
        assert len(keep) == comb(len(lines)-1,2)
        rotated = contrast_phased.extract(keep, keep)
        ident = sp.eye(len(keep))
        survival = 1 - sp.Rational(1, len(faces))
        transmitted = 1 - sp.Rational(len(keep), len(faces))
        assert all(sp.simplify(q - survival) == 0 for q in rotated.diagonal())
        assert ((rotated-ident)*(rotated-transmitted*ident)).applyfunc(sp.simplify) == sp.zeros(len(keep))
        e = sp.eye(len(keep))[:,0]
        response, = generating(field,e,[e],y)
        assert all(generating(field,col,[col],y)[0]==response for col in sp.eye(len(keep)).columnspace())
        responses.add(response)
    response, = responses

    # The agreement tensor is the alternating intertwiner g J = J g^T.
    q = len(gam[0])
    J = np.linalg.multi_dot([g for g in gam if np.array_equal(g.T,-g)])
    assert np.array_equal(J.T,-J) and all(np.array_equal(g@J,J@g.T) for g in gam)
    rows = []
    for point,u in enumerate(basis):
        joint = u @ J
        swap = np.vdot(joint,joint.T)/q
        agreement = abs(np.vdot(J,joint)/q)**2
        assert swap in (-1,1) and agreement in (0,1)
        rows.append([1,-int(swap.real),-q*int(agreement)])
    assert all(-rows[chart[x]][1] == -multiply((x,1),(x,1))[1] for x in range(len(edges)))
    contractions = sp.Matrix(rows)/q
    gram = sp.Rational(q,len(lines))*contractions.T*contractions
    axis = sp.ones(gram.rows,1)
    t_material = axis.dot(gram*axis)/axis.dot(axis)
    unit = contractions*axis
    assert gram == sp.eye(gram.rows)-(1-t_material)*axis*axis.T/axis.dot(axis)
    material = sp.eye(len(basis))-(1-t_material)*unit*unit.T/unit.dot(unit)
    origin = sp.eye(len(basis))[:,0]
    other, = generating(material,origin,[origin],y)
    assert sp.factor(response-other) == 0
    for f,_ in faces:
        b = sp.eye(len(basis))[:,chart[f]]-origin
        dipole, = generating(material,b,[b],y)
        assert sp.factor(dipole-response-1/(1-y)) == 0
    c1 = sp.diff(response,y).subs(y,0)
    c2 = sp.diff(response,y,2).subs(y,0)/2
    t = sp.factor((c1-c2)/(1-c1))
    weight = sp.factor((1-c1)/(1-t))
    assert t == t_material and sp.factor(response-(1-weight)/(1-y)-weight/(1-t*y)) == 0
    return t,weight,c1,c2,response


def exchanges(edges):
    d = len(lines)
    flags = [(x,k) for x in range(len(edges)) for k in lines]
    turns = [(x,k,j) for x,k in flags for j in lines if k!=j]
    arrived = {v:0 for v in flags}
    for x,k,j in turns:
        arrived[edges[x][j][0],j] += 1
    assert set(arrived.values()) == {d-1}
    reached = [flags[0]]
    for x,k in reached:
        for j in lines:
            dest = (edges[x][j][0],j)
            if j!=k and dest not in reached:
                reached.append(dest)
    assert len(reached)==len(flags)  # Unique stationary law, uniform on actual turns.
    h = 0
    own = set((0,j) for j in lines) | {(edges[0][h][0],h)}
    outside = [sum((x,k) not in own and j==a for x,k,j in turns) for a in lines]
    other, = set(outside[:h]+outside[h+1:])
    # Each distinct own/other flag pair continues on a true available departure.
    count = sum((p in own)!=(q in own) for p,q in combinations(flags,2))*(d-1)
    # A pair of own flags composes to one target. The extra (ensuing) flag has
    # label identity in this composition, as follows from recording the departure h.
    labels = [one,*letters]
    for a,b in combinations(labels,2):
        target = multiply(a,b)[0]
        count += sum(x==target and j==h for x,k,j in turns)
    faces = {multiply(a,b)[0] for a,b in combinations(letters,2)}
    visits = [sum(edges[x][j][0]==y and x in faces for x,k,j in turns) for y in faces]
    attempts = sum(x in faces for x,k,j in turns)
    f = sum(sp.Rational(n,attempts)**2 for n in visits)
    return len(flags),len(turns),sum(outside),outside[h],other,count,len(faces),f


def field_strengths(data,F,phi,t,z):
    flags, turns, M, Mh, Mk, count, faces, f = data
    d = len(lines)
    N = sp.diff(F,z).subs(z,1)
    fixed = list(range(d-1))
    rest = faces*N/2 - sum(b-a for a,b in combinations(fixed,2))
    x = (rest+sum(fixed))/len(fixed)
    mirror = (sum(fixed)-rest)/len(fixed)
    distances = lambda x: sorted(abs(a-b) for a,b in combinations([*fixed,x],2))
    assert x>max(fixed) and mirror<min(fixed) and distances(x)==distances(mirror)
    cv = lambda v: mp.mpf(str(sp.N(v,mp.mp.dps+3)))
    nu = cv(f/N)
    tau = [cv(v) for v in distances(x)]
    pos,neg = [sum(mp.exp(sign*nu*j/(d-1)) for j in tau) for sign in (1,-1)]
    H = (faces/mp.sqrt(pos*neg))**(d-2)
    root = mp.sqrt(H)
    assert 0 < root <= 1
    first,signed,deriv = [sp.lambdify(z,v,'mpmath') for v in (F,phi,sp.diff(F,z))]
    rep = mp.mpf(0)
    cut = 32
    for j in range(1,cut+1):
        value = (d-1)*(1j*root/(d-1))**j
        rep += (-signed(value) if j%2 else first(value)).real
    # Minimum word length read from F. At |u|<=1, |F(u)|,|Phi(u)|<=|u|^minimum.
    minimum = F.as_leading_term(z).as_powers_dict()[z]
    ratio = cv(sp.Integer(d-1)**-minimum)
    assert ratio**cut/(1-ratio) < mp.mpf('1e-75')
    delta = nu*H/(1+M+rep)
    W = root*deriv(root)/cv(N)
    sign = -phi.subs(z,sp.I)
    side = sign / (comb(d-1,2)*(1-sign))
    rows = [(j,n,(1-sp.Rational(2,j))**2/n) for j in range(1,d+1)
            for n in (1,comb(d-2,2),comb(d-1,2),(d-2)**2-1,faces)]
    selected = [[(j,n) for j,n,share in rows if share==v] for v in (f,side)]
    assert all(len(p)==1 for p in selected)
    g0 = mp.exp(2*(d-2)*cv(N)*(mp.log(cv(t))+mp.mpf(Mh)/turns*mp.log(mp.mpf(d)*Mk/M)))
    return (g0,(1-mp.mpf(1)/faces)*W/M**2,(1-delta)*M/(Mh*cv(f)),mp.sqrt(cv(side))),x,selected


def material_ratio(edges, data, t, w, phi1, z):
    d = len(lines)
    a = -phi1/t
    assert a == (1-phi1)/(2*(d-1))
    far = multiply(letters[0],letters[1])[0]
    grades = {}
    for n in range(1,d+1,2):
        for subset in combinations(letters,n):
            g = one
            for j in subset:
                g = multiply(g,j)
            grades.setdefault(g[0],[]).append(n)
    five, = grades[0]
    three, = grades[far]
    lap = d*sp.eye(len(edges))
    for x,row in enumerate(edges):
        for y,_ in row:
            lap[y,x] -= 1
    b = sp.eye(len(edges))[:,far]-sp.eye(len(edges))[:,0]
    raw, = generating(lap,b,[b],z)
    h = sp.factor(-raw.subs(z,1/z)/z)
    secular = z+a**five+a**(2*three)*h
    exact = sp.lambdify(z,secular,'mpmath')
    # L>=0, b orthogonal to constants: the secular function strictly increases on s<0.
    lo,hi = mp.mpf(-1),mp.mpf(0)
    while exact(lo)>=0:
        lo *= 2
    assert exact(hi)>0
    for _ in range(160):
        mid = (lo+hi)/2
        if exact(mid)>0:
            hi = mid
        else:
            lo = mid
    root = (hi+lo)/2
    shift = -mp.mpf(int(w.p))/int(w.q)*mp.log(mp.mpf(int(t.p))/int(t.q))
    return a,h,root,data[5]+shift+root


def spin_lowest(edges, a, h=0, k=1):
    """Independent diagonalization of the source on the graph found by spinor overlaps."""
    d, n = len(lines), len(edges)
    after_h = edges[0][h][0]
    f = edges[after_h][k][0]
    odd = {0:[], f:[]}
    for length in range(1,d+1,2):
        for word in combinations(lines,length):
            x = 0
            for j in word:
                x = edges[x][j][0]
            if x in odd:
                odd[x].append(length)
    closed, = odd[0]
    emitted, = odd[f]
    source = np.zeros((n+1,n+1))
    source[0,0] = -a**closed
    for x,row in enumerate(edges):
        source[1+x,1+x] = d
        for y,_ in row:
            source[1+y,1+x] -= 1
    for x,sgn in ((0,-1),(f,1)):
        source[0,x+1] = source[x+1,0] = sgn*a**emitted
    values, states = np.linalg.eigh(source)
    pole = values[0]
    turn, vertices = states[0, 0], states[1:, 0]
    c_star = (turn * a**emitted * (7-pole) / ((4-pole) * (8-pole)))**2
    # Residues of <F|G_v|o_sigma>. The static amplitude at h.o vanishes.
    for sign in (-1, 1):
        residue = vertices[f] * (vertices[0] + sign * vertices[after_h]) / np.sqrt(2)
        assert np.isclose(residue, -c_star / np.sqrt(2), atol=2e-16, rtol=0)
    return pole


def main():
    mp.mp.dps = 60
    z = sp.Symbol('z')
    elements,edges = word_graph()
    gam,basis,spin = spin_graph()
    chart = intertwine(edges,spin)
    F,phi = first_returns(elements,z)
    assert F.subs(z,1) == 1
    central = tuple((1+sign*phi.subs(z,1))/2 for sign in (1,-1))
    error = max(abs(spin_return(spin,v,sign)-complex(expr.subs(z,v)))
                for v in (1,0.375,0.4+0.2j,1j)
                for sign,expr in ((False,F),(True,phi)))
    assert error < 2e-13
    t,w,c1,c2,response = endpoints(edges,gam,basis,chart,z)
    data = exchanges(edges)
    gs,x,selected = field_strengths(data,F,phi,t,z)
    a,h,s,ratio = material_ratio(edges,data,t,w,phi.subs(z,1),z)
    check_weak_chiralities(gam, float(ratio))
    pole_error = max(abs(spin_lowest(spin,float(a),h_line,k_line)-float(s))
                     for h_line,k_line in permutations(lines, 2))
    assert pole_error < 1e-13
    print(f'{len(elements)} signed elements, {len(edges)} points, {data[0]} flags, {data[1]} turns; {len(lines)*len(edges)} signed edges matched.')
    print(f'F(z) = {F}\nPhi(z) = {phi}\nSpinor return comparison, largest absolute error {error:.2g}')
    print(f'First return probabilities to the two central signs (+,-): {central}')
    print('At every ordered turn, each charged transition has weight 1/2 '
          'for equal chiralities and 0 for opposite chiralities.')
    print('For both lepton charge records the positive-energy massless weight is '
          'delta(sigma,tau)*(1-n.m)/8. The single-spinor contraction has four singular values of 1/4.')
    print('At all 20 ordered turns both rest transfers have residue -c*/sqrt(2), '
          'charge +1 and opposite shared-clock frequencies. The reciprocal and '
          'one-sided clock tests return with probabilities 1/2 and 1/4.')
    print(f'Both positive endpoints: sum C_m z^m = {response}; C1={c1}, C2={c2}, t={t}, weight={w}')
    print(f'M={data[2]}, Mh={data[3]}, Mk={data[4]}, f={data[7]}, count={data[5]}, position={x}, field rows={selected}')
    for name,value in zip(('g0','g1','1/g2','g3'),gs):
        print(f'{name} = {mp.nstr(value,26)}')
    print(f'a={a}, dipole resolvent={h}, least pole displacement={mp.nstr(s,24)}')
    print(f'Independent spinor-graph source diagonalization, absolute error {pole_error:.2g}')
    print(f'Whole-shape/turn ratio = {mp.nstr(ratio,30)}')


if __name__ == '__main__':
    main()
