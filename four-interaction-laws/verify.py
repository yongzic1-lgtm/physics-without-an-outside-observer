"""Reproduce the finite calculations in the article and its supplement.

Run: python verify.py               Dependency: NumPy (Python 3.10 or later).
No input file, empirical constant, random seed, or network access is used.
All five lines play equivalent roles. Indices 0 and 1 name a registered
departure and its preceding line when one turn is needed.

The signed and ordinary return equations, endpoint normalization and charged
source follow the numerical methods of the two original calculations, CHECK.py
and check_first_return.py. Here their return functions are certified on every
transient flag. The triangle checks use integer matrices. The energy correction
uses rational bisection, and the propagation check acts on both sheets.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, lcm, sqrt

import numpy as np


LINES = range(5)
POINTS = range(16)
I16 = np.eye(16, dtype=np.int64)


def decimal(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def graph():
    """Left multiplication on ordered words of the first four letters.

    Equal letters cancel, distinct letters anticommute, and the product of the
    five in order is +1. These four-bit names are equivalent to the even
    subsets in the text. Column x is the source of a point operator.
    """
    gamma = []
    for a in range(4):
        letter = np.zeros((16, 16), dtype=np.int64)
        for x in POINTS:
            crossings = (x & ((1 << a) - 1)).bit_count()
            letter[x ^ (1 << a), x] = (-1)**crossings
        gamma.append(letter)
    gamma.append(gamma[0] @ gamma[1] @ gamma[2] @ gamma[3])
    for i in LINES:
        for j in LINES:
            assert np.array_equal(gamma[i] @ gamma[j] + gamma[j] @ gamma[i],
                                  2 * int(i == j) * I16)
    targets = np.array([np.abs(g).argmax(axis=0) for g in gamma]).T
    signs = np.array([[gamma[j][targets[x, j], x] for j in LINES] for x in POINTS])
    adjacency = sum(abs(g) for g in gamma)
    assert np.all(adjacency.sum(axis=0) == 5) and adjacency.max() == 1
    return gamma, targets, signs, adjacency


def flag_matrix(targets, signs):
    """Row (x,last) contains the four possible changes of line."""
    nflags = targets.size
    matrix = np.zeros((nflags, nflags), dtype=np.int64)
    for x in POINTS:
        for last, nxt in permutations(LINES, 2):
            matrix[5*x + last, 5*targets[x, nxt] + nxt] = signs[x, nxt]
    return matrix


def verify_first_returns(matrix, signed):
    """Certify the scalar rational function by an integer vector recurrence.

    y=z/4 marks a continuation. The initial flag at the origin is uniform
    over five incoming lines. v is the raw count after the first departure.
    On the 75 flags outside the origin the killed integer transfer is T.
    For n>=2 the coefficient of y^n is exit.T @ T^(n-2) @ v / 5.
    """
    transient = matrix[5:, 5:].T
    v = matrix[:5, 5:].sum(axis=0)
    exit_count = matrix[5:, :5].sum(axis=1)
    seq = [v]
    for _ in range(4):
        seq.append(transient @ seq[-1])
    if signed:
        # The first three scalar terms and T^3 v = -3 T v give
        # -16*y^4/(1+3*y^2), hence Phi(z)=-z^4/(16+3*z^2).
        assert [int(exit_count @ x) for x in seq[:3]] == [0, 0, -80]
        assert np.array_equal(seq[3], -3*seq[1])
    else:
        # 16*y^4*(1+4*y)/(1-2*y-3*y^2-12*y^3) becomes F(z) below.
        assert [int(exit_count @ x) for x in seq[:4]] == [0, 0, 80, 480]
        assert np.array_equal(seq[4], 12*seq[1]+3*seq[2]+2*seq[3])


def verify_crossing_series(plain, targets):
    """Certify the return series with length and distance-two crossings marked."""
    inner = {0, *targets[0]}
    outer = np.repeat([point not in inner for point in POINTS], len(LINES))
    # Each step matrix is linear in the crossing weight. The vector
    # recurrence below has degree at most four, so five integer evaluations
    # certify every coefficient of the identity.
    for crossing_weight in range(5):
        marked = plain.copy()
        marked[np.ix_(outer, outer)] *= crossing_weight
        transient = marked[5:, 5:].T
        exits = marked[5:, :5].sum(axis=1)
        counts = [marked[:5, 5:].sum(axis=0)]
        for _ in range(4):
            counts.append(transient @ counts[-1])
        assert [int(exits @ count) for count in counts[:4]] == [
            0, 0, 80, 480 * crossing_weight
        ]
        assert np.array_equal(
            counts[4], 2 * crossing_weight * counts[3]
            + 3 * counts[2] + 12 * crossing_weight * counts[1]
        )
    print("  Joint crossing and length series certified on all transient arrivals.")


def certified_solution(system, source, max_denominator):
    """Use a floating solve to propose fractions and certify the integer residual."""
    approx = np.linalg.solve(system, source)
    rounded = [Fraction(float(x)).limit_denominator(max_denominator) for x in approx.flat]
    common = lcm(*(r.denominator for r in rounded))
    numer = np.array([int(x*common) for x in rounded], dtype=object).reshape(approx.shape)
    assert np.array_equal(system.astype(object) @ numer, common*source.astype(object))
    return numer, common


def endpoint_kernel(matrix, targets, signs):
    """Hallway between two visits to the origin, resolved by the actual lines."""
    transient = matrix[5:, 5:]
    exit_count = matrix[5:, :5]
    system = 4*np.eye(len(transient), dtype=np.int64) - transient
    numer, common = certified_solution(system, exit_count, 10000)
    return [[Fraction(int(signs[0,i]*numer[5*targets[0,i]+i-5,j]), common)
             for j in LINES] for i in LINES]


def ordinary(z):
    return z**4*(1+z)/(16-8*z-3*z*z-3*z**3)


def ordinary_derivative(z):
    den = 16-8*z-3*z*z-3*z**3
    return ((4*z**3+5*z**4)*den + z**4*(1+z)*(8+6*z+9*z*z))/den**2


def counts(targets):
    arcs = [(o,k) for o in POINTS for k in LINES]
    nturn = len(arcs)*4
    assert nturn == 320
    for o in POINTS:
        for h in LINES:
            own = {(o,k) for k in LINES} | {(targets[o,h],h)}
            by_line = [sum(1 for x,k in arcs if (x,k) not in own and j != k)
                       for j in LINES]
            assert by_line[h] == 60 and sorted(by_line) == [59]*4+[60]
            # Two own flags compose to one of the other fifteen vertices.
            pair_targets = ({targets[o,j] for j in LINES}
                            | {targets[targets[o,i],j] for i,j in combinations(LINES,2)})
            assert pair_targets == set(POINTS)-{o}
            comparisons = 4*(len(own)*(len(arcs)-len(own)) + len(pair_targets))
            assert comparisons == len(own)*sum(by_line)+by_line[h] == 1836
    pair_at = {targets[targets[0,i],j]: {i,j} for i,j in combinations(LINES,2)}
    incoming = dict.fromkeys(pair_at, 0)
    attempts = 0
    for v, pair in pair_at.items():
        departures = dict.fromkeys(pair_at, 0)
        for _, j in permutations(LINES,2):
            attempts += 1
            w = targets[v,j]
            if w in pair_at:
                departures[w] += 1
                incoming[w] += 1
        assert all(n == (4 if pair.isdisjoint(pair_at[w]) else 0)
                   for w, n in departures.items())
        # Before a crossing the incoming line is one of this point's two labels.
        for arrival in pair:
            paths = [(targets[v, first], targets[targets[v, first], second])
                     for first, second in permutations(LINES, 2) if first != arrival]
            crossing = sum(middle in pair_at for middle, end in paths)
            returned = sum(end == 0 for middle, end in paths)
            retry = sum(middle not in pair_at and end in pair_at for middle, end in paths)
            assert (returned, retry, crossing) == (1, 3, 12)
            qualifying = Fraction(returned, len(paths) - retry)
            assert qualifying / (1 - qualifying) == Fraction(1, crossing)
    f = sum(Fraction(n,attempts)**2 for n in incoming.values())
    assert len(pair_at) == 10 and set(incoming.values()) == {12} and f == Fraction(9,250)
    return sum(by_line), max(by_line), min(by_line), nturn, len(pair_at), f, comparisons


def verify_weak_source(targets, f):
    """Count the registered continuation and accumulate the weak renewal pole in both roles."""
    pair_points = {targets[targets[0,i],j] for i,j in combinations(LINES,2)}
    records = [(targets[x,last],previous,last) for x in pair_points
               for previous,last in permutations(LINES,2)]
    marked_pairs = 0
    for end,previous,last in records:
        if end in pair_points:
            next_lines = [line for line in LINES if line != last]
            same_end = sum(1 for other,_,_ in records if other == end)
            marked_pairs += same_end * next_lines.count(previous)
    prob = Fraction(marked_pairs, 4*len(records)**2)
    assert prob == f/4
    mean_length = ordinary_derivative(Fraction(1))
    rate = decimal(prob/mean_length)

    # Use the product endpoint test once per excursion. Its exact marked
    # pole solves (1 + prob*(exp(j)-1))*F(z)=1, with positive z near one.
    def worst_error(repetitions):
        errors = []
        for span in (-19,-1,1,19):
            weight = 1+decimal(prob)*((Decimal(span)/repetitions).exp()-1)
            z = Decimal(1)
            for _ in range(8):
                z -= (ordinary(z)-1/weight)/ordinary_derivative(z)
            assert abs(weight*ordinary(z)-1) < Decimal("1e-65")
            errors.append(abs(repetitions*z.ln()+span*rate))
        return max(errors)

    coarse = worst_error(10_000)
    fine = worst_error(1_000_000)
    assert fine < coarse/90 and fine < Decimal("2e-7")
    print(f"  Agreement and specified continuation {prob}, log rate {-rate}; "
          f"largest log-weight error at one million weak markings {fine:.3E}.")


def fields(count_data):
    M, Mh, Mk, turns, faces, f, comparisons = count_data
    N = ordinary_derivative(Fraction(1))
    assert N == 16
    nu = decimal(f/N)
    # With the four positions fixed, the sum of the four remaining separations
    # is piecewise affine and is maximal at an endpoint inside [0,3].
    fixed = (0,1,2,3)
    required = faces*N/2 - sum(b-a for a,b in combinations(fixed,2))
    assert required > max(sum(abs(x-j) for j in fixed) for x in (0,3))
    x = (required+sum(fixed))/len(fixed)
    mirror = (sum(fixed)-required)/len(fixed)
    assert x == 19 and mirror == -16
    tau = sorted(abs(a-b) for a,b in combinations(fixed+(int(x),),2))
    assert tau == sorted(abs(a-b) for a,b in combinations(fixed+(int(mirror),),2))
    plus = sum((nu*j/4).exp() for j in tau)
    minus = sum((-nu*j/4).exp() for j in tau)
    H = (Decimal(faces)/(plus*minus).sqrt())**3
    # Each role registers one event for the whole three-direction comparison.
    left = [((nu*j/4).exp()/plus).sqrt() for j in tau]
    right = [((-nu*j/4).exp()/minus).sqrt() for j in tau]
    common_amplitude = nu.sqrt()
    registered_overlap = sum(
        (common_amplitude*left[i]*left[j]*left[k])*(common_amplitude*right[i]*right[j]*right[k])
        for i,j,k in product(range(len(tau)), repeat=3))
    assert abs(registered_overlap-nu*H) < Decimal("1e-68")
    root = H.sqrt()
    repeat = Decimal(0)
    limit = 36
    for j in range(1,limit+1):
        mag = 4*(root/4)**j
        if j % 2:
            repeat += mag**4/(16-3*mag**2)  # -Phi(+/- i mag)
        else:
            repeat += ordinary((-1)**(j//2)*mag)
    # No first return occurs in fewer than four steps. Thus the infinite
    # omitted sum is <= (1/256)^limit /(1-1/256).
    tail = (Decimal(1)/256)**limit/(1-Decimal(1)/256)
    assert tail < Decimal("1e-85")
    delta = nu*H/(1+M+repeat)
    W = root*ordinary_derivative(root)/decimal(N)
    choices = (1,comb(3,2),comb(4,2),3**2-1,faces)
    # There are up to five equivalent lines and the five multiplicities from
    # the source geometry. The one-line row has reflected amplitude of modulus one.
    candidates = [(j,n,(1-Fraction(2,j))**2/n) for j in range(1,6) for n in choices]
    signed_at_i = Fraction(1, 16-3)  # -Phi(i) from the signed recurrence.
    side = signed_at_i / (6*(1-signed_at_i))
    selections = [[(j,n) for j,n,value in candidates if value == v] for v in (f,side)]
    assert selections == [[(5,10)],[(3,8)]]
    # Eliminate a common normalization before testing either absolute overlap.
    ratio = f/side
    positive_pairs = [((m,n), value) for m,n,value in candidates if value > 0]
    joint = [(phase, colour)
             for phase, phase_weight in positive_pairs
             for colour, colour_weight in positive_pairs
             if phase_weight == ratio*colour_weight]
    assert ratio == Fraction(324,125) and joint == [((5,10),(3,8))]
    for z_squared in (1,-1):
        signed_weight = Fraction(1,16+3*z_squared)
        count = 5-z_squared
        assert count*side == signed_weight*(1+count*side)
    g3 = decimal(side).sqrt()
    g2inv = (1-delta)*M/Mh/decimal(f)
    g1 = (1-Decimal(1)/faces)*W/M**2
    ell = 3*decimal(N)*((Decimal(2)/5).ln()
                        +Decimal(Mh)/turns*(Decimal(5)*Mk/M).ln())
    g0 = (2*ell).exp()
    assert abs(g0 / ((Decimal(2)/5)**96*(Decimal(295)/296)**18)-1) < Decimal("1e-65")
    # Read the same retained departure from the charged count and three exchange laws.
    turn_share = Decimal(1)/M
    from_count = decimal(Fraction(6*M+Mh, M*comparisons))
    from_contact = (g1*faces/((faces-1)*W)).sqrt()
    from_phase = (5*(1-delta)/(g2inv*decimal(f))-1)/4
    from_frame = 1-((g0/(Decimal(2)/5)**96).ln()/18).exp()
    assert all(abs(value-turn_share) < Decimal("1e-65")
               for value in (from_count, from_contact, from_phase, from_frame))
    print(f"  Joint overlap ratio {ratio}: {joint}")
    print(f"  One retained departure from count, contact, phase and frame: 1/{M}")
    print(f"  N={N}, x={x} (mirror {mirror}), selections={selections}")
    print(f"  H={H:.16f}, repeated returns={repeat:.16f}, delta={delta:.16g}, W={W:.16f}")
    print(f"  g3={g3:.16g}; 1/g2={g2inv:.18f}; g1={g1:.16g}; g0={g0:.16g}")
    return g0, g1, g2inv, g3


def charged_pole(adjacency, targets, kernel, signed_kernel, comparisons):
    assert all(kernel[i][j] == Fraction(21 if i==j else 25,121)
               for i in LINES for j in LINES)
    assert all(signed_kernel[i][j] == Fraction(-1,95) for i in LINES for j in LINES)
    phi = sum(signed_kernel[0])
    negative = (1-phi)/2
    t = Fraction(2,5)
    a = -phi/t
    assert negative/4 == a == Fraction(5,38)
    # Each required exterior order is a signed product from the endpoint
    # kernel. The positive normalization is the common transmission per line.
    five = (signed_kernel[0][1]/(t/5))**5
    twice_three = (signed_kernel[0][1]/(t/5))**6
    assert (five,twice_three) == (-a**5,a**6)
    L = 5*I16-adjacency
    b = np.zeros(16,dtype=np.int64)
    opposite = targets[targets[0,0],1]
    b[0],b[opposite] = -1,1
    assert np.array_equal((L-4*I16) @ (L-8*I16) @ b, np.zeros(16))
    norm, first = int(b@b), int(b@L@b)
    w4 = Fraction(8*norm-first,4)
    w8 = norm-w4
    assert (w4,w8) == (Fraction(3,2),Fraction(1,2))
    def response(s):
        return w4/(4-s)+w8/(8-s)
    def secular(s):
        return s-five+twice_three*response(s)
    # The derivative on s<0 is 1+a^6 sum_j w_j/(lambda_j-s)^2 >0.
    lo,hi = Fraction(-1),Fraction(0)
    assert secular(lo)<0<secular(hi)
    for _ in range(220):
        mid = (lo+hi)/2
        if secular(mid)>0:
            hi = mid
        else:
            lo = mid
    s = (lo+hi)/2
    assert hi-lo == Fraction(1,2**220)
    matrix = np.block([[np.array([[float(five)]]),float(a)**3*b[None,:]],
                       [float(a)**3*b[:,None],L]])
    eigenvalues, basis = np.linalg.eigh(matrix)
    assert eigenvalues[1] > -1e-12 and abs(eigenvalues[0]-float(s)) < 1e-13
    ds = w4/(4-s)**2+w8/(8-s)**2
    weight = 1/(1+twice_three*ds)
    assert abs(basis[0,0]**2-float(weight)) < 1e-12
    verify_mutual_turn_fields(targets, L, float(s), float(a), basis[0, 0]**2)
    # The vertex part of this eigenvector lies in the two eigenspaces
    # reached by b. Project the diagonalized state without using its weights.
    vertex = basis[1:, 0]
    band4 = (8*I16-L) @ vertex / 4
    band8 = (L-4*I16) @ vertex / 4
    intensity4, intensity8 = float(band4 @ band4), float(band8 @ band8)
    assert np.isclose(intensity4 + intensity8, float(1-weight), rtol=2e-9, atol=0)
    assert np.isclose(intensity4 / intensity8, float(3*((8-s)/(4-s))**2),
                      rtol=2e-9, atol=0)
    print(f"  Bound-state vertex intensity ratio I4/I8 = {intensity4/intensity8:.11f}.")
    # The same lowest pole has nonzero residue between the singlet records
    # empty and {h,k}. Their occupation charges differ by one.
    residue = -weight*(a**3*(7-s)/((4-s)*(8-s)))**2
    assert residue < 0
    assert np.isclose(basis[1+opposite,0]*basis[1,0], float(residue),
                      atol=1e-16, rtol=1e-10)
    print(f"  Lowest-pole residue in the unit-charge transition: {float(residue):.12g}.")
    # The moment derivative for a shift only at the turn misses each of the
    # two positive receiving bands. The third and fourth return moments are
    # independent conditions for shifting them by the same amount.
    v4sq, v8sq = twice_three*w4, twice_three*w8
    assert (8+five)*v4sq*v8sq-(4+five)*v4sq*v8sq == 4*v4sq*v8sq > 0
    visible = np.array([[float(five),sqrt(float(v4sq)),sqrt(float(v8sq))],
                        [sqrt(float(v4sq)),4,0],[sqrt(float(v8sq)),0,8]])
    powers = [np.linalg.matrix_power(visible, j) for j in range(5)]
    for n in (3,4):
        moment_derivatives = sum(np.outer(powers[j][0],powers[n-1-j][:,0])
                                 for j in range(n)).diagonal()
        assert np.isclose(moment_derivatives.sum(), n*powers[n-1][0,0], rtol=1e-12)
        slopes = [v4sq,v8sq] if n == 3 else [2*(4+five)*v4sq,2*(8+five)*v8sq]
        assert np.allclose(moment_derivatives[1:], [float(x) for x in slopes],
                           atol=1e-19, rtol=1e-12)
    # Equalities on all rows, for every registered turn. Scaling avoids
    # counting a tiny but genuinely nonzero component as a missing vertex.
    max_residual = 0.0
    assert np.array_equal(adjacency @ adjacency, 3*I16 - 2*adjacency + 2)
    pole = float(s)
    shell_ratio = 3/(7-pole)**2
    angles = np.array([0, np.pi/3, np.pi, 2*np.pi, 3*np.pi, 6*np.pi])
    fringe = np.cos(angles/2)**2 * (1-4*shell_ratio*np.sin(angles/3)**2/(1+shell_ratio)**2)
    for o in POINTS:
        # Each even subset is reached by using its lines once from this turn.
        occupation = np.zeros((16, 5), dtype=np.int64)
        for size in (2, 4):
            for lines in combinations(LINES, size):
                destination = o
                for line in lines:
                    destination = targets[destination, line]
                occupation[destination, list(lines)] = 1
        for h,k in permutations(LINES,2):
            opposite = targets[targets[o,h],k]
            b = np.zeros(16,dtype=np.int64)
            b[o],b[opposite] = -1,1
            neighbours = adjacency @ b
            assert np.array_equal(adjacency @ neighbours, 3*b-2*neighbours)
            assert (b@b, b@neighbours, neighbours@neighbours) == (2, 0, 6)
            numerator = (7-pole)*b + neighbours
            psi = -float(a)**3*numerator/((4-float(s))*(8-float(s)))
            other_lines = [j for j in LINES if j not in (h, k)]
            cube = {o}
            for j in other_lines:
                cube |= {targets[x,j] for x in cube}
            assert set(np.flatnonzero(numerator)) == cube and len(cube) == 8
            intensities = numerator**2
            assert np.isclose(intensities[neighbours != 0].sum()/intensities[b != 0].sum(),
                              shell_ratio, rtol=1e-14, atol=0)
            signs = 1 - 2*occupation[:, other_lines]
            correlation = -sum(signs[:, i]*signs[:, j] for i, j in combinations(range(3), 2))/6
            assert np.all(correlation[b != 0] == -0.5)
            assert np.all(correlation[neighbours != 0] == 1/6)
            mean_correlation = np.dot(intensities, correlation)/intensities.sum()
            assert np.isclose(mean_correlation, (-0.5+shell_ratio/6)/(1+shell_ratio),
                              rtol=1e-14, atol=0)
            three_charge = 3*occupation[:, k] - occupation[:, other_lines].sum(axis=1)
            charge_weights = [intensities[three_charge == value].sum() for value in (0, 3, -2, 1)]
            assert np.allclose(charge_weights, [(7-pole)**2, (7-pole)**2, 3, 3], rtol=1e-14)
            marked = np.exp(1j*np.outer(angles, three_charge)/3) @ intensities
            assert np.allclose(abs(marked/intensities.sum())**2, fringe, rtol=0, atol=2e-14)
            point_error = max(abs((L-float(s)*I16)@psi+float(a)**3*b))
            turn_error = abs(float(five)-float(s)+float(a)**3*(b@psi))
            max_residual = max(max_residual,point_error,turn_error)
    assert max_residual < 1e-15
    print(f"  All 320 turns: six-neighbour/two-end intensity {shell_ratio:.12g}; "
          f"full vertex return after 2pi: {fringe[3]:.12g}.")
    ell = -decimal(t).ln()/6
    assert abs(decimal(t)*(6*ell).exp()-1) < Decimal("1e-70")
    bare = Decimal(comparisons)+ell
    ratio = bare+decimal(s)
    word_mean = bare+decimal(five)-decimal(twice_three*response(s))
    assert abs(word_mean-ratio) < Decimal("1e-64")
    # Read the lapse derivative directly from the eliminated pole, including the excursion.
    def pole_residual(energy, lapse):
        v = energy/lapse-bare
        return v-decimal(five)+decimal(twice_three)*(decimal(w4)/(4-v)+decimal(w8)/(8-v))

    increment = Decimal("1e-18")
    d_log_lapse = (pole_residual(ratio, increment.exp())
                   - pole_residual(ratio, (-increment).exp()))/(2*increment)
    d_energy = (pole_residual(ratio+increment, 1)
                - pole_residual(ratio-increment, 1))/(2*increment)
    assert abs(d_energy-1/decimal(weight)) < Decimal("1e-28")
    assert abs(-d_log_lapse/d_energy-ratio) < Decimal("1e-27")
    # The first two returns to the point on each word are k,k or a,k.
    # Only the final departure completes e. These paths thus separate the
    # logarithmic readings even though the duration and integer count agree.
    h, k = 0, 1
    own = {(0,j) for j in LINES} | {(targets[0,h],h)}
    first_outer = sum(kernel[h][j] for j in LINES if j not in (h,k))
    for word, expected_lines in [("khkakakh", [k,k]), ("ahabkbkh", [2,k])]:
        point, last = targets[0,h], h
        count, arrivals, recurrences = 0, [], []
        for step, letter in enumerate(word, 1):
            line = "hkabc".index(letter)
            assert line != last
            if (point,last) not in own:
                count += 6 + (line == h)
            if (point,last,line) == (0,k,h):
                recurrences.append(step)
            point, last = targets[point,line], line
            if point == 0:
                arrivals.append(line)
        assert count == 31 and recurrences == [len(word)] and arrivals == expected_lines
    assert (1-t)/(6*first_outer) == Fraction(121,750)
    print(f"  Phi(1)={phi}, P(-)={negative}, a={a}, dipole weights=({w4}, {w8})")
    print(f"  least shift={decimal(s):.23f}, exact bracket width 2^-220")
    print(f"  turn weight={decimal(weight):.16f}, maximum 17-row residual={max_residual:.2g}")
    print(f"  whole / elementary turn={ratio:.24f} (first-return mean and static pole)")
    return ratio


def verify_full_source_round(plain, targets, g0):
    """Accumulate the frame transmission before the same charged turn recurs."""
    h, k = 0, 1
    start = 5*targets[0, h]+h
    walk = plain/4
    live = walk.copy()
    live[k, start] = 0
    initial = np.zeros(len(walk))
    initial[start] = 1
    visits = np.linalg.solve(np.eye(len(walk))-live.T, initial)
    passages = visits[:, None]*walk
    # The final edge back into the turn also belongs to the word.
    assert np.allclose(passages[plain != 0], 1, rtol=0, atol=2e-13)
    retained = np.arange(len(walk)) >= 5
    retained[start] = False
    by_line = passages[retained].sum(axis=0).reshape(-1, 5).sum(axis=0)
    duration = passages.sum()
    assert abs(duration-320) < 1e-11 and abs(by_line[h]-60) < 1e-11
    assert abs(visits[:5].sum()-20) < 1e-11
    mean_log = 3*(duration*np.log(2/5)+by_line[h]*np.log(295/296))
    assert abs(mean_log/10-float(g0.ln())) < 1e-11
    print("  Frame transmission on the charged return: E[T]=320, E[n_h]=60, E[J0]/10=log(g0).")

    # One turn suffices by translation and relabelling. Each passage earns a
    # step, a visit if its tail is o, and a signed crossing of its point edge.
    src, dst = np.nonzero(plain)
    x, y = src//5, dst//5
    currents = np.column_stack([
        ((x == u) & (y == v)).astype(int) - ((x == v) & (y == u))
        for u in POINTS for v in targets[u] if u < v
    ])
    rewards = np.column_stack((np.ones(len(src), dtype=int), x == 0, currents))
    rhs = np.zeros((len(walk), rewards.shape[1]), dtype=int)
    np.add.at(rhs, src, rewards)
    system = 4*np.eye(len(walk), dtype=int) - (4*live).astype(int)
    remaining, scale = certified_solution(system, rhs, 10000)
    means = np.array([320, 20] + [0]*40)
    assert np.array_equal(remaining[start], scale*means)
    # Four visits per flag make the expected count of every passage one.
    # Split the product into equal times and its two temporal orders.
    assert np.array_equal(system.T @ np.ones(len(walk), dtype=int), initial)
    future = remaining[dst] * (live[src, dst] != 0)[:, None]
    second = rewards[:, :2].T @ (scale*rewards + future) + future[:, :2].T @ rewards
    cov = second - scale*np.outer(means[:2], means)
    assert np.array_equal(3*cov[:, :2], scale*np.array([[302224, 18304], [18304, 1144]]))
    centered = cov[0] - 16*cov[1]
    assert centered[0] - 16*centered[1] == 3120*scale and not np.any(centered[2:])
    print("  E[(T-16J)^2]=3120; all 40 net edge currents have zero covariance with T-16J.")


def verify_two_axis_overlaps():
    """Recover a marking of the six axes from the fifteen two-axis overlaps."""
    pairs = list(combinations(range(6), 2))
    classes = {}
    for signs in product((1, -1), repeat=6):
        # Twice the quadratic form Q on (e_i+e_j)/sqrt(2) is s_i+s_j.
        # Record four times the measured reduced-state overlap, 2-|Q|^2.
        readings = tuple(2 - (signs[i] + signs[j])**2 // 4 for i, j in pairs)
        d = min(signs.count(-1), signs.count(1))
        assert readings.count(2) == (0, 5, 8, 9)[d]
        classes.setdefault(readings, []).append(signs)
    assert len(classes) == 32
    for masks in classes.values():
        assert len(masks) == 2 and masks[1] == tuple(-s for s in masks[0])
    print("  Fifteen overlaps distinguish all 32 markings up to complement.")


def verify_shared_transmission(gamma, targets, adjacency):
    """Compare the actual charged face endpoint and the three material contractions."""
    faces = list(combinations(LINES, 2))
    pairs = [gamma[i] @ gamma[j] for i, j in faces]
    contrast10 = 10*np.eye(10,dtype=int) - np.ones((10,10),dtype=int)
    assert np.array_equal(contrast10@contrast10, 10*contrast10)
    common6 = np.ones((6,6), dtype=int)
    # On the six preserving faces the two idempotents are J/6 and I-J/6.
    assert np.array_equal(common6@common6,6*common6)
    t = Fraction(2,5)
    for h in LINES:
        preserving = [index for index,pair in enumerate(pairs)
                      if np.array_equal(pair @ gamma[h] @ pair.T,gamma[h])]
        assert preserving == [index for index,ij in enumerate(faces) if h not in ij]
        face_return10 = contrast10[np.ix_(preserving,preserving)]
        assert np.array_equal(face_return10,10*np.eye(6,dtype=int)-common6)
        # A record of the individual middle face removes its interference
        # with the other five surviving faces at the third comparison.
        coherent_third = np.linalg.matrix_power(face_return10, 3).diagonal()
        recorded_third = face_return10.diagonal() @ (face_return10 ** 2)
        for coherent, recorded in zip(coherent_third, recorded_third):
            assert Fraction(int(coherent), 1000) == Fraction(211, 250)
            assert Fraction(int(recorded), 1000) == Fraction(387, 500)
        # Keep the complementary outputs coherently to check the distinct
        # unitary reading. Here U5 = 5(2P-I)(2Q-I) has integer entries.
        signs_p = np.full(10,-1,dtype=int)
        signs_p[preserving] = 1
        unitary5 = signs_p[:,None]*(contrast10-5*np.eye(10,dtype=int))
        assert np.array_equal(unitary5.T@unitary5,25*np.eye(10,dtype=int))
        assert all(unitary5[index,index] == 4 for index in preserving)
        assert all((unitary5@unitary5)[index,index] == 17 for index in preserving)
    # For a zero-sum dipole the Green field at s=-1 has denominator 5*9.
    s = -1
    green_den = (4-s)*(8-s)
    green_num = (7-s)*I16 + adjacency
    # Each contraction column is four times its amplitude, as in the text.
    for o in POINTS:
        own = np.r_[o,targets[o]]
        exchange = np.ones(16,dtype=int)
        exchange[own] = -1
        columns = np.column_stack((np.ones(16,dtype=int),-exchange,-4*I16[:,o]))
        assert np.array_equal(columns.T@columns, 4*(5*np.eye(3,dtype=int)-1))
        direction = (adjacency-I16)[:,o]
        assert np.array_equal(columns.sum(axis=1),2*direction)
        assert direction@direction == 6 and direction[o] == -1
        material10 = 10*I16 - np.outer(direction,direction)
        relative_signs = direction[own]
        material_on_six = material10[np.ix_(own,own)]*np.outer(relative_signs,relative_signs)
        assert np.array_equal(material_on_six,face_return10)
        opposites = [targets[targets[o,i],j] for i,j in faces]
        assert all(direction[f] == 0 for f in opposites)
        dipoles = I16[:,opposites] - I16[:,o,None]
        fields = green_num @ dipoles
        assert np.array_equal(((5-s)*I16-adjacency) @ fields, green_den*dipoles)
        # Directly multiply the two distinct returns before comparing with
        # the spectrum. Object integers keep the higher powers exact.
        mat_power = I16.astype(object)
        face_power = np.eye(6,dtype=object)
        for m in range(13):
            expected = (5+t**m)/6
            assert Fraction(int(mat_power[o,o]),10**m) == expected
            assert all(Fraction(int(x),10**m)==expected for x in face_power.diagonal())
            for dipole, field in zip(dipoles.T, fields.T):
                change = int(dipole@mat_power@dipole)-2*10**m
                assert Fraction(change,10**m)==expected-1
                loss = 10**m*int(field@field) - int(field@mat_power@field)
                assert Fraction(loss, 10**m * green_den**2) == (1-expected)/(8-s)**2
            mat_power = mat_power @ material10
            face_power = face_power @ face_return10
    assert (5+t)/6 == Fraction(9,10) and (5+t*t)/6 == Fraction(43,50)
    print("  All five held lines and all 16 material origins yield the same positive")
    print("  transmission moments (5+(2/5)^m)/6; first two are 9/10 and 43/50.")
    print("  Each propagated dipole loses (1-C_m)/(8-s)^2 at s=-1, for m=0,...,12.")


def cycles_and_triangles(gamma, adjacency):
    """Exact tests in the faithful signed-word representation of the Clifford
    algebra (four copies of the four-dimensional representation over C)."""
    A = sum(gamma)
    assert np.array_equal(A@A,5*I16)
    for h,a,b,c,d in permutations(LINES):
        def based_loop(i,j):
            return (I16+gamma[h]@gamma[i]-gamma[h]@gamma[j]-gamma[i]@gamma[j])/2
        rotation = based_loop(a,b) @ based_loop(c,d)
        G = 2*gamma[h]-A
        orientation = np.trace(gamma[h]@gamma[a]@gamma[b]@gamma[c]@gamma[d])/16
        orbit = sum(np.linalg.matrix_power(rotation,r) @ gamma[h]
                    @ np.linalg.matrix_power(rotation.T,r) for r in range(5))
        assert np.array_equal(orbit,G)
        assert np.array_equal(np.linalg.matrix_power(rotation,5),-I16)
        assert np.array_equal(orientation*(rotation+rotation.T+rotation@rotation
                                            +rotation.T@rotation.T),G)
        assert np.array_equal(G*G,adjacency)  # elementwise squared amplitudes
    print("  120 ordered five-cycles recover the five graph exits (exact dyadic entries).")
    # The complementary binary outcome after two marks reads the indefinite
    # tangent form. The signed-word representation has four spinor copies.
    for h, k in permutations(LINES, 2):
        other = next(line for line in LINES if line not in (h, k))
        quarter = (I16+1j*gamma[k])/sqrt(2)
        assert np.allclose(quarter @ quarter, 1j*gamma[k], atol=1e-15)
        directions = [gamma[k], gamma[other], (gamma[k]+gamma[other])/sqrt(2)]
        for u in directions:
            for v in directions:
                p_minus = np.trace((I16-v) @ gamma[k] @ (I16+u) @ gamma[k])/32
                compact = np.trace(u @ v)/16
                projections = np.trace(u @ gamma[k])*np.trace(v @ gamma[k])/16**2
                assert abs(2*p_minus-1-(compact-2*projections)) < 1e-14

    # Integer representation of sqrt(5): D^2 = 5 I_2. X_i = 10 P_i and
    # K_ij = 100 P_i gamma_i gamma_j P_i have entries in Z[sqrt(5)].
    # Embedding that ring makes the two triangle tests plain integer equalities.
    D = np.array([[0,5],[1,0]],dtype=np.int64)
    identity = np.eye(32,dtype=np.int64)
    I2 = np.eye(2,dtype=np.int64)
    p, q = 3/5, sqrt(3/5)
    fan_errors = []
    fan_count = 0
    for branch in (1,-1):
        directions = [2*g-A for g in gamma]
        X = [5*identity + branch*np.kron(g,D) for g in directions]
        K = {(i,j): X[i]@np.kron(gamma[i]@gamma[j],I2)@X[i]
             for i,j in permutations(LINES,2)}
        for i,j in permutations(LINES,2):
            assert np.array_equal(X[i]@X[j]@X[i],60*X[i])
            assert np.array_equal(K[i,j]@K[i,j],-600*X[i])
            loop_difference = np.zeros_like(identity)
            for k in set(LINES)-{i,j}:
                triangle = X[i]@X[j]@X[k]@X[i]
                loop_difference += triangle-X[i]@X[k]@X[j]@X[i]
                # This is 4 sqrt(p) W_ijk = 3P_i + sqrt(p)(J_ij-J_ik)
                #                          - J_ij J_ik, with denominators cleared.
                pair_product = 1800*X[i]+60*(K[i,j]-K[i,k])-K[i,j]@K[i,k]
                assert np.array_equal(4*triangle,pair_product)
                # Dividing this trace by 8 (multiplicity), 100^2 (scaling)
                # and p gives tr_4(J_ij J_ik)=2/3.
                assert np.trace(K[i,j]@K[i,k]) == 32000
            # The reversed triangles give the current at their common base.
            assert np.array_equal(loop_difference,120*K[i,j])
        for i in LINES:
            assert not np.any(sum(K[i,j] for j in LINES if j!=i))
        P = [(I16+branch*g/sqrt(5))/2 for g in directions]
        U = {(i,j):P[i]@P[j]/q for i,j in permutations(LINES,2)}
        J = {(i,j):P[i]@gamma[i]@gamma[j]@P[i]/q for i,j in permutations(LINES,2)}
        # The corner j -> i sits at one point x. The five-turn detour around
        # each hexagon excludes x, even though line names repeat halfway.
        c = (3*p-1)/(2*q**3)
        for i, j in permutations(LINES, 2):
            detours = np.zeros_like(P[i])
            for k in set(LINES)-{i, j}:
                ring = (i, k, j)*2
                positions = [np.zeros(5, dtype=int)]
                for n, letter in enumerate(ring):
                    step = np.zeros(5, dtype=int)
                    step[letter] = (-1)**n
                    positions.append(positions[-1]+step)
                assert len({tuple(x) for x in positions[:-1]}) == 6
                assert not np.any(positions[-1])
                detour = P[i]
                carried = P[i]
                bare = I16
                for former, latter in zip(ring, ring[1:]):
                    detour = U[latter, former] @ detour
                detours += detour
                # Start just after the chosen turn. Return on the same line.
                for letter in ring[1:]+(i,):
                    bare = gamma[letter] @ bare
                    at_arrival = bare @ P[letter] @ bare.T
                    carried = at_arrival @ gamma[letter] @ carried / q
                assert np.array_equal(bare, -I16)
                assert np.allclose(carried, -U[i, j] @ detour, atol=2e-14, rtol=0)
            local = gamma[i] @ gamma[j] @ P[i]
            assert np.allclose((9/13)*(detours-2*c*local), U[j, i], atol=2e-14, rtol=0)
            # Fix both last lines j,i. Each of the three loop words (k,j,i)^2
            # can be repeated. The multiplicity of the doublet here is four.
            loops = [np.linalg.matrix_power(U[i,j] @ U[j,k] @ U[k,i], 2)
                     for k in set(LINES)-{i, j}]
            for first, second in combinations(loops, 2):
                bracket = first @ second-second @ first
                assert abs(np.trace(first)/8-13/27) < 2e-14
                assert abs(-np.trace(bracket @ bracket)/8-409600/177147) < 2e-13
        # U_ab maps b to a. Multiplying consecutive based triangles cancels
        # U_vi U_iv = P_v. Evaluate every fan in both directions.
        for i in LINES:
            rest = [j for j in LINES if j!=i]
            for length in (4,7,16,33):
                middle = [rest[k % 4] for k in range(length-1)]
                for order in (middle,middle[::-1]):
                    loop = [i]+order+[i]
                    direct = P[i]
                    for a,b in zip(loop,loop[1:]):
                        direct = direct@U[a,b]
                    fan = P[i]
                    for j,k in zip(order,order[1:]):
                        reconstructed = (3*P[i]+q*(J[i,j]-J[i,k])-J[i,j]@J[i,k])/(4*q)
                        fan = fan@reconstructed
                    fan_errors.append(np.max(np.abs(direct-fan)))
                    fan_count += 1
    assert max(fan_errors) < 2e-13
    print("  Both branches: 40 pair currents from reversed loops; all 120 ordered")
    print("  triangles reconstructed from their two currents, exact integer equalities.")
    print("  On both standing doublets, three lifted hexagons recover every individual turn.")
    print(f"  {fan_count} loop fans of lengths 4, 7, 16, 33: max entry error {max(fan_errors):.2g}.")


def propagation(matrix, targets):
    """Independent two-sheet transfer and the return scale of a marked turn."""
    B = matrix.T  # column convention for propagated amplitudes
    eigenvalues = np.linalg.eigvals(B)
    assert sum(abs(eigenvalues-4)<1e-9)==1
    assert max(abs(v) for v in eigenvalues if abs(v-4)>1e-9) < 2+1e-7
    print("  Uniform stationary branch: u=(1,-i,-1,+i)/4 for d=0,1,2,3.")
    # The simplex Gram matrix (5I-J)/5 is the identity on zero-sum momenta.
    # |Z| = 5 - eps^2 |p|^2/2 + O(eps^4). At (lambda,|Z|)=(4,5),
    # differentiation of lambda^2-|Z|lambda+4=0 gives d lambda/d|Z|=4/3.
    five_gram = 5*np.eye(5,dtype=np.int64)-np.ones((5,5),dtype=np.int64)
    assert np.array_equal(five_gram@five_gram,5*five_gram)
    curvature = Fraction(4,2*4-5)/2
    assert curvature == Fraction(2,3) and curvature/4 == Fraction(1,6)
    # In the zero-sum chart of the five simplex directions, xi_j = p.v_j
    # satisfies sum(xi)=0 and sum(xi^2)=|p|^2. Test the actual 160-flag action.
    patterns = ([1,-1,0,0,0],[1,2,-3,4,-4])
    mu = 0.5
    curvature_errors = []
    max_error = 0.0
    for pattern in patterns:
        xi = np.array(pattern,dtype=float)/np.linalg.norm(pattern)
        assert abs(sum(xi)) < 1e-15
        errors = []
        for eps in (1/8,1/16,1/32,1/64,1/128):
            w = np.exp(1j*eps*xi)
            Z = sum(w)
            lam = (abs(Z)+sqrt(abs(Z)**2-16))/2
            y0,y1 = lam*Z,lam*lam+4
            left = np.tile((lam*w*y1-y0)/(lam**2-1),16)
            right = np.tile((lam*w.conj()*y0-y1)/(lam**2-1),16)
            error = max(max(abs(np.tile(w,16)*(B@right)-lam*left)),
                        max(abs(np.tile(w.conj(),16)*(B@left)-lam*right)))
            max_error = max(max_error,error)
            u = 1/4-eps**2*mu**2/24
            errors.append(abs(6*(1-u*lam)/eps**2-(1+mu**2)))
        assert all(b < 0.27*a for a,b in zip(errors,errors[1:]))
        curvature_errors.append(errors[-1])
    assert max_error < 1e-12 and max(curvature_errors) < 6e-5
    # Mark the turn k=1 -> h=0 at the origin. Stop on that transition only.
    # F_e(z) = z[(I-zK)^-1 exit]_post. Its derivative at 1 is the expected
    # first recurrence time of that turn, which multiplies its simple pole.
    pre, post = 1,5*targets[0,0]
    K = matrix.astype(float)/4
    assert K[pre,post] == 1/4
    K[pre,post] = 0
    system = np.eye(len(K))-K
    absorption = np.zeros(len(K))
    absorption[pre] = 1/4
    return_probability = np.linalg.solve(system,absorption)
    duration = np.linalg.solve(system,np.ones(len(K)))
    assert max(abs(return_probability-1)) < 2e-13 and abs(duration[post]-320)<1e-10
    # Sum the actual rewards up to the first recurrence, independently of
    # the combinatorial count. Columns 0,5,... are departures along h=0.
    reward = 6 + matrix[:,::5].sum(axis=1)/4
    reward[:5] = 0
    reward[post] = 0
    round_count = np.linalg.solve(system,reward)[post]
    assert abs(round_count-1836) < 1e-9
    assert abs(round_count/duration[post]-1836/320) < 1e-12
    print(f"  Two-sheet root lambda=4-2|eps p|^2/3+O(eps^4): max eigenvector residual {max_error:.2g}.")
    print(f"  Limiting symbol mu^2+|p|^2: largest error at eps=1/128 is {max(curvature_errors):.2g}.")
    print(f"  A marked turn returns with probability 1 and mean duration {duration[post]:.9f}.")
    print(f"  Elementary pole slope {1/duration[post]:.9f}, mean count on its own return {round_count:.9f}.")


def check_displacement_projection(targets, adjacency, plain):
    """Count actual directed paths and solve on a periodic displacement cover."""
    # n_5 is determined by the sheet and the first four signed step counts.
    # These even periods retain both sheets and two translates per sheet
    # over each internal record. The first coordinate names the actual h line.
    periods = (4, 2, 2, 2)
    sites = list(product((0, 1), product(*(range(p) for p in periods))))
    index = {site: i for i, site in enumerate(sites)}
    nsites = len(sites)
    lifted = np.empty((nsites, 5), dtype=int)
    fold = np.empty(nsites, dtype=int)
    for i, (sheet, n) in enumerate(sites):
        x = 0
        for line, count in enumerate((*n, sheet-sum(n))):
            if count % 2:
                x = targets[x, line]
        fold[i] = x
        for line in LINES:
            next_n = tuple((value+(1-2*sheet)*(line == k)) % periods[k]
                           for k, value in enumerate(n))
            lifted[i, line] = index[1-sheet, next_n]
    assert np.all(np.bincount(fold) == 4)

    # Each column starts at a different lifted site. Retain the final incoming
    # line, sum its true positions, and compare the independent flag recurrence.
    starts = np.arange(nsites)
    paths = np.zeros((nsites, 5, nsites), dtype=np.int64)
    folded_paths = np.zeros((targets.size, nsites), dtype=np.int64)
    for line in LINES:
        paths[lifted[:, line], line, starts] = 1
        folded_paths[5*targets[fold, line]+line, starts] = 1
    for length in range(1, 9):
        counts = np.zeros((len(POINTS), 5, nsites), dtype=np.int64)
        np.add.at(counts, fold, paths)
        assert np.array_equal(counts.reshape(folded_paths.shape), folded_paths)
        assert np.all(paths.sum(axis=(0, 1)) == 5*4**(length-1))
        all_lines = paths.sum(axis=1)
        paths = np.stack([(all_lines-paths[:, line])[lifted[:, line]]
                          for line in LINES], axis=1)
        folded_paths = plain.T @ folded_paths

    # hk and abc terminate at different physical sites over the same F.
    # Solve both dipoles at s=-1, then compare single sites and whole fibres.
    origin = index[0, (0, 0, 0, 0)]
    ends = [lifted[lifted[origin, 0], 1], lifted[lifted[lifted[origin, 2], 3], 4]]
    assert sites[ends[0]][0] != sites[ends[1]][0] and fold[ends[0]] == fold[ends[1]]
    source = np.zeros((nsites, 2), dtype=np.int64)
    source[origin, :] = -1
    source[ends, [0, 1]] = 1
    lifted_adjacency = np.zeros((nsites, nsites), dtype=np.int64)
    lifted_adjacency[starts[:, None], lifted] = 1
    numerator, denominator = certified_solution(
        6*np.eye(nsites, dtype=np.int64)-lifted_adjacency, source, 10**7)
    projected = np.zeros((len(POINTS), 2), dtype=object)
    np.add.at(projected, fold, numerator)
    b = I16[:, fold[ends[0]]]-I16[:, 0]
    for col in range(2):
        assert np.array_equal((6*I16-adjacency) @ projected[:, col], denominator*b)
        assert Fraction(int(b @ projected[:, col]), denominator) == Fraction(16, 45)
    assert np.array_equal(projected[:, 0], projected[:, 1])
    assert numerator[ends[0], 0] != numerator[ends[0], 1]
    # Both ends of the mobile turn use the same dipole. On every starting
    # lift its response summed over all final copies is H(-1), even though
    # its return to the original site depends on the word.
    turn_sites = np.flatnonzero(fold == 0)
    covered_operator = 6*np.eye(nsites, dtype=np.int64)-lifted_adjacency
    for word, expected_local in [
        ((0, 1), Fraction(71368, 185535)),
        ((2, 3, 4), Fraction(111704, 291555))
    ]:
        terminal = turn_sites.copy()
        for line in word:
            terminal = lifted[terminal, line]
        dipoles = np.zeros((nsites, len(turn_sites)), dtype=np.int64)
        columns = np.arange(len(turn_sites))
        dipoles[turn_sites, columns], dipoles[terminal, columns] = -1, 1
        potentials, scale = certified_solution(covered_operator, dipoles, 10**7)
        response = dipoles.T @ potentials
        assert np.array_equal(response, response.T)
        assert all(Fraction(int(v), scale) == expected_local for v in response.diagonal())
        assert all(Fraction(int(v), scale) == Fraction(16, 45) for v in response.sum(axis=1))
    print("  64 lifted sites: all directed path counts through eight steps fold exactly.")
    print("  Both spatial dipoles give H(-1)=16/45 on fibres and differ at a fixed site.")


def verify_mutual_turn_fields(targets, laplacian, pole, a, turn_residue):
    """Each matched turn both emits and receives the same endpoint difference."""
    ones = np.ones_like(laplacian)
    greens = []
    for screening in (0, 1, 4):
        # At zero all sources have sum zero; lift the constant eigenvalue.
        operator = laplacian + screening*I16 + (ones if screening == 0 else 0)
        numerator, scale = certified_solution(operator, I16, 10000)
        greens.append((screening, numerator, scale))
    pole_green = np.linalg.solve(laplacian-pole*I16+ones, I16)
    sites = np.arange(16)
    for h, k in permutations(LINES, 2):
        opposite = targets[targets[:, h], k]
        dipoles = I16[:, opposite] - I16
        others = [j for j in LINES if j not in (h, k)]
        for screening, inverse, scale in greens:
            field = inverse@dipoles
            mutual = dipoles.T@field
            assert np.array_equal((laplacian+screening*I16)@field, scale*dipoles)
            assert np.array_equal(mutual, mutual.T) and np.array_equal(mutual, -2*field)
            assert np.all((mutual == 0).sum(axis=0) == 8)
            diagonal = mutual.diagonal()
            denominator = (4+screening)*(8+screening)
            assert np.all(denominator*diagonal == 2*(7+screening)*scale)
            assert np.all(mutual[opposite, sites] == -diagonal)
            assert np.all(mutual[targets[:, [h, k]], sites[:, None]] == 0)
            assert np.all(denominator*mutual[targets[:, others], sites[:, None]] == 2*scale)
            assert np.all(denominator*mutual[targets[opposite][:, others], sites[:, None]] == -2*scale)
            if screening == 0:
                assert np.all(112*mutual[targets[:, others], sites[:, None]]**2 == scale*diagonal[:, None])
        at_pole = dipoles.T @ pole_green @ dipoles
        cross = at_pole[targets[:, others], sites[:, None]]
        assert np.allclose(7-at_pole.diagonal()[:, None]/cross, pole, rtol=0, atol=3e-14)
        reconstructed = 1/(1+a**6*(at_pole**2).sum(axis=0)/4)
        assert np.allclose(reconstructed, turn_residue, rtol=0, atol=3e-15)
    print("  Mutual turn fields reconstruct all 16 vertex amplitudes for all 320 turns; "
          "their squared sum recovers the independently diagonalized pole residue.")


def check_sourced_passages(targets, adjacency):
    """Start the four-departure walk at each endpoint, then read its potential."""
    edges = [(x, y) for x in POINTS for y in targets[x]]
    index = {edge: i for i, edge in enumerate(edges)}
    reverse = [index[y, x] for x, y in edges]
    send = np.zeros((len(edges), len(POINTS)))
    receive = np.zeros((len(POINTS), len(edges)), dtype=np.int64)
    continue_walk = np.zeros((len(edges), len(edges)))
    for i, (x, y) in enumerate(edges):
        send[i, x] = 1/5
        receive[y, i] = 1
        for w in targets[x]:
            if w != y:
                continue_walk[i, index[w, x]] = 1/4
    assert np.all(continue_walk.sum(axis=0) == 1)
    laplacian = 5*I16 - adjacency
    for z in (0.25, 0.7, 0.97):
        passage = np.linalg.solve(np.eye(len(edges)) - z*continue_walk, send)
        arrivals = receive @ passage
        potential = (4*I16/5 + z*arrivals)/(4-z)
        net = passage - passage[reverse]
        assert np.allclose(net, [potential[x]-potential[y] for x, y in edges],
                           atol=5e-14, rtol=0)
        field = 5*z*potential/(4+z)
        s = 5 - 4/z - z
        assert np.allclose((laplacian-s*I16) @ field, I16, atol=2e-13, rtol=0)

    # At unit step weight the Fourier weights of this dipole have denominator
    # 32. Integer current differences certify the flux and its squared norm.
    for o in POINTS:
        for h, k in permutations(LINES, 2):
            far = targets[targets[o, h], k]
            dipole = I16[:, far] - I16[:, o]
            potential32 = (7*I16+adjacency) @ dipole
            net32 = np.array([potential32[x]-potential32[y] for x, y in edges])
            assert np.array_equal(laplacian @ potential32, 32*dipole)
            assert np.array_equal(-receive @ net32, 32*dipole)
            assert int(net32 @ net32) == 2*32**2*7//16
    print("Directed passage resolvents recover all 16 unit sources.")
    print("For all 320 charged turns, unit flux and current energy 7/16 hold exactly.")
    # Feed the two-end field back into a single turn. This version reads the
    # directed paths without using eigenvalues or a measured energy scale.
    dipole = I16[:, targets[targets[0, 0], 1]] - I16[:, 0]
    for z in (Fraction(1, 2), Fraction(9, 10), Fraction(99, 100)):
        spectral = 5-4/z-z
        first_return = z**4*(1+z)/(16-8*z-3*z**2-3*z**3)
        potential = ((7-spectral)*dipole + adjacency@dipole)/((4-spectral)*(8-spectral))
        assert np.array_equal((laplacian-spectral*I16)@potential, dipole)
        assert dipole@potential == (z*z-first_return)/(2*z*(1-first_return))
    print("  The screened endpoint field agrees with the first-return quotient at three rational z.")
    remove_uniform = np.ones_like(continue_walk)/len(edges)
    a = 5/38
    shift = 0.0
    for _ in range(3):
        z = 8/(5-shift+sqrt((5-shift)**2-16))
        passage = np.linalg.solve(np.eye(len(edges))-z*continue_walk+remove_uniform,
                                  send @ dipole)
        field = (5*z/((4+z)*(4-z)))*(4*dipole/5+z*(receive @ passage))
        shift = -a**5 - a**6*(dipole @ field)
    block = np.block([[np.array([[-a**5]]), (a**3*dipole)[None, :]],
                      [(a**3*dipole)[:, None], laplacian]])
    assert abs(shift-np.linalg.eigvalsh(block)[0]) < 1e-14
    assert abs(shift+a**5+a**6*(1.5/(4-shift)+0.5/(8-shift))) < 1e-18
    print(f"  Charged binding shift from directed passages alone: {shift:.18f}.")


def verify_carried_electric_charge(gamma, targets):
    """Transport the actual charged coherence and compare phases on its two arms."""
    transport = {}
    occupancy = np.zeros((16, 5), dtype=int)
    for size in (0, 2, 4):
        for lines in combinations(LINES, size):
            site, word = 0, I16
            for line in lines:
                site, word = targets[site, line], gamma[line] @ word
            transport[site] = word
            occupancy[site, list(lines)] = 1
    three_q = occupancy @ np.array([0, 3, -1, -1, -1])
    charges = np.diag(three_q)
    origin, incoming, far = I16[:, 0], I16[:, targets[0, 0]], I16[:, targets[targets[0, 0], 1]]
    transfer = np.outer(far, (origin-incoming)/sqrt(2))
    for site, word in transport.items():
        local_q = word @ charges @ word.T
        mode = word @ transfer @ word.T
        assert np.allclose(local_q@mode-mode@local_q, 3*mode, rtol=0, atol=1e-15)
        for j in LINES:
            neighbour = targets[site, j]
            other = transport[neighbour]
            continued = gamma[j] @ word
            assert np.array_equal(continued, other) or np.array_equal(continued, -other)
            next_q = other @ charges @ other.T
            assert np.array_equal(next_q @ gamma[j], gamma[j] @ local_q)
            phase = 0.2*(j+1) - 0.07*site
            link = np.diag(np.exp(1j*phase*np.diag(next_q)/3)) @ gamma[j]
            assert np.allclose(link@mode@link.conj().T, np.exp(1j*phase)*(other@transfer@other.T),
                               rtol=0, atol=1e-15)

    weights = np.column_stack((1-2*occupancy[:, 1], 1-2*occupancy[:, 2:].sum(axis=1)/3))
    # Apply different phases at the two ends of each step of an actual
    # recurrence. A change of frame uses the same phase at each shared site.
    word = [1, 0, 1, 2, 1, 2, 1, 0]
    frame = np.sin(0.61*np.arange(len(word)+1))
    for mismatches in (np.zeros(len(word)), 0.23*np.cos(np.arange(len(word)))):
        matrix, phases, site = I16, np.zeros(2), 0
        for r, j in enumerate(word):
            end = targets[site, j]
            left, right = frame[r+1]+mismatches[r], frame[r]
            matrix = (np.exp(1j*left*three_q/3)[:, None]*gamma[j]
                      * np.exp(-1j*right*three_q/3)[None, :]) @ matrix
            phases += left*weights[end] - right*weights[site]
            site = end
        assert site == 0
        overlap = np.vdot(transfer, matrix @ transfer @ matrix.conj().T)
        assert abs(overlap-np.exp(1j*phases).mean()) < 1e-15
        if not mismatches.any():
            assert np.allclose(phases, frame[-1]-frame[0], rtol=0, atol=1e-15)
        else:
            assert abs(phases[1]-phases[0]) > 0.01
    print("  All 80 carried electric links act with unit charge; independent phase marks resolve both arms.")
    return weights


def verify_electric_edges(targets, arm_weights):
    """Sum the finite-momentum vertex on a recurrent turn from actual directed steps."""
    sheet, point, last = np.indices((2, 16, 5)).reshape(3, -1)
    n = len(sheet)
    h, k = 0, 1
    lines = np.array([[j for j in LINES if j != i] for i in last])
    sign = 1-2*sheet
    next_sheet = np.broadcast_to((1-sheet)[:, None], lines.shape)
    end = 80*next_sheet + 5*targets[point[:, None], lines] + lines
    hit = (point[:, None] == 0) & (last[:, None] == k) & (lines == h)
    rows = np.broadcast_to(np.arange(n)[:, None], lines.shape)
    start = np.array([5*targets[0, h]+h, 80+5*targets[0, h]+h])
    select = np.eye(n)[start]
    arm = arm_weights[targets[point, h]]

    def split(weights):
        live = np.zeros((n, n), dtype=weights.dtype)
        stop = np.zeros((n, 2), dtype=weights.dtype)
        live[rows[~hit], end[~hit]] = weights[~hit]
        stop[rows[hit], next_sheet[hit]] = weights[hit]
        return live, stop

    def step(z, p):
        return z*np.exp(1j*sign[:, None]*p[lines])/4

    def currents(z, p, q):
        live, stop = split(step(z, p))
        shifted, terminal = split(step(z, p+q))
        after = np.linalg.solve(np.eye(n)-live, stop)
        before = np.linalg.solve((np.eye(n)-shifted).T, select.T).T
        difference = before@terminal-select@after
        for charge in arm.T:
            link = shifted*charge[None, :]-charge[:, None]*live
            mark = terminal-charge[:, None]*stop
            assert np.allclose(before@(link@after+mark), difference, atol=2e-13, rtol=0)
        midpoint = sign[:, None]*step(z, p+q/2)
        vertex = []
        for j in LINES:
            link, mark = split(midpoint*(lines == j))
            vertex.append(before@(link@after+mark))
        divergence = np.einsum('j,jab->ab', 2j*np.sin(q/2), vertex)
        assert np.allclose(divergence, difference, rtol=0, atol=2e-13)
        return np.array(vertex)

    p = np.array([0.11, -0.17, 0.24, -0.09, -0.09])
    q = np.array([0.44, 0.21, -0.37, 0.14, -0.42])
    for z in (0.65, 0.96, 1.0):
        currents(z, p, q)

    # An independent finite difference on a four-period spatial phase.
    # Vary real sine and cosine link phases and sum whole words up to length
    # 100. Their remaining weight is at most 0.65**100.
    harmonic = np.array([1, -1, 0, 0, 0])
    q = np.pi*harmonic/2
    p = -q/2
    polarization = np.array([1, 1, 0.4, -0.7, 0.2])
    assert abs(polarization@np.sin(q/2)) < 1e-15
    reference = np.einsum('j,jab->ab', polarization, currents(0.65, p, q))
    level = np.arange(4)[:, None, None]
    advance = sign[:, None]*harmonic[lines]
    destination = (((level+advance) % 4)*n+end).reshape(4*n, 4)
    midpoint = np.pi*(level+advance/2)/2
    perturbation = sign[:, None]*polarization[lines]

    def finite_mark(mark):
        weights = step(0.65, p)*np.exp(1j*mark*perturbation)
        finish = ((weights*hit)[..., None]*np.eye(2)[next_sheet]).sum(axis=2).reshape(4*n, 2)
        live = (weights*~hit).reshape(4*n, 4, 1)
        total = np.zeros((4*n, 2), complex)
        for _ in range(100):
            total = finish+(live*total[destination]).sum(axis=1)
        return total[start]

    eta = 1e-5
    def derivative(profile):
        return (finite_mark(eta*profile)-finite_mark(-eta*profile))/(2j*eta)

    direct = derivative(np.cos(midpoint)) + 1j*derivative(np.sin(midpoint))
    assert np.max(abs(reference)) > 1e-3
    assert np.allclose(reference, direct, rtol=0, atol=2e-11)
    print("  Five finite-momentum electric currents obey the two-sheet Ward identity; "
          f"transverse finite-difference error {np.max(abs(reference-direct)):.2g}.")

    # Exact coefficient of the antisymmetric linear term in symmetric momenta.
    # First solve for the remaining displacement, then for its oriented area.
    live, _ = split(np.ones_like(lines))
    system = 4*np.eye(n, dtype=np.int64)-live
    increments = sign[:, None, None]*np.eye(5, dtype=np.int64)[lines]
    projection5 = 5*np.eye(5, dtype=np.int64)-1
    plane5 = np.outer(projection5[:, h], projection5[:, k])
    for at_junction, coefficient in ((False, 2), (True, 8)):
        counted = increments*(~hit)[..., None] if at_junction else increments
        mean, scale = certified_solution(system, counted.sum(axis=1), 100000)
        products = increments[:, :, :, None]*mean[end][:, :, None, :]
        wedge_sum = ((products-products.swapaxes(2, 3))*(~hit)[..., None, None]).sum(axis=1)
        area, area_scale = certified_solution(system, wedge_sum.reshape(n, 25).astype(np.int64), 100000)
        total = area[start].sum(axis=0).reshape(5, 5)
        if at_junction:
            initial_step = -sign[start, None]*np.eye(5, dtype=np.int64)[h]
            boundary = initial_step.T @ mean[start]
            total += area_scale*(boundary-boundary.T)
        assert np.array_equal(9*projection5@total@projection5,
                              -4*coefficient*scale*area_scale*(plane5-plane5.T))
    print("  Mean oriented area in d_h wedge d_k units: -2/9 after departure, -8/9 between junctions.")


def verify_marked_step(matrix):
    """Fourier transform at the marked step of an original first return.

    Each arrival j in an excursion of length L contributes z**L exp(i p X_j).
    Divide the mean sum by 16. The current sheet gives the sign of the next
    displacement. The wave vector has unit direction (4,-1,-1,-1,-1)/sqrt(20)
    in the simplex coordinates. The reversed initial sheet gives the conjugate.
    """
    raw = np.asarray(matrix, dtype=np.int64)
    assert raw.shape == (80, 80) and np.all(raw >= 0) and np.all(raw.sum(axis=1) == 4)
    outside = np.arange(80) >= 5
    eye = np.eye(80, dtype=np.int64)
    one = np.ones(80, dtype=np.int64)
    direction = np.tile([4, -1, -1, -1, -1], 16)
    step = raw / 4
    killed = step * outside

    def transform(z, p, check_series=False):
        # Once the marked step is reached, only the unmarked duration remains.
        end = np.linalg.solve(eye - z*killed, z*(step @ (~outside)))
        continuation = np.where(outside, end, 1)
        forward = z*step*np.exp(1j*p*direction/np.sqrt(20))
        live = forward * outside
        direct = forward @ continuation
        # Positive-sheet and negative-sheet remainders are complex conjugates.
        visits = np.linalg.solve(eye - live @ live.conj(),
                                 direct + live @ direct.conj())
        value = visits[:5].mean()/16
        if check_series:
            # Independent sum by the actual index of the marked step.
            paths = np.zeros(80, dtype=complex)
            paths[:5] = 1/5
            total = 0j
            for j in range(64):
                arrived = paths @ (forward if j % 2 == 0 else forward.conj())
                total += arrived @ continuation
                paths = arrived * outside
            assert abs(total/16 - value) < 2e-14
        return value

    separations = np.array([1, 1, 1, 2, 2, 3, 16, 17, 18, 19])
    log_weight = (9/4000)*separations/4
    z_weak = (10/np.sqrt(np.exp(log_weight).sum()*np.exp(-log_weight).sum()))**1.5
    for z in (0.5, z_weak, 1):
        assert abs(transform(z, 0) - z*ordinary_derivative(z)/16) < 2e-13
    transform(0.5, 0.7, check_series=True)

    def exact_solve(system, rhs):
        # Reconstruct rational entries, then verify all 80 original equations.
        approx = np.linalg.solve(system, np.asarray(rhs, dtype=float))
        out = np.array([Fraction(float(x)).limit_denominator(10**6)
                        for x in approx], dtype=object)
        assert np.array_equal(system.astype(object) @ out, rhs)
        return out

    # At z=1 the three recursions count visits and their first two moments.
    # The next sheet reverses the first moment. The killed matrix has spectral
    # radius below four because all flags can reach the absorbing point.
    interior = raw * outside
    even = 4*eye - interior
    odd = 4*eye + interior
    visits = exact_solve(even, 4*one)
    future = one + outside*visits
    first = exact_solve(odd, (raw*direction) @ future)
    rhs = (raw*direction**2) @ future - 2*(raw*direction) @ (outside*first)
    second = exact_solve(even, rhs)
    assert sum(visits[:5])/5 == 16
    # Average over the five arrivals, divide by N and the squared norm 20.
    # Permutation symmetry makes this second moment scalar on the four-plane.
    moment = sum(second[:5])/(5*16*20)
    assert moment == Fraction(193, 45)
    print(f"  First-return marked step: W(0)={transform(z_weak, 0).real:.12f}, "
          f"isotropic second moment at z=1 is {moment}.")


def verify_covariant_current(targets):
    """Two noncommuting colour rotations carry a single source to the far end."""
    eye = np.eye(3, dtype=np.int64)
    u = np.array([[0,-1,0], [1,0,0], [0,0,1]])
    v = np.array([[1,0,0], [0,0,-1], [0,1,0]])
    assert np.any(u@v != v@u)
    via = targets[0,0]
    far = targets[via,1]
    links = {(0,via): u, (via,0): u.T, (via,far): v, (far,via): v.T}
    source = np.zeros((16,3), dtype=np.int64)
    source[0] = [-1,0,0]
    source[far] = -(u@v).T @ source[0]
    assert np.any(source[far] != -(v@u).T @ source[0])

    # On so(3) a commutator is a cross product and conjugation is a rotation.
    # At s=-1 the diagonal 6I strictly dominates the five orthogonal neighbours.
    system = np.zeros((16,3,16,3), dtype=np.int64)
    for x in POINTS:
        system[x,:,x,:] = 6*eye
        for y in targets[x]:
            system[x,:,y,:] = -links.get((x,y),eye)
    field, scale = certified_solution(system.reshape(48,48), source.ravel(), 100000)
    field = field.reshape(16,3)
    currents = {}
    for x in POINTS:
        for y in targets[x]:
            currents[x,y] = np.cross(links.get((x,y),eye) @ field[y], field[x])
        flux = sum(currents[x,y] for y in targets[x])
        assert np.array_equal(flux, scale*np.cross(field[x], source[x]))
        assert bool(np.any(flux)) == (x in (0,far))
    for (x,y), current in currents.items():
        assert np.array_equal(current, -links.get((x,y),eye) @ currents[y,x])
    # Vary either occupied edge while holding the transported source fixed.
    # Twice the derivative of <b,Gb>/2, in squared field units, is -field*dK*field.
    for x, y in ((0,via), (via,far)):
        for axis in eye:
            dlink = np.cross(axis, links[x,y].T).T
            dK = np.zeros_like(system)
            dK[x,:,y,:], dK[y,:,x,:] = -dlink, -dlink.T
            work = -(field.ravel() @ dK.reshape(48,48) @ field.ravel())
            assert work == 2*(axis @ currents[x,y])
    print("  On the transported dipole, the two nonzero divergences equal [phi,b];")
    print("  the interior divergences vanish and both link variations give the same currents.")


def verify_mixed_sources(targets, adjacency):
    """Read the two field intensities from the five mixed source responses."""
    origin = 0
    far = targets[targets[origin, 0], 1]
    dipole = I16[:, far] - I16[:, origin]
    # A rotation in the upper SU(2) subgroup acts by a three-dimensional
    # rotation in its adjoint. The orthogonal charges have [Q,P] along X.
    charge1, charge2, axis = np.eye(3, dtype=np.int64)
    d_rotation = np.cross(axis, np.eye(3, dtype=np.int64)).T
    sources = np.column_stack([np.kron(dipole, charge1)] +
                              [np.kron(dipole[targets[:, i]], charge2) for i in LINES])
    for screen in (1, 2, 4):
        operator = np.kron((5+screen)*I16-adjacency, np.eye(3, dtype=np.int64))
        fields, scale = certified_solution(operator, sources, 10000)
        first = fields[:, 0].reshape(16, 3)
        mixed = []
        for line, neighbour in enumerate(targets[origin]):
            second = fields[:, 1+line].reshape(16, 3)
            # -first^T (d operator) second, including both edge orientations.
            value = (first[origin] @ d_rotation @ second[neighbour]
                     + first[neighbour] @ d_rotation.T @ second[origin])
            mixed.append(Fraction(int(value), scale**2))
        y = Fraction(1, (4+screen)*(8+screen))
        x = (7+screen)*y
        assert mixed == [-x*x]*2 + [y*y-x*x]*3
        intensity = first[:, 0]**2
        ratio = Fraction(int(intensity[adjacency@dipole != 0].sum()),
                         int(intensity[dipole != 0].sum()))
        assert ratio == 3*(1-mixed[2]/mixed[0]) == 3*y*y/(x*x)
    print("  At three screenings the five mixed edge responses recover the two shell intensities.")


def finite_field_checks(targets):
    """Check the area, colour coefficient and reciprocal doublet in the field SI."""
    # In the basis w_i=v_i-v_5, five times v_5 is -sum_i w_i. The other
    # vectors are obtained by adding 5w_i. These integer coordinates retain
    # the true displacement and use eps=1; a general area scales as eps^2.
    four = np.eye(4, dtype=np.int64)
    five_v = np.vstack([5*four-1, -np.ones(4,dtype=np.int64)])
    pairs = list(combinations(range(4),2))
    areas = []
    for i,j in pairs:
        word = (i,j,4)*2
        for origin in POINTS:
            for initial_sheet in (0,1):
                vertex, sheet, last = origin, initial_sheet, 4
                position = np.zeros(4,dtype=np.int64)
                twice_area = np.zeros((4,4),dtype=np.int64)
                for line in word:
                    assert line != last
                    step = (-1)**sheet*five_v[line]
                    cross = np.outer(position,step)
                    twice_area += cross-cross.T
                    position += step
                    vertex, sheet, last = targets[vertex,line], 1-sheet, line
                assert (vertex,sheet,last) == (origin,initial_sheet,4)
                assert not np.any(position)
                wedge = np.outer(four[i],four[j])-np.outer(four[j],four[i])
                assert np.array_equal(twice_area, -2*25*wedge)
        areas.append([twice_area[a,b] for a,b in pairs])
    assert np.array_equal(np.array(areas),-50*np.eye(6,dtype=np.int64))
    print("  Six lifted (i j 5)^2 contours close at all 16 points on both sheets.")
    print("  Their exact area coordinates are -I_6 in the six difference wedges.")

    # Orthonormal anti-Hermitian generators of s(u(2)+u(3)). D maps X to
    # Xh, with h the first vector of the registered plane.
    rotations = []
    for i,j in [(0,1),*combinations(range(2,5),2)]:
        ij = np.zeros((5,5),dtype=complex)
        ij[i,j] = 1
        rotations.extend([(ij-ij.T)/sqrt(2),1j*(ij+ij.T)/sqrt(2)])
    for k in range(1,5):
        diag = [1]*k + [-k] + [0]*(4-k)
        rotations.append(1j*np.diag(diag)/sqrt(k*(k+1)))
    columns = np.array([rotation[:,0] for rotation in rotations]).T
    D = np.vstack((columns.real,columns.imag))
    assert np.allclose(np.linalg.eigvalsh(D.T@D),[0]*9+[.5,.5,.8],atol=2e-15)
    print("  The carried line senses three displacement modes with squared")
    print("  norms 1/2, 1/2 and 4/5. Its source kills all nine preserving modes.")

    # Tr(t_a t_b)=delta_ab/2. Construct the adjoint action L_a on the eight
    # basis matrices by acting on each actual basis vector, L_a X=[t_a,X].
    generators = []
    for i,j in combinations(range(3),2):
        unit = np.zeros((3,3),dtype=complex)
        unit[i,j] = 1
        generators.extend([(unit+unit.T)/2,(unit-unit.T)/(2j)])
    generators.extend([np.diag([1,-1,0])/2,np.diag([1,1,-2])/(2*sqrt(3))])
    def commutator(a,b):
        return a@b-b@a
    adjoint = [np.array([[2*np.trace(r@commutator(a,s)) for s in generators]
                         for r in generators]) for a in generators]
    # The conjugate endpoint carries -t*. Diagonalize the exchange on all
    # nine states and compare it with a relative rotation of one endpoint.
    identity9 = np.eye(9)
    singlet = np.eye(3).ravel()/sqrt(3)
    p_singlet = np.outer(singlet, singlet)
    exchange = -sum(np.kron(t, t.conj()) for t in generators)
    assert np.allclose(exchange, identity9/6 - 3*p_singlet/2, rtol=0, atol=1e-15)
    assert np.allclose(np.linalg.eigvalsh(exchange), [-4/3]+[1/6]*8, rtol=0, atol=1e-15)
    fundamental_casimir = sum(t@t for t in generators)
    adjoint_casimir = sum(t@t for t in adjoint)
    assert np.allclose(fundamental_casimir, 4*np.eye(3)/3, rtol=0, atol=1e-15)
    assert np.allclose(adjoint_casimir, 3*np.eye(8), rtol=0, atol=2e-15)
    assert np.isclose(adjoint_casimir.trace()/8/(fundamental_casimir.trace()/3), 9/4)
    cyclic = np.roll(np.eye(3), 1, axis=0)
    phases = np.diag(np.exp(1j*np.array([0.37, -0.82, 0.45])))
    planar = np.array([[0.6, -0.8, 0], [0.8, 0.6, 0], [0, 0, 1]])
    for rotation in (np.eye(3), phases, cyclic, phases @ planar):
        rotated = np.kron(rotation, np.eye(3)) @ singlet
        probability = abs(np.vdot(singlet, rotated))**2
        exchange_ratio = np.vdot(rotated, exchange @ rotated)/(-4/3)
        octet_character = np.trace((identity9-p_singlet) @ np.kron(rotation, rotation.conj()))
        assert abs(octet_character - (9*probability-1)) < 1e-14
        assert abs(exchange_ratio - octet_character/8) < 1e-15
    print("  Colour exchange eigenvalues -4/3 and 1/6 (eightfold); "
          "both normalized finite responses equal (9P-1)/8; Casimir ratio 9/4.")
    delta = np.eye(8)
    two_error = three_error = 0.0
    for a,A in enumerate(adjoint):
        for b,B in enumerate(adjoint):
            minus_d2 = np.trace(A@B)/24**2
            two_error = max(two_error, abs(minus_d2-delta[a,b]/192))
            for c,C in enumerate(adjoint):
                f = -2j*np.trace(commutator(generators[a],generators[b])@generators[c])
                order_difference = -1j*np.trace(commutator(A,B)@C)/24**2
                three_error = max(three_error, abs(order_difference-f/192))
                if (a,b,c)==(0,1,6):
                    assert abs(f-1)<1e-14 and abs(order_difference-1/192)<1e-15
    assert max(two_error,three_error) < 1e-15
    print(f"  SU(3): 64 quadratic and 512 ordered differences give 1/192; "
          f"max errors {two_error:.2g}, {three_error:.2g}.")

    # Finite parallel transport on the six-step contours and the actual
    # four-step translated arrival. X and Y use all three colour lines.
    X = -1j*np.diag([1., 2., -3.])/5
    Y = -1j*np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]])/2
    reference = commutator(X, commutator(X, Y))
    assert np.linalg.norm(reference) > 0.5
    base = -(X+Y)/5
    line_connections = [base+X, base+Y, base, base, base]
    errors = []
    for eps in (0.12, 0.06, 0.03, 0.015):
        steps = []
        for connection in line_connections:
            eig, basis = np.linalg.eigh(1j*connection)
            steps.append((basis*np.exp(1j*eps*eig)) @ basis.conj().T)
        def path(word):
            matrix = np.eye(3, dtype=complex)
            for n, line in enumerate(word):
                step = steps[line] if n % 2 == 0 else steps[line].conj().T
                matrix = step @ matrix
            return matrix
        relative = path((1, 0, 4)*2).conj().T @ path((0, 1, 4)*2)
        curvature = (relative-relative.conj().T)/(4*eps**2)
        shift = path((0, 4)*2)
        derivative = (shift.conj().T @ curvature @ shift-curvature)/(2*eps)
        errors.append(np.linalg.norm(derivative-reference)/np.linalg.norm(reference))
    assert all(a < 0.6*b for a, b in zip(errors[1:], errors[:-1]))
    assert errors[-1] < 0.03
    print("  Six-step colour loops at neighbouring arrivals recover [X,[X,Y]].")
    print("  Relative errors on halving the step: " + ", ".join(f"{e:.5f}" for e in errors))

    # Exact non-collinear examples, displayed as 12 D to keep integer entries.
    # The endpoints have four-velocities (5/4,3/4,0,0) and (13/12,1/4,0,1/3).
    # Compare each with itself and with the other in either order, including
    # after a common, nonunitary determinant-one change of coordinates.
    def det2(a):
        return int(a[0,0]*a[1,1]-a[0,1]*a[1,0])
    def adj2(a):
        return np.array([[a[1,1],-a[0,1]],[-a[1,0],a[0,0]]])
    def components(a):
        return (Fraction(int(a.trace()),24), Fraction(int(a[0,1]),12),
                Fraction(int(a[0,0]-a[1,1]),24))
    du = np.array([[15,9],[9,15]],dtype=np.int64)
    dv = np.array([[17,3],[3,9]],dtype=np.int64)
    assert np.any(commutator(du,dv))
    for transform in (np.eye(2,dtype=np.int64),np.array([[1,1],[0,1]])):
        u, v = (transform@x@transform.T for x in (du,dv))
        for a,b,same in ((u,u,True),(v,v,True),(u,v,False),(v,u,False)):
            assert det2(a)==det2(b)==12**2 and min(a[0,0],b[0,0])>0
            scaled_M = adj2(a)@b                         # 12^2 M
            assert det2(scaled_M)==12**4
            at,ax,az = components(a)
            bt,bx,bz = components(b)
            chi = Fraction(int(scaled_M.trace()),2*12**2)
            four_turn = Fraction(int((scaled_M@scaled_M).trace()),2*12**4)
            assert chi==at*bt-ax*bx-az*bz==(1 if same else Fraction(7,6))
            assert four_turn==2*chi**2-1==(1 if same else Fraction(31,18))
    print("  Reciprocal moving ends: det M=1, Tr M/2=7/6, Tr(M^2)/2=31/18 "
          "(exact; self-comparisons both 1).")


def check_shortest_field_returns(targets, signs):
    lines = range(5)
    original = range(16)
    ambient_pairs = list(combinations(lines, 2))
    seen = {t: {} for t in lines}
    folded = np.zeros((5, 7), dtype=int)
    folded_flag = np.zeros_like(folded)

    def extend(t, point, previous, word, net, sign):
        length = len(word)
        if length and point == 0:
            folded[t, length] += 1
            if previous == t:
                folded_flag[t, length] += 1
                if length % 2 == 0 and all(n == 0 for n in net):
                    seen[t][word] = sign
        if length == 6:
            return
        direction = 1 if length % 2 == 0 else -1
        for line in lines:
            if line == previous:
                continue
            net[line] += direction
            extend(t, targets[point, line], line, word + (line,), net,
                   sign * signs[point, line])
            net[line] -= direction

    for t in lines:
        extend(t, 0, t, (), [0] * 5, 1)
        required = {(i, j, t) * 2
                    for i, j in permutations([line for line in lines if line != t], 2)}
        assert set(seen[t]) == required
        assert set(seen[t].values()) == {-1}

    unit = np.eye(5, dtype=np.int64)
    five_v = 5 * unit - 1

    def wedge(v, w):
        cross = np.outer(v, w)
        return np.array([(cross - cross.T)[a, b] for a, b in ambient_pairs])

    def geometric_area(word):
        # Position is in units eps/5 and twice the area in units eps^2/25.
        pos = np.zeros(5, dtype=np.int64)
        twice_area = np.zeros(10, dtype=np.int64)
        for index, line in enumerate(word):
            step = (1 if index % 2 == 0 else -1) * five_v[line]
            twice_area += wedge(pos, step)
            pos += step
        assert not np.any(pos) and not np.any(twice_area % 50)
        return twice_area // 50

    area_rows = []
    distinct_areas = {}
    for t, words in seen.items():
        for word in words:
            i, j = word[:2]
            area = geometric_area(word)
            reflected = (j, i, t) * 2
            assert np.array_equal(area, -geometric_area(reflected))
            assert np.array_equal(area, -wedge(unit[i] - unit[t], unit[j] - unit[t]))
            area_rows.append(area)
            if i < j < t:
                distinct_areas[i, j, t] = area
            for start in original:
                point, sign = start, 1
                for line in word:
                    sign *= signs[point, line]
                    point = targets[point, line]
                assert (point, sign, word[-1]) == (start, -1, t)
            # On the other sheet every step changes sign: closure and area are unchanged.

    all_areas = np.array(area_rows)
    ten_areas = np.array(list(distinct_areas.values()))
    basis = np.array([wedge(unit[i] - unit[4], unit[j] - unit[4])
                      for i, j in combinations(range(4), 2)])
    assert len(ten_areas) == 10 and len(all_areas) == 60
    for rows, coefficient in ((ten_areas, 5), (all_areas, 30)):
        pairings = basis @ rows.T
        assert np.array_equal(pairings @ pairings.T, coefficient * (basis @ basis.T))

    # The invariant generator t=diag(1,-1,0)/2 has tr(t^2)=1/2.
    # The relative holonomy angle is twice that on one contour.
    average_area_factor = Fraction(30, 60)
    singlet = Fraction(1, 6) * 4 * average_area_factor
    colour = Fraction(9, 8) * singlet
    assert (singlet, colour) == (Fraction(1, 3), Fraction(3, 8))
    # An explicit constant Cartan curvature provides an independent finite-angle test.
    test_form = basis[0] + basis[-1]
    norm2 = test_form @ test_form
    eps = 0.04
    phase = eps**2 * (all_areas @ test_form)
    sin2 = np.sin(phase / 2) ** 2
    loss = (8 / 3) * sin2 - (16 / 9) * sin2**2
    singlet_test = np.mean(loss) / (eps**4 * norm2)
    colour_test = (9 / 8) * singlet_test
    assert abs(singlet_test - float(singlet)) < 8e-6
    assert abs(colour_test - float(colour)) < 8e-6

    assert all(np.array_equal(row, folded[0]) for row in folded)
    assert all(np.array_equal(row, folded_flag[0]) for row in folded_flag)
    print("True returns after 1, 2, 3, 4, 5, 6 changes, per initial arrival: 0 0 0 0 0 12")
    print(f"Six-step folded point only: {folded[0, 6]}/4096;"
          f" folded point and last line: {folded_flag[0, 6]}/4096.")
    print(f"True position, point, sheet and last line: 12/4096 = {Fraction(12, 4**6)}.")
    print("Each word conditional on a shortest return: 1/12 at fixed t, 1/60 with uniform t.")
    print("Both paired words have Clifford product -I at every folded point and opposite areas.")
    print("Ten area projectors sum to 5 I on all six bivectors (exact Gram check).")
    print(f"Conditional leading coefficients: singlet {singlet}, normalized colour {colour}.")
    print(f"Finite-angle check at eps={eps}: {singlet_test:.9f}, {colour_test:.9f}.")


def check_matched_endpoint(targets, signs):
    """Use the unrestricted coherent step, including immediate reflections."""
    lines = range(5)
    for a in lines:
        by_position = {}
        for word in product(lines, repeat=4):
            if word[-1] != a:
                continue
            net = [0] * 5
            point, last, weight = 0, a, 1
            for index, line in enumerate(word):
                net[line] += (-1) ** index
                weight *= (2 - 5 * int(last == line)) * signs[point, line]
                point, last = targets[point, line], line
            by_position.setdefault((tuple(net), point), {})[word] = weight
        for h, k in combinations([s for s in lines if s != a], 2):
            net = [0] * 5
            net[h], net[k], net[a] = 1, 1, -2
            endpoint = targets[targets[0, h], k]
            paths = by_position[tuple(net), endpoint]
            assert set(paths) == {(h, a, k, a), (k, a, h, a)}
            assert sorted(paths.values()) == [-16, 16]
    print("Full four-step endpoint at [hk] with last line a: two histories, amplitudes +/-16/625.")
    print(f"Coherent probability 0; retained orders add to {2 * Fraction(16, 625)**2}.")


def surviving_faces(gamma):
    """Find the faces preserving each carried line by actual conjugation."""
    faces = list(combinations(range(len(gamma)), 2))
    turns = [gamma[i] @ gamma[j] for i, j in faces]
    for h, line in enumerate(gamma):
        keep = np.array([np.array_equal(turn @ line @ turn.T, line)
                         for turn in turns])
        assert [pair for pair, yes in zip(faces, keep) if yes] == [
            pair for pair in faces if h not in pair]
        yield keep


def verify_stopped_log(gamma):
    """Use unnormalised integer amplitudes through the actual projectors."""
    q = Fraction(3, 5)
    eye = np.eye(10, dtype=object)
    mean_numerator = np.ones((10, 10), dtype=object)
    checks = 0
    for keep in surviving_faces(gamma):
        for face in np.flatnonzero(keep):
            state = eye[:, face]
            denominator = 1
            tails = [Fraction(1)]
            for m in range(1, 33):
                if m % 2:
                    state = mean_numerator @ state
                    denominator *= 10
                else:
                    state = keep * state
                probability = Fraction(int(state @ state), denominator ** 2)
                assert probability == q ** m / 6
                tails.append(probability)
            assert tails[0] - tails[1] == Fraction(9, 10)
            assert tails[2] - tails[3] == Fraction(3, 125)
            checks += 1
    assert checks == 30 and q / (6 * (1 - q)) == Fraction(1, 4)
    terms = 160
    partial = sum((q ** m / (6 * m) for m in range(1, terms + 1)), Fraction())
    upper = q ** (terms + 1) / (6 * (terms + 1) * (1 - q))
    with localcontext() as context:
        context.prec = 75
        expected = (Decimal(5) / 2).ln() / 6
        value = Decimal(partial.numerator) / partial.denominator
        bound = Decimal(upper.numerator) / upper.denominator
        assert value < expected < value + bound
        print('All 30 input faces obey the stopping law through 32 projections.')
        print(f'P(L=2) = 3/125, E[L] = 1/4, E[H_L] = {expected:.18f}.')
        print(f'Certified positive remainder after {terms} harmonic terms < {bound:.3E}.')


def check_fixed_turn_curvature(targets, signs):
    pairs = list(combinations(range(4), 2))

    def wedge_metric(metric):
        return np.array([[metric[i, k] * metric[j, l] - metric[i, l] * metric[j, k]
                          for k, l in pairs] for i, j in pairs])

    for t in range(5):
        others = [n for n in range(5) if n != t]
        for r in others:
            for s in others:
                if s == r:
                    continue
                suffix = (s, r, t) * 2
                for i, j in combinations(others, 2):
                    for u, v in ((i, j), (j, i)):
                        word = (u, v, t) * 2 + suffix
                        point, last, net, central = 0, t, [0] * 5, 1
                        for step, line in enumerate(word):
                            assert line != last
                            net[line] += (-1) ** step
                            central *= signs[point, line]
                            point, last = targets[point, line], line
                        assert (point, step % 2, tuple(net), word[-2:], central) == (
                            0, 1, (0,) * 5, (r, t), 1)

    # Basis w_i=v_i-v_t; index 0 denotes the real preceding line r.
    # Reflect the sign on w_r. Both Gram inverses are certified over the integers.
    eye4 = np.eye(4, dtype=np.int64)
    ones = np.ones((4, 4), dtype=np.int64)
    ordinary = eye4 + ones
    time_covector = ordinary[:, 0]
    lorentz = ordinary - np.outer(time_covector, time_covector)
    inverse5 = 5 * eye4 - ones
    inverse_lorentz5 = inverse5.copy()
    inverse_lorentz5[0, 0] -= 5
    G = wedge_metric(ordinary)
    inverseG25 = wedge_metric(inverse5)
    inverseL25 = wedge_metric(inverse_lorentz5)
    assert np.array_equal(G @ inverseG25, 25 * np.eye(6))
    assert np.array_equal(wedge_metric(lorentz) @ inverseL25, 25 * np.eye(6))

    # Two test colour components proportional to distinct Pauli generators.
    # The chosen form is electric for the timelike w_r.
    fields = G[:, :2]
    products = fields @ fields.T
    exact_e = np.sum(inverseG25 * products) // 25
    exact_l = np.sum(inverseL25 * products) // 25
    assert (exact_e, exact_l) == (6, -6)

    def transport(a):
        # exp(i(a_1 sigma_x+a_2 sigma_z)/2) in the upper SU(2) block.
        radius = np.linalg.norm(a)
        out = np.eye(3, dtype=complex)
        if radius:
            generator = np.array([[a[1], a[0]], [a[0], -a[1]]])
            out[:2, :2] = (np.cos(radius / 2) * np.eye(2)
                           + 1j * np.sin(radius / 2) * generator / radius)
        return out

    common = transport(np.array([0.8, -0.3]))

    def singlet_loss(plus, minus):
        relative = plus.conj().T @ minus
        with_suffix = (common @ plus).conj().T @ (common @ minus)
        assert np.allclose(relative, with_suffix, atol=1e-14, rtol=0)
        # Stable evaluation of 1-|tr(U)/3|^2 for U unitary near I.
        traceless = relative - np.trace(relative) * np.eye(3) / 3
        return np.linalg.norm(traceless)**2 / 3

    eps = 0.01
    plus = [transport(eps**2 * f) for f in fields]
    minus = [p.conj().T for p in plus]
    single = [singlet_loss(p, m) for p, m in zip(plus, minus)]
    recovered = np.empty((6, 6))
    for p in range(6):
        for q in range(6):
            joint = singlet_loss(plus[q] @ plus[p], minus[q] @ minus[p])
            recovered[p, q] = 3 * (joint - single[p] - single[q]) / (4 * eps**4)
    error = np.max(np.abs(recovered - products))
    print("All 20 actual turns and all three admissible common six-step suffixes close.")
    print("The common suffix cancels exactly in the relative unitary.")
    print(f"Two-colour test: max component error at eps={eps} is {error:.3g}.")
    print(f"Exact contractions at the same turn: positive {exact_e}, Lorentz {exact_l}.")
    print(f"From singlet probabilities: {np.sum(inverseG25*recovered)/25:.7f},"
          f" {np.sum(inverseL25*recovered)/25:.7f}.")
    assert error < 3e-6
    assert max(abs(np.sum(inverseG25 * recovered) / 25 - exact_e),
               abs(np.sum(inverseL25 * recovered) / 25 - exact_l)) < 3e-6


def main():
    if not __debug__:
        raise RuntimeError("Run without python -O so verification assertions are active.")
    gamma, targets, signs, adjacency = graph()
    verify_two_axis_overlaps()
    plain_sign = np.ones_like(signs)
    plain = flag_matrix(targets,plain_sign)
    signed = flag_matrix(targets,signs)
    assert np.all(plain.sum(axis=0)==4) and np.all(plain.sum(axis=1)==4)
    print("Five lines, 16 relative points, 40 edges, 80 incoming flags, 320 turns.")
    verify_first_returns(plain,False)
    verify_first_returns(signed,True)
    verify_crossing_series(plain, targets)
    print("  On every transient flag: F=z^4(1+z)/(16-8z-3z^2-3z^3), Phi=-z^4/(16+3z^2).")
    values = counts(targets)
    M, Mh, Mk, _, faces, f, count = values
    print(f"  M={M}, M_h={Mh}, M_other={Mk}, {faces} two-line points, f={f}, charged count={count}.")
    print("\nFour source strengths")
    # Kill precisely the steps between two of the ten points, then solve for
    # return to the origin with every initial and terminal line retained.
    first_shell = {0, *targets[0]}
    outer_flags = np.repeat([x not in first_shell for x in POINTS], len(LINES))
    qualifying_walk = plain.copy()
    qualifying_walk[np.ix_(outer_flags, outer_flags)] = 0
    probabilities = {sum(row) for row in endpoint_kernel(qualifying_walk, targets, plain_sign)}
    assert probabilities == {Fraction(1,13)}
    qualifying_probability, = probabilities
    with localcontext() as ctx:
        ctx.prec = 75
        verify_weak_source(targets, f)
        g0, _, _, g3 = fields(values)
        assert abs(decimal(qualifying_probability)-6*g3**2/(1+6*g3**2)) < Decimal("1e-70")
        verify_full_source_round(plain, targets, g0)
        print("\nWhole charged source")
        kernel = endpoint_kernel(plain,targets,plain_sign)
        signed_kernel = endpoint_kernel(signed,targets,signs)
        charged_pole(adjacency,targets,kernel,signed_kernel,count)
        verify_shared_transmission(gamma,targets,adjacency)
    print("\nClosed comparisons")
    cycles_and_triangles(gamma,adjacency)
    print("\nLong-wavelength limit")
    propagation(plain,targets)
    check_displacement_projection(targets, adjacency, plain)
    check_sourced_passages(targets, adjacency)
    verify_marked_step(plain)
    print("\nFinite checks of the field equations")
    verify_covariant_current(targets)
    verify_mixed_sources(targets, adjacency)
    arm_weights = verify_carried_electric_charge(gamma, targets)
    verify_electric_edges(targets, arm_weights)
    finite_field_checks(targets)
    check_shortest_field_returns(targets, signs)
    check_matched_endpoint(targets, signs)
    check_fixed_turn_curvature(targets, signs)
    verify_stopped_log(gamma)
    print("\nAll checks passed.")


if __name__ == "__main__":
    main()
