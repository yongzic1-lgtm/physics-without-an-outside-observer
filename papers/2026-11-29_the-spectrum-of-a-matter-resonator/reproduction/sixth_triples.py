"""Reproduce the 51 sixth-end three-body readings using NumPy and SciPy.

Run python -B sixth_triples.py. The CSV is written next to this script.
No external data files are read. Energies use the complete lower-system rest
energy M. The sixth strength and the 21 unordered words are determined
separately from the mass readings. For the latter, the existing three-end
prescription is applied at the sixth strength: a real twin is a holding and
the highest-layer return is applied to either side of that layer. The CSV
distinguishes two internal choices of holding histories and two ways of
retaining the counted spin pair. Record o has a pair singlet; a has a pair
triplet coupled to total spin 1/2; C has total spin 3/2. The two half-spin
roots of a coherent word are ordered by energy. Charge-conjugate copies
have the same scalars.
"""

import itertools
import math
import csv
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

LABELS = ("k0","h0","h1","k1","h2","k2")


def native_inputs():
    """Evaluate lower-system quantities from the five-line shape."""
    a = (1/19)/(2/5)
    resistance = 7/16
    origin = (6*296+60) + math.log(5/2)/6
    def stationarity(x):
        return x+a**5+a**6*(1.5/(4-x)+0.5/(8-x))
    proton = origin + brentq(stationarity,-2*a**5,0,xtol=5e-16)
    ratio = (5/2)**(5*a**4+4*a**10+10*(15/74)*resistance*a**6)
    gaps = np.array([1,1,1,2,2,3,16,17,18,19])/4
    nu = 9/4000
    mean = lambda sign: np.mean(np.exp(sign*nu*gaps))
    history = (mean(1)*mean(-1))**(-1.5)
    light_ratio = 17/37
    light_modes = np.linalg.eigvalsh([[light_ratio,math.sqrt((8/15)*light_ratio)],
                                      [math.sqrt((8/15)*light_ratio),1]])
    def scale_equation(scale):
        lifted = 8/(3+np.sqrt(9+16*np.exp(-scale*light_modes)))
        return 6*np.log(lifted).sum() - 38*history/proton
    scale = brentq(scale_equation,0,1,xtol=2e-15)
    middle = 3**5*math.exp(-5/2)*mean(1)**(1/6)
    last = 3**2.5*math.exp(5/4-5*nu/2)
    strengths = np.array([light_ratio,1,middle,light_ratio*(3/2)**8*middle,
                          (295/296)*middle*last])*scale
    # log(S_k2/S_h2) = log(17/37) + (16/10)(10+5)/2 log(3/2).
    strengths = np.r_[strengths,strengths[4]*light_ratio*(3/2)**12]
    lmbda = 1/3
    threshold = 2*math.log(4/3)
    sigma = np.maximum(3/4,np.exp(-strengths/2))
    angular = [max(0.,1-(9/16)*math.exp(x)) if x < threshold else 0. for x in strengths]
    norm = math.sqrt(sigma[0]*sigma[1])
    incoming = lmbda*sigma/norm
    rests = np.array([ordinary_rest(s) for s in strengths])
    clocks = [incoming[i] if i < 2 else lmbda*(sigma[i]+angular[i])/norm+rests[i]
              for i in range(6)]
    v = lmbda/np.array(clocks)

    # Edges are the five complementary single-bit flips on even five-bit words.
    points = [x for x in range(32) if x.bit_count()%2 == 0]
    states = list(itertools.product(points,range(5)))
    index = {p:i for i,p in enumerate(states)}
    walk = np.zeros((80,80))
    for j,(x,previous) in enumerate(states):
        for s in range(5):
            if previous != s:
                walk[index[x^(31^(1<<s)),s],j] = 1
    def reduced(n, shared):
        mask = sum(1<<j for j in range(2,2+n))
        def holds(x):
            count = (x&mask).bit_count()
            return count - int(shared and x.bit_count()==2 and count==2)
        weights = np.exp(-strengths[2]*np.array([holds(x) for x,_ in states]))
        matrix = walk*weights[None,:]
        ev,rv = np.linalg.eig(matrix)
        el,lv = np.linalg.eig(matrix.T)
        right, left = rv[:,ev.real.argmax()].real, lv[:,el.real.argmax()].real
        own = np.array([int(x==5 or x==(5^30)) for x,_ in states])
        residue = (own@right)*(left@own)/(left@right)/5
        return math.log(4/max(ev.real)),residue
    d1, j1 = reduced(1,True)
    _, j2 = reduced(2,True)
    all2, _ = reduced(2,False)
    data = dict(n60=60,n119=119,r=ratio,As=lmbda*5/32,In=incoming,
                bR=-lmbda*((1/72)/8)/(1+resistance),
                Fm={1:j1*clocks[2],2:j2*clocks[2]+rests[2]},
                sp_={0:1.,1:math.exp(d1),2:math.exp(all2-d1)},
                P=lambda n: ratio*(5/2)**(n/320))
    return strengths,rests,v,incoming,data


def counted_pair(ends,speeds,strengths):
    options = []
    for i,j in itertools.combinations(range(3),2):
        k = 3-i-j
        a,b,q = ends[i],ends[j],ends[k]
        options.append((speeds[q]*abs(speeds[a]-speeds[b]),strengths[a]+strengths[b],i,j,(a,b,q)))
    return min(options)[-1]


def direct_locked(s,riding):
    """Independent six-state quotient before rescaling; used at lower strengths."""
    states = list(itertools.product((0,1),range(3)))
    matrix = np.zeros((6,6))
    for i,(bit,old) in enumerate(states):
        for new,multiplicity in enumerate((1,1,3)):
            j = states.index((bit^(new!=1),new))
            matrix[i,j] = (multiplicity-int(old==new))*math.exp(-2*s*bit-riding*(new==0))
    return math.log(4/max(np.linalg.eigvals(matrix).real))


def ordinary_rest(s):
    """e^d(e^d+3)e^(d-s)(e^(d-s)+3)=16，直接在 d 中求解。"""
    def residual(d):
        return d + np.logaddexp(d, math.log(3)) + d - s + np.logaddexp(d-s, math.log(3)) - math.log(16)
    return 0.0 if s == 0 else brentq(residual, 0, s + 1, xtol=2e-13)


def locked_with_rider(s, riding):
    """六类商的特征多项式，取 rho=exp(-2s/3)*x 后可算大强度。"""
    u = math.exp(-2*s/3)
    r = math.exp(-riding)
    coefficients = (1, 0, -(6*r+4)*u, -6*(r+1)*(1+u**3),
                    (8*r*r-6*r-9)*u*u, 12*r*r*u*(1+u**3), 16*u**3*r*r)
    roots = np.roots(coefficients)
    x = max(z.real for z in roots if abs(z.imag) < 2e-10)
    return 2*s/3 + math.log(4/x)


def solve(include_coherent=False):
    S,rests,v,incoming,f = native_inputs()
    nshells = (0, 0, 1, 1, 2, 2)
    standing = [s > 2*math.log(4/3) for s in S]
    assert standing == [False, False, False, True, True, True]
    for i,riding in itertools.product((3,4), range(3)):
        assert abs(locked_with_rider(S[i], S[riding]) - direct_locked(S[i], S[riding])) < 3e-12
    lmbda, r, cross = 1/3, f["r"], f["As"]
    # For a real positive twin, the sum of its two roots equals its trace,
    # 3/4, identically. Its angular correction vanishes.
    assert min(v[:5]) > 2*v[5] and abs(incoming[3] - incoming[5]) < 1e-13

    def spin(pair, q):
        ns = pair.count(2)
        at_departure, on_arrival = 0.0, 0.0
        for i, j in (pair, pair[::-1]):
            coeff = cross*v[i]*v[q] * (r if nshells[q] == 1 and i != q else 1.0)
            dep = coeff * (f["sp_"][ns] if j == 2 else 1.0)
            arr = dep
            if standing[q] and ns:
                arr = cross*incoming[2]/rests[q] * (r if nshells[q] == 1 else 1.0) if i == 2 else coeff
            at_departure += dep
            on_arrival += arr
        return at_departure, on_arrival

    def position(ends):
        a,b,q = counted_pair(ends,v,S)
        pair = (a,b)
        if ends.count(5) == 1:
            assert q == 5
        if ends.count(5) == 2:
            assert a == b == 5 and q != 5
        n = len(set(ends))
        records = {1: ("C",), 2: ("a","C"), 3: ("o","a","C")}[n]
        ns = pair.count(2)
        dep, arr = spin(pair, q)
        if a == b and standing[a] and not standing[q]:
            base = (f["P"](f["n119"]) + locked_with_rider(S[a], S[q])
                    + (3/8)*incoming[q])
            return {rec: (base + (3*dep if rec == "C" else 0), 0.) for rec in records}
        assert standing[q]
        # In the separate-return source, even the two equal counted holders
        # travel together. Its possible difference is in the remaining holder.
        strengths = ([2*S[a]] if a == b and standing[a] else [S[i] for i in pair if standing[i]]) + [S[q]]
        together = ordinary_rest(sum(strengths))
        shift = sum(ordinary_rest(s) for s in strengths) - together
        assert shift >= -5e-11
        output = {}
        for rec in records:
            count = f["n60"] if rec == "o" and not ns else f["n119"]
            mass = f["P"](count) + together - 1/(count*(lmbda+rests[q]))
            if rec == "o" and ns:
                mass -= rests[q]/(f["n60"]*(lmbda+rests[q])*(lmbda+rests[2]))
            if rec != "o":
                mass += f["Fm"].get(ns,0) + (f["bR"] if nshells[q] == 2 else 0) - 2*dep
                if rec == "C":
                    mass += 3*arr
            output[rec] = mass, shift
        if "a" in output:
            assert abs((output["C"][0]-output["a"][0])-3*arr) < 3e-12
        return output

    # Verify this reading on the c,b records before using the sixth strength.
    # Rounded outputs of six previously registered model rows, used only
    # after the equations have been evaluated. They do not enter the result.
    previous = {(0,3,3): (3.859997946432,3.928907333900),
                (2,3,4): (7.109106803536,7.265332667824,7.277282909940),
                (4,4,4): (14.725393898959,)}
    for ends, reference in previous.items():
        calculated = list(position(ends).values())
        assert len(calculated) == len(reference)
        assert all(abs(x-y) < 3e-10 for (x,_),y in zip(calculated,reference))
    rows = {ends: position(ends) for ends in itertools.combinations_with_replacement(range(6),3) if 5 in ends}
    charge = lambda ends: sum(2 if x in (0,3,5) else -1 for x in ends)//3
    count = Counter((charge(ends), rec) for ends, record in rows.items() for rec in record)
    assert len(rows) == 21 and sum(count.values()) == 51
    assert [sum(n for (q,_),n in count.items() if q == charge_) for charge_ in (0,1,2)] == [15,24,12]
    assert sum((4 if rec=="C" else 2)*n for (_,rec),n in count.items()) == math.comb(14,3)-math.comb(12,3) == 144
    assert sum(delta < 1e-11 for record in rows.values() for _, delta in record.values()) == 21
    def close(x, y):
        assert abs(x-y) < 5e-12, (x,y)

    def energies(ends, source):
        return {rec: value + source*shift for rec, (value,shift) in rows[tuple(sorted(ends))].items()}

    # Twenty C-a gaps and ten additional centroid-o gaps. The coefficient
    # matrix separates the two spin readings and the two centroids.
    for source in (0, 1):
        def gap(ends):
            e = energies(ends, source)
            return e["C"]-e["a"]
        def centroid_gap(ends):
            e = energies(ends, source)
            return (e["a"]+2*e["C"])/3-e["o"]
        diag = [gap((i,i,5)) for i in range(5)]
        close(diag[2] * (6*cross*lmbda*v[0]-incoming[5]*diag[0]),
              6*cross*incoming[2]*diag[0])
        no_middle = centroid_gap((0,1,5))
        middle = centroid_gap((0,2,5)) - (1-f["sp_"][1])*diag[0]/3
        all_coefficients = []
        for (i,j,q), record in rows.items():
            ends = (i,j,q)
            if len(record) == 1:
                continue
            if j == 5:
                w = (6*cross*v[i] * (r if nshells[i] == 1 else 1),0.,0.,0.)
            else:
                close(gap(ends), (diag[i]+diag[j])/2)
                w = (3*cross*sum(v[k] for k in (i,j) if k != 2),
                     3*cross*incoming[2]*(int(i == 2)+int(j == 2)),0.,0.)
            independently_predicted = np.array([v[5],1/rests[5],no_middle,middle])
            close(gap(ends), w @ independently_predicted)
            all_coefficients.append(w)
            if "o" in record:
                if 2 in (i,j):
                    other = j if i == 2 else i
                    w = (2*cross*(1-f["sp_"][1])*v[other],0.,0.,1.)
                else:
                    w = (0.,0.,1.,0.)
                close(centroid_gap(ends), w @ independently_predicted)
                all_coefficients.append(w)
        assert len(all_coefficients) == 30 and np.linalg.matrix_rank(all_coefficients) == 4
        # The four dimensions follow directly, too: single nonmiddle diagonal,
        # middle diagonal and one row of each of the two centroid classes.
    # TripleSource.joined_spin (line 572) keeps both records coherent;
    # RecordTriple.joined_spin (line 1288) preserves the counted pair.
    # In the three one-flip states, sigma_i.sigma_j = 2 swap(i,j) - I.
    singlet = np.array([-1.,1.,0.])/math.sqrt(2)
    doublet = np.array([-1.,-1.,2.])/math.sqrt(6)
    quartet = np.ones(3)/math.sqrt(3)
    basis = np.column_stack((singlet,doublet,quartet))
    unit = np.eye(3)
    first = 2*unit[[2,1,0]]-unit
    second = 2*unit[[0,2,1]]-unit
    coherent = {}
    for i,j in itertools.combinations(range(5),2):
        ends = (i,j,5)
        c1 = cross*v[5]*v[i]*(f["sp_"][1] if j == 2 else 1.)
        c2 = cross*v[5]*v[j]*(f["sp_"][1] if i == 2 else 1.)
        original_spin = basis.T @ (c1*first+c2*second) @ basis
        magnitude = math.sqrt(3)*abs(c1-c2)
        close(abs(original_spin[0,1]), magnitude)
        assert magnitude > 0 and np.allclose(original_spin[:2,2], 0., atol=1e-17)
        e = energies(ends, 0)
        half_gap = (e["a"]-e["o"])/2
        delta = magnitude**2/(math.hypot(half_gap,magnitude)+half_gap)
        low, high = e["o"]-delta, e["a"]+delta
        calc = np.linalg.eigvalsh([[e["o"],original_spin[0,1]], [original_spin[1,0],e["a"]]])
        close(low,calc[0])
        close(high,calc[1])
        for source in (0,1):
            shift = source*rows[ends]["o"][1]
            other = energies(ends, source)
            close(low+high+2*shift-2*other["C"], e["o"]+e["a"]-2*e["C"])
        coherent[ends] = (magnitude,delta,low,high,e["C"])
    # Trace differences survive both choices of transport and both ways of
    # retaining the counted pair, since the two half-spin poles enter by sum.
    traces = {(i,j): low+high-2*quart
              for (i,j,_), (_,_,low,high,quart) in coherent.items()}
    def trace(i,j):
        return traces[tuple(sorted((i,j)))]
    nonmiddle = (0,1,3,4)
    close(trace(0,1)+trace(3,4),trace(0,3)+trace(1,4))
    close(trace(0,1)+trace(3,4),trace(0,4)+trace(1,3))
    for i,j,k in itertools.permutations(nonmiddle,3):
        close(trace(2,i)-trace(2,j),(3-f["sp_"][1])/2*(trace(k,i)-trace(k,j)))
    surviving = []
    common = [v[5],1/rests[5],no_middle,middle+4*cross*incoming[2]/rests[5]]
    for (i,j,q), record in rows.items():
        if len(record) == 1:
            continue
        if len(record) == 2:
            if j == 5:
                w = [6*cross*v[i]*(r if nshells[i] == 1 else 1),0,0,0]
            elif i == 2:
                w = [0,6*cross*incoming[2],0,0]
            else:
                w = [6*cross*v[i],0,0,0]
            reading = record["C"][0]-record["a"][0]
        else:
            if 2 in (i,j):
                other = j if i == 2 else i
                w = [-(6-2*f["sp_"][1])*cross*v[other],0,0,-1]
            else:
                w = [-4*cross*(v[i]+v[j]),0,-1,0]
            reading = trace(i,j)
        close(reading,np.dot(w,common))
        surviving.append(w)
    assert len(surviving) == 20 and np.linalg.matrix_rank(surviving) == 4
    if include_coherent:
        return rows, count, S[5], rests[5], v[5], coherent
    return rows, count, S[5], rests[5], v[5]


def write_csv(path,rows,coherent):
    columns = ["word","counted_pair","spectator","holding_pattern","electric_weight","spin","record",
               "retained_shared_m_over_M","retained_separate_m_over_M",
               "coherent_root","coherent_shared_m_over_M","coherent_separate_m_over_M",
               "separate_minus_shared_over_M","half_spin_offdiagonal_magnitude_over_M",
               "coherence_shift_magnitude_over_M","retained_C_minus_a_over_M",
               "retained_centroid_minus_o_over_M","doublet_sum_minus_twice_quartet_over_M",
               "source_scope"]
    written = []
    for ends, record in rows.items():
        a,b,q = ends
        # At one sixth end its partners form the counted pair. At two,
        # the two sixth ends themselves have zero census score.
        counted, spectator = ((5,5),a) if b == 5 else ((a,b),5)
        if counted[0] == counted[1] and counted[0] >= 3:
            pattern = ("equal_holds_beside_a_rider" if spectator < 3
                       else "equal_counted_holds_plus_a_held_end")
        else:
            pattern = "one_held_end" if sum(i >= 3 for i in ends) == 1 else "distinct_held_ends"
        charge_numerator = sum(2 if i in (0,3,5) else -1 for i in ends)
        assert charge_numerator % 3 == 0
        distinct = ends in coherent
        mixing = coherent[ends] if distinct else None
        gap = record["C"][0]-record["a"][0] if "a" in record else None
        centroid = ((record["a"][0]+2*record["C"][0])/3-record["o"][0]
                    if distinct else None)
        trace = (mixing[2]+mixing[3]-2*mixing[4]) if distinct else None
        for rec, (mass, shift) in record.items():
            root = ("quartet" if rec == "C" else "only_doublet" if not distinct
                    else "lower_doublet" if rec == "o" else "upper_doublet")
            cmass = mixing[2 if rec == "o" else 3] if distinct and rec != "C" else mass
            numbers = [mass,mass+shift,root,cmass,cmass+shift,shift,
                       mixing[0] if distinct and rec != "C" else 0.,
                       mixing[1] if distinct and rec != "C" else 0.,gap,centroid,trace]
            values = [" ".join(LABELS[i] for i in ends),
                      " ".join(LABELS[i] for i in counted),LABELS[spectator],pattern,
                      charge_numerator//3,"3/2" if rec == "C" else "1/2",rec]
            values.extend("" if x is None else x if isinstance(x,str) else format(x,".16g") for x in numbers)
            values.append("sixth-strength extension of the three-end source")
            written.append(values)
    assert len(written) == 51 and all(len(row) == len(columns) for row in written)
    with path.open("w",encoding="utf-8",newline="") as out:
        writer = csv.writer(out)
        writer.writerow(columns)
        writer.writerows(written)


if __name__ == "__main__":
    rows, charge_counts, strength, rest, speed, coherent = solve(include_coherent=True)
    path = Path(__file__).with_suffix(".csv")
    write_csv(path,rows,coherent)
    print(f"Wrote {sum(charge_counts.values())} rows to {path.name}.")
    print(f"S6={strength:.12f}, R6={rest:.12f}, v6={speed:.15g}.")
    print("21 retained masses agree between the two histories; 30 change by a word-dependent translation.")
    print("Verified 26 linear relations for 30 retained-record gaps, the common-clock nonlinear identity,")
    print("and 16 linear relations for 20 trace or gap comparisons shared by all four readings.")
