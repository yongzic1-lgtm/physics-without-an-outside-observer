"""Compare returns of a middle-layer rider on the same two equal held ends.

Run python -I -B middle_return.py with NumPy and SciPy. Results go into
middle_return.csv next to this script. The registered source has one turn
on h and a double holding on a. The other columns test a second action of
the already determined middle strength. The option labels specify what is
retained; they are distinct tests, not free fit parameters. The optional
MeV scale uses the electron unit only after solving the dimensionless model.
"""

import csv
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eig
from scipy.optimize import brentq


def inputs():
    a, nu, g = 5/38, 9/4000, 7/16
    det = math.log(5/2)
    def root(s):
        return s+a**5+a**6*(1.5/(4-s)+.5/(8-s))
    whole = 1836+det/6+brentq(root,-2*a**5,0,xtol=5e-16)
    ratio = math.exp(det*(5*a**4+4*a**10+10*(15/74)*g*a**6))
    gaps = np.array([1,1,1,2,2,3,16,17,18,19])/4
    plus, minus = (np.exp(sign*nu*gaps).mean() for sign in (1,-1))
    history = (plus*minus)**(-1.5)
    ud = 17/37
    modes = np.linalg.eigvalsh([[ud,math.sqrt(8*ud/15)],[math.sqrt(8*ud/15),1]])
    def strength_equation(y):
        return 6*sum(np.log(8/(3+np.sqrt(9+16*np.exp(-modes*y)))))-38*history/whole
    scale = brentq(strength_equation,0,1,xtol=2e-15)
    mid = 3**5*math.exp(-2.5)*plus**(1/6)
    high = 3**2.5*math.exp(1.25-2.5*nu)
    S = scale*np.array([ud,1,mid,ud*(3/2)**8*mid,(295/296)*mid*high])
    sig = np.maximum(3/4,np.exp(-S/2))
    relangle = np.maximum(0,1-9/16*np.exp(S))
    incoming = sig/(3*math.sqrt(sig[0]*sig[1]))
    def hold(s):
        eq = lambda d: d+np.logaddexp(d,math.log(3))+(d-s)+np.logaddexp(d-s,math.log(3))-math.log(16)
        return brentq(eq,0,s+1,xtol=2e-15)
    rests = [hold(s) for s in S]
    clocks = [incoming[i] if i<2 else incoming[i]+relangle[i]/(3*math.sqrt(sig[0]*sig[1]))+rests[i]
              for i in range(5)]
    return S, incoming, np.array(clocks), np.array(rests), ratio, whole


def graph():
    points = [x for x in range(32) if x.bit_count()%2 == 0]
    states = [(x,t) for x in points for t in range(5)]
    index = {v:i for i,v in enumerate(states)}
    walk = np.zeros((80,80))
    adj = np.zeros((16,16))
    for col,(x,t) in enumerate(states):
        for s in range(5):
            y=x^(31^(1<<s))
            adj[points.index(x),points.index(y)] = 1
            if s != t:
                walk[index[y,s],col] = 1
    return np.array([x for x,_ in states]), np.array([t for _,t in states]), walk, points, adj


def perron(matrix):
    vals,left,right = eig(matrix,left=True,right=True)
    i = vals.real.argmax()
    l,r = left[:,i].real,right[:,i].real
    occupancy = l*r/(l@r)
    return vals[i].real,occupancy


def check_vertical_overlap(strength):
    """The same half-step Born probe on either side and in the odd middle."""
    ref, colour = 0,3  # six-space order n,h,k,a,b,c
    for d in range(64):
        marked = lambda mask,j: (mask>>j)&1
        hold = lambda mask: marked(mask,ref)^marked(mask,colour)
        reduced_overlap = lambda mask: 0.5-0.25*abs(((-1)**marked(mask,ref)+(-1)**marked(mask,colour))/2)**2
        assert reduced_overlap(d) == (1+hold(d))/4
        assert hold(d) == hold(d^63)
        if d.bit_count()%2:
            continue
        for t in range(1,6):
            destination = d^(1<<ref)^(1<<t)
            assert hold(d^(1<<ref)) == 1-hold(d)
            assert hold(d^(1<<t)) == 1-hold(destination)
    # The spinor half-step of R319 is V=(1+i*Gamma_t)/sqrt(2). A filter
    # inserted between two coherent half-steps has a returning amplitude,
    # including when t=h traverses the two sides of the rider's own a.
    # An endpoint split of the same full step has no such amplitude.
    amplitude = math.exp(-strength/2)
    gamma = np.array([[0.,1.],[1.,0.]])
    half = (np.eye(2)+1j*gamma)/math.sqrt(2)
    filt = np.diag([1.,amplitude])
    current = half@filt@half
    assert np.allclose(half@half,1j*gamma)
    assert np.allclose(current[:,0],[(1-amplitude)/2,1j*(1+amplitude)/2])
    endpoint = np.sqrt(filt)@gamma@np.sqrt(filt)
    assert endpoint[0,0] == 0
    odds = abs(current[0,0]/current[1,0])**2
    return odds


def return_calibration(walk, x, line, s_heavy, s_middle, s_light):
    """An inclusive, normalized first-return odds ratio at the same physical flag.

    The initial and returned flag is (F=hk, a), the existing rider receipt.
    With r_n its n-step positive first-return probability, the single scalar
    is [r_5^4/r_4^5]_middle/[r_5^4/r_4^5]_light. The Doob normalization,
    the retained eigenvectors and the common heavy attenuation cancel. No
    intermediate lines are selected. This is a model outcome, without a
    measured mass or a measured return as input.
    """
    hold = ((x>>2)&1)[None,:]
    turn = (line==0)[:,None]
    idx = np.flatnonzero((x==3)&(line==2)).item()
    def moments(strength, h, t, overlap):
        z = math.exp(-strength)
        exponent = 2*s_heavy*hold+strength*(h*hold+t*turn+overlap*hold*turn)
        matrix = walk*np.exp(-exponent)
        four, five = (np.linalg.matrix_power(matrix,p)[idx,idx] for p in (4,5))
        factor = math.exp(-4*s_heavy)*z**(2*h)
        np.testing.assert_allclose(four, factor*(3+z**(2*t+overlap)), rtol=1e-13,atol=0)
        np.testing.assert_allclose(five, factor*12*z**t*(1+z**overlap), rtol=1e-13,atol=0)
        return 4*math.log(five)-5*math.log(four)
    reference = moments(s_light,0,1,0)
    options = {"turn":(0,1,0), "hold":(1,0,0), "sum":(1,1,0),
               "departure_union":(1,1,-1), "endpoint_symmetric_union":(1,.5,0),
               "split_strength":(.5,.5,0), "odd_midpoint_plus_turn":(-1,1,0)}
    # The uniform +1 in the last option cancels from every closed odds ratio.
    return {name:math.exp(moments(s_middle,*reward)-reference) for name,reward in options.items()}


def run():
    S, incoming, clocks, rests, neutron, whole = inputs()
    x, line, walk, points, adj = graph()
    H = np.array([(x>>j)&1 for j in range(5)])
    turns = (line==0)
    labels = ("k0","h0","h1","k1","h2")
    def read(matrix):
        return math.log(4/perron(matrix)[0])
    def native(Q,ride):
        return np.exp(-ride*turns)[:,None]*walk*np.exp(-Q*H[2])[None,:]
    def close(a,b,tol=2e-10):
        assert abs(a-b) < tol, (a,b)
    # T29 uses hk and bc = hk xor g_a; T24 uses ha and line a = ha xor g_h.
    def dipole(p,q):
        eye = np.eye(16)
        return eye[points.index(p)]-eye[points.index(q)]
    v29, v24 = dipole(3,24), dipole(5,27)
    law = np.linalg.pinv(5*np.eye(16)-adj)
    close(v29@law@v29,3/8)
    close(v24@law@v24,3/8)
    close(v29@law@v24,-1/32)
    # In THE_TEN, the held pair and the received rider use the very same 2:
    # B_hold(2*S_Q,2) at 599 and grounded(F,F^g_line(2)) at 605. R282 107
    # calls the latter step the rider's own outer line. Test the registered
    # oriented contacts themselves, before T29 is reduced to its resistance.
    transverse_receipt_sites = []
    for j in (2,3,4):
        from_j = (1<<0)|(1<<j)
        v24_j = dipole(from_j,from_j^(31^1))
        cross = -1/32 if j == 2 else 1/32
        close(v29@law@v24_j,cross)
        close((v29+v24_j)@law@(v29+v24_j), 3/4+2*cross)
        if j!=2:
            transverse_receipt_sites.append(3^(31^(1<<j)))
    # Colour closure fixes the missing index only when the pair operator
    # actually acts on that index. Sandwiching between two singlet states
    # preserves the distinction between a colour measurement and a graph
    # holding. Before marking, either assignment sums any directional history
    # with exactly the same coefficients, with no arbitrary normalization.
    singlet = np.eye(3).ravel()/math.sqrt(3)
    projectors = [np.diag(axis) for axis in np.eye(3)]
    gram = np.array([[singlet@np.kron(p,q)@singlet for q in projectors] for p in projectors])
    assert np.allclose(gram,np.eye(3)/3)
    pair_support = np.diag(gram)
    assert np.allclose(pair_support@np.eye(3),pair_support@((np.ones((3,3))-np.eye(3))/2))
    assert (H[2,np.where(x==3)[0][0]],H[2,np.where(x==24)[0][0]])==(0,0)
    assert (H[2,np.where(x==5)[0][0]],H[2,np.where(x==27)[0][0]])==(1,0)
    # A common held axis acts twice via D^2. Antisymmetrising two independent
    # colour endpoints would give wedge^2 D instead. This is tested on the
    # actual ha face of the original shape, with the rider disabled.
    for strength in S[3:]:
        w = math.exp(-strength)
        product_eigenvalues = np.array([1,w,w])
        square_eigenvalues = np.array([w*w,1,1])
        close(sum(square_eigenvalues)-sum(product_eigenvalues),(1-w)**2)
        assert not np.allclose(np.sort(product_eigenvalues),np.sort(square_eigenvalues))
    assert np.count_nonzero(walk*(H[2,:,None]-H[2,None,:])) == 256
    factor = np.exp(-S[2]*H[2:5])
    no_holder = native(0,S[2])
    close(read(no_holder*factor[0]),read(no_holder*factor[1]))
    close(read(no_holder),math.log(8/(3+math.sqrt(9+16*math.exp(-S[2])))))
    # The supplied other held-rider kernel uses one hold and the turn on
    # another direction. Its pole is invariant under relabeling those two
    # directions. Giving s an additional holding already changes that pole.
    single_controls = []
    for q in (3,4):
        one = native(S[q],S[2])
        exchanged = np.exp(-S[2]*(line==2))[:,None]*walk*np.exp(-S[q]*H[0])[None,:]
        close(read(one),read(exchanged))
        single_controls.append((read(one*factor[0])-read(one),read(one*factor[1])-read(one)))
        assert min(single_controls[-1])>0
    rows, frequencies = [], {}
    for q in (3,4):
        for r in (0,1,2):
            bare = native(2*S[q],S[r])
            rho,pi = perron(bare)
            base = math.log(4/rho)
            close(pi@((x==5)|(x==27)),1/8)
            for site in transverse_receipt_sites:
                close(pi@((x==3)|(x==site)),1/8)
            assert pi@((x==3)|(x==24)) > 1/8
            close(pi@H[3],.5)
            close(pi@H[4],.5)
            pole = lambda w: read(bare*w)-base
            # One middle holding every turn. Averaging here means projecting
            # all three direction alternatives back together at EACH step.
            vertical = factor if r==2 else np.ones_like(factor)
            parallel = pole(vertical[0])
            other = pole(vertical[1])
            close(other,pole(vertical[2]))
            # Splitting the same vertical action between its two ends only
            # changes basis. It cannot generate a second middle holding.
            half=np.sqrt(vertical[0])
            split_at_ends=half[:,None]*bare*half[None,:]
            assert np.allclose(split_at_ends, half[:,None]*(bare*vertical[0])/half[None,:])
            close(read(split_at_ends)-base,parallel)
            original_half=np.exp(-S[q]*H[2])
            original_symmetric=original_half[:,None]*(np.exp(-S[r]*turns)[:,None]*walk)*original_half[None,:]
            close(read(original_symmetric),base)
            renewed = pole(vertical.mean(axis=0))
            # A retained line is averaged only at the endpoints. Its resolvent
            # is the sum of the three resolvents, with poles at both returned
            # values. Repeating the projection at each step gives another pole.
            if r==2:
                assert parallel < renewed < other
            # Direct two-step test with equal mean insertion strength: repeated
            # half-size insertions versus one doubled insertion per two steps.
            two = (bare@bare)*(vertical[0]**2)[None,:]
            alternating = math.log(16/perron(two)[0])/2-base
            # Doubling a mark on alternate steps can strongly condition an
            # almost periodic walk; do not replace the native product by a mean.
            if r!=2:
                close(alternating,0)
            speed = 1/(3*clocks[q])/(3*clocks[r])
            spin_gap = 6*(5/96)*speed*(neutron if r==2 else 1.)
            frequencies[q,r] = spin_gap
            common_mass = neutron*(5/2)**(119/320) + base + 3*incoming[r]/8
            for rec, m in (("a",common_mass),("C",common_mass+spin_gap)):
                rows.append(dict(held_pair=labels[q]+" "+labels[q],rider=labels[r],record=rec,
                    registered_m_over_M=m,parallel_m_over_M=m+parallel,transverse_m_over_M=m+other,
                    each_step_equal_amplitude_m_over_M=m+renewed,
                    retained_orientations_lower_pole_m_over_M=m+min(parallel,other),
                    retained_orientations_upper_pole_m_over_M=m+max(parallel,other),
                    independent_middle_return_m_over_M=m+(rests[2] if r==2 else 0),
                    vertical_mark_every_second_step_m_over_M=m+alternating,
                    parallel_increment_over_M=parallel,transverse_increment_over_M=other,
                    early_recombination_increment_over_M=renewed,
                    registered_m_MeV=m*whole*.51099895069,
                    parallel_m_MeV=(m+parallel)*whole*.51099895069,
                    transverse_m_MeV=(m+other)*whole*.51099895069,
                    spin_gap_over_M=spin_gap,rider_full_clock_over_M=clocks[r],
                    rider_incoming_clock_over_M=incoming[r],parallel_hold_probability=pi@H[2],
                    transverse_hold_probability=pi@H[3],T29_two_site_probability=pi@((x==3)|(x==24)),
                    T29_on_other_outer_line_probability=pi@((x==3)|(x==transverse_receipt_sites[0])),
                    T24_two_site_probability=pi@((x==5)|(x==27)),
                    T29_T24_same_line_cross=-1/32,T29_T24_other_line_cross=1/32))
    for q in (3,4):
        close(neutron*clocks[0]*frequencies[q,0]/frequencies[q,2],clocks[2])
    coherent_odds=check_vertical_overlap(S[2])
    close(coherent_odds,math.tanh(S[2]/4)**2)
    calibrations = {q:return_calibration(walk,x,line,S[q],S[2],S[1]) for q in (3,4)}
    for name in calibrations[3]:
        close(calibrations[3][name],calibrations[4][name])
    for row in rows:
        q = 3 if row["held_pair"] == "k1 k1" else 4
        for name, ratio in calibrations[q].items():
            row["two_rider_first_return_ratio_"+name] = ratio if row["rider"]=="h1" else ""
        row["coherently_filtered_halfstep_stay_to_cross"] = coherent_odds if row["rider"]=="h1" else ""
    return rows, single_controls, read(no_holder), read(no_holder*factor[0]), whole


if __name__=="__main__":
    rows,controls,isolated_turn,isolated_stack,whole=run()
    path=Path(__file__).with_suffix(".csv")
    with path.open("w",newline="",encoding="utf-8") as stream:
        writer=csv.DictWriter(stream,fieldnames=list(rows[0]))
        writer.writeheader()
        for row in rows:
            writer.writerow({key: value if isinstance(value,str) else format(value,".15g") for key,value in row.items()})
    print("Wrote 12 records with the elementary reference mass M in units of MeV:",whole*.51099895069)
    print("One rider with the heavy marks removed: existing turn, turn plus a holding:",isolated_turn,isolated_stack)
    print("Existing single-holder source: extra parallel/transverse shifts with k1 and h2:",controls)
    for row in rows:
        if row["rider"]=="h1":
            print(row["held_pair"], row["record"], "registered, parallel, transverse, reprojection and alternating in M:",
                  *(round(row[k],10) for k in ("registered_m_over_M","parallel_m_over_M","transverse_m_over_M",
                    "each_step_equal_amplitude_m_over_M","vertical_mark_every_second_step_m_over_M")))
