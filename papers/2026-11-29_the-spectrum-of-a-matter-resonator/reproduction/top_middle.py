"""An additional middle holding on the joint walk of two identical heavy ends.

Run python -B top_middle.py from this reproduction directory. The heavy pair
holds line a; the middle rider turns on h. Its extra holding is tested on a
or on another line c. The same relation between these lines is retained on
every step. The output modifies only the two s,t,t spin readings, relative
to their values computed by sixth_triples.py. The c,c and b,b cases check
the calculation against their direct 80-state walks. The file records mass
ratios to M. No empirical masses enter.
"""

import csv
from itertools import product
from pathlib import Path

import mpmath as mp
import numpy as np

from middle_return import graph, perron
from sixth_triples import LABELS, locked_with_rider, native_inputs, solve


# h (rider), a (heavy pair), c (transverse mark), and two unmarked directions.
H, A, C, O = range(4)
sizes = (1,1,1,2)
states = tuple(product((0,1),(0,1),range(4)))
index = {state:i for i,state in enumerate(states)}
marks = ('baseline','parallel','transverse')


def energy_potential(bit, previous):
    # Exponents of an exact diagonal similarity. The four classes are
    # A=(0,non-a), B=(0,a), C=(1,non-a), D=(1,a), with values 0,-1,-2,0.
    if bit == 0:
        return -int(previous == A)
    return 0 if previous == A else -2


def scaled_blocks(w, mark):
    """rho(W)=z*rho(B0+z*B1+z**2*B2), where z=exp(-2*S_Q/3)."""
    blocks = [mp.matrix(16) for _ in range(3)]
    for col,(a,c,prev) in enumerate(states):
        held = a if mark == 'parallel' else c if mark == 'transverse' else 0
        for new,size in enumerate(sizes):
            count = size-int(prev == new)
            if not count:
                continue
            aa,cc = a^(new!=A),c^(new!=C)
            row = index[aa,cc,new]
            power = 3*a-1+energy_potential(a,prev)-energy_potential(aa,new)
            assert power in (0,1,2)
            blocks[power][row,col] += count * w**(held+int(new==H))
    return blocks


def triples(w, mark):
    """Three minimally held departures: a,p,q with p,q unequal and non-a.

    We start at bit a=0 just before a, and retain the bit c until the next
    such departure. The old incoming line is immaterial because it is not a.
    """
    matrix = mp.matrix(2)
    for old in (0,1):
        for p in (0,1,3,4):
            for q in (0,1,3,4):
                if p == q:
                    continue
                a,c,weight = 0,old,mp.mpf(1)
                for new in (2,p,q):
                    held = a if mark == 'parallel' else c if mark == 'transverse' else 0
                    weight *= w**(held+int(new==0))
                    a ^= (new!=2)
                    c ^= (new!=3)
                assert a == 0
                matrix[c,old] += weight
    return matrix


def limiting_root(w, mark):
    k = 6*(1+w)
    if mark == 'parallel':
        k *= w
    if mark == 'transverse':
        k = (w+2)*(w+w*w)+(4*w+2)*w**mp.mpf('1.5')
    return mp.root(k,3)


def perron_certificate(w, mark, blocks):
    """Construct a positive right eigenvector of B0 from the two-bit return."""
    k = triples(w,mark)
    u = mp.matrix([mp.sqrt(w),1] if mark == 'transverse' else [1,1])
    rho = limiting_root(w,mark)
    assert mp.norm(k*u-rho**3*u, mp.inf) < mp.mpf('1e-60')
    seed = mp.matrix(16,1)
    for c in (0,1):
        seed[index[0,c,H]] = u[c]
    b0,b1,b2 = blocks
    b = b0*seed/rho
    cc = b0*b/rho
    aa_d = b0*cc/rho
    x = b+cc+aa_d
    assert min(x)>0 and mp.norm(b0*x-rho*x,mp.inf)<mp.mpf('1e-60')
    # For the supplied 3/4<w<1, 1<rho<4. The lightest edge has weight
    # >=(3/4)^2. A seed bit carries >=sqrt(3/4), and B,C and A/D are each
    # reached within 3 positive steps. Thus every coordinate is at least
    # (9/64)^3 sqrt(3/4), while the total of each level is at most 2*4^3.
    # B1+B2 has at most 4 exits per column and 16 columns. Collatz gives
    # 0 <= log(rho(B(z))/rho(B0)) <= 4,000,000 z for 0<z<=1.
    assert mp.mpf('.75') < w < 1 and 1 < rho < 4
    floor = (mp.mpf(9)/64)**3 * mp.sqrt(mp.mpf(3)/4)
    assert min(x)>=floor and max(x)<=128 and 64*128/floor<4_000_000
    assert all(sum(b1[i,j]+b2[i,j] for i in range(16))<=4 for j in range(16))
    # The same exact construction gives the tighter, data-dependent bound.
    error_coefficient = max(value/rho/coord for value,coord in zip((b1+b2)*x,x))
    return rho,error_coefficient


def direct_80(strength, middle, mark):
    x,line,walk,_,_ = graph()
    heavy_bit = (x>>2)&1
    middle_bit = (heavy_bit if mark=='parallel' else ((x>>3)&1) if mark=='transverse'
                  else np.zeros_like(x))
    weighted = (np.exp(-middle*(line==0))[:,None]*walk
                *np.exp(-2*strength*heavy_bit-middle*middle_bit)[None,:])
    return np.log(4/perron(weighted)[0])


def finite_log(strength, w, mark):
    z = mp.exp(-2*mp.mpf(str(strength))/3)
    blocks = scaled_blocks(w,mark)
    rho0,coef = perron_certificate(w,mark,blocks)
    b0,b1,b2 = blocks
    if strength<50:  # finite-strength check against the unscaled 80-state walk
        scaled = np.array((b0+z*b1+z*z*b2).tolist(),dtype=float)
        rho = max(np.linalg.eigvals(scaled).real)
        return -mp.log(z)+mp.log(4/rho),coef*z
    limit = -mp.log(z)+mp.log(4/rho0)
    return limit,coef*z


def main():
    mp.mp.dps = 78
    strengths,_,_,_,_ = native_inputs()
    middle = strengths[2]
    w = mp.exp(-mp.mpf(str(middle)))
    roots = {mark: limiting_root(w,mark) for mark in marks}
    shifts = {mark:mp.log(roots['baseline']/roots[mark]) for mark in marks[1:]}
    assert abs(shifts['parallel']-mp.mpf(str(middle))/3)<mp.mpf('1e-70')
    # rho_parallel^3 - rho_transverse^3 = w(1-sqrt(w)) times this positive polynomial.
    y = mp.sqrt(w)
    assert abs(roots['parallel']**3-roots['transverse']**3
               -w*(1-y)*(y**3+5*y**2+2*y+4))<mp.mpf('1e-68')
    rows_path=Path(__file__).with_name('middle_return.csv')
    with rows_path.open(encoding='utf-8',newline='') as stream:
        reference = {(r['held_pair'],r['record']):r for r in csv.DictReader(stream) if r['rider']=='h1'}
    for i in (3,4):
        computed = {m:finite_log(strengths[i],w,m)[0] for m in marks}
        for mark in marks:
            assert abs(float(computed[mark])-direct_80(strengths[i],middle,mark))<3e-11
        controls={m:computed[m]-computed['baseline'] for m in marks[1:]}
        for rec in ('a','C'):
            previous = reference[(f'{LABELS[i]} {LABELS[i]}',rec)]
            for m in marks[1:]:
                assert abs(float(controls[m])-float(previous[m+'_increment_over_M']))<2e-11
        print(f"{LABELS[i]} pair checked: parallel {float(controls['parallel']):.12f}, "
              f"transverse {float(controls['transverse']):.12f}")
    strength=strengths[5]
    baseline,err0=finite_log(strength,w,'baseline')
    error={}
    for m in marks[1:]:
        value,err=finite_log(strength,w,m)
        assert abs(value-baseline-shifts[m]) < mp.mpf('1e-70')
        # Both errors lie on the same side of their limits.
        error[m]=max(err,err0)
    # Export an outward-rounded bound obtained from the analytic coefficient
    # rather than the final digits of a numerically evaluated eigenvector.
    certified_bound = '2.24e-214'
    assert max(error.values())<4_000_000*mp.exp(-2*mp.mpf(str(strength))/3)<mp.mpf(certified_bound)
    assert abs(float(baseline)-locked_with_rider(strength,middle))<3e-12
    assert abs(float(baseline+shifts['parallel'])-locked_with_rider(strength+middle/2,middle))<3e-12
    baseline_rows = solve()[0][2,5,5]
    result = []
    for rec,(mass,split) in baseline_rows.items():
        assert split == 0
        result.append(dict(word='h1 k2 k2',spin='1/2' if rec=='a' else '3/2',record=rec,
             baseline_m_over_M=mass,parallel_m_over_M=mass+float(shifts['parallel']),
             transverse_m_over_M=mass+float(shifts['transverse']),
             parallel_increment_over_M=float(shifts['parallel']),
             transverse_increment_over_M=float(shifts['transverse']),
             spin_gap_over_M=baseline_rows['C'][0]-baseline_rows['a'][0],
             parallel_finite_limit_error_bound=certified_bound,
             transverse_finite_limit_error_bound=certified_bound))
    assert len(result)==2
    for key in ('parallel_m_over_M','transverse_m_over_M'):
        assert abs(result[1][key]-result[0][key]-result[0]['spin_gap_over_M'])<2e-13
    path=Path(__file__).with_suffix('.csv')
    with path.open('w',newline='',encoding='utf-8') as stream:
        out=csv.DictWriter(stream,fieldnames=result[0].keys())
        out.writeheader()
        for row in result:
            out.writerow({k:format(v,'.16g') if isinstance(v,float) else v for k,v in row.items()})
    print(f"k2 pair: parallel {float(shifts['parallel']):.12f}, transverse {float(shifts['transverse']):.12f}.")
    print('Certified upper bound on the finite-strength correction to either limiting shift:',certified_bound)
    print('Wrote',path.name)


if __name__=='__main__':
    main()
