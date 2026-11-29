"""The spin-one light pair's spectral first moment on the three actual roles.

Run with one argument, the manuscript reproduction folder. The table is used to
verify the 19 heavy-receiver rows. The inequalities are independent of those numbers.
"""
from pathlib import Path
import argparse
import csv
import itertools
import math
import sys
import numpy as np

def swap_spins(i,j):
    b=list(itertools.product((0,1),repeat=3))
    out=np.zeros((8,8))
    for k,word in enumerate(b):
        switched=list(word)
        switched[i],switched[j]=switched[j],switched[i]
        out[b.index(tuple(switched)),k]=1
    return out

def read_rows(path):
    with path.open(encoding="utf-8-sig",newline="") as stream:
        return list(csv.DictReader(stream))

def check(folder):
    left,right=swap_spins(0,1),swap_spins(1,2)
    identity=np.eye(8)
    cycle=left@right
    quartet=(identity+cycle+cycle.T)/3
    triplet=(identity+left)/2-quartet
    singlet=(identity-left)/2
    for p,rank in ((quartet,4),(triplet,2),(singlet,2)):
        assert np.allclose(p@p,p,rtol=0,atol=2e-16)
        assert abs(np.trace(p)-rank)<1e-14
    assert np.allclose(quartet+triplet+singlet, identity)
    assert np.linalg.norm(triplet@singlet)+np.linalg.norm(triplet@quartet)<4e-16
    third=swap_spins(0,2)
    chirality=1j*(cycle-cycle.T)
    assert np.array_equal(cycle+cycle.T,left+right+third-identity)
    assert np.allclose(cycle+cycle.T,3*quartet-identity)
    assert np.linalg.norm(triplet@chirality@triplet)<1e-13
    assert np.linalg.norm(singlet@chirality@singlet)<1e-13
    assert np.linalg.norm(quartet@chirality)<1e-13
    spin_basis=np.asarray([m.ravel() for m in (identity,left,right,third,chirality)])
    assert np.linalg.matrix_rank(spin_basis)==5
    # For three distinct intrinsic responses the two unused-return proposals
    # I and I-2P_a are both reciprocal involutions. A pair singlet can
    # distinguish the proposals with three physical ends and no spin axis.
    compare=(identity-third)/2
    reflection=identity-2*triplet
    assert np.allclose(reflection@reflection,identity)
    assert np.allclose(compare@triplet@compare,.75*compare)
    assert np.allclose(compare@reflection@compare,-.5*compare)
    for action,expected in ((identity,1.),(reflection,.25)):
        amplitude=compare@action@compare
        assert abs(np.vdot(amplitude,amplitude).real/2-expected)<1e-14

    labels='udscbt'
    def word(*parts):
        return ''.join(sorted(parts,key=labels.index))
    energies={(r['content'],r['record']):float(r['baseline_source_m_over_M'])
              for r in read_rows(folder/'ground_spectrum.csv')
              if len(r['content'])==3 and len(set(r['content']))==2}
    def gap(i,q):
        repeated=word(i,i,q)
        return energies[repeated,'C']-energies[repeated,'a']

    rows=read_rows(folder/'pair_spin_closure.csv')
    seen=0
    for row in rows:
        if row['receiver'] not in 'cbt':
            continue
        i,j=row['counted_pair']; q=row['receiver']
        o,a,C,off=[float(row[key]) for key in ('o','a','C','offdiagonal_abs')]
        same=(gap(i,q)+gap(j,q))/2
        assert abs((C-a)-same)<6e-13
        # Subject the multiplicity space to arbitrary complex (axis-independent)
        # off-diagonal terms. It is Hermitian for every phase and magnitude.
        for z in (0,off,1j*off,(1-2j)*off,1j+off):
            levels,state=np.linalg.eigh([[o,z],[np.conj(z),a]])
            weight=abs(state[1,1])**2
            moment=weight*levels[1]+(1-weight)*levels[0]
            assert abs(moment-a)<8e-13
            assert abs(same-(C-levels[1]+(1-weight)*np.ptp(levels)))<8e-13
        seen+=1
        if row['word']=='dsb':
            levels,state=np.linalg.eigh([[o,off],[off,a]])
            M=938.272089420197; w=abs(state[1,1])**2
            print('ddb, dsb diagonal, dsb eigen, ssb [MeV]:',gap('d',q)*M,(C-a)*M,(C-levels[1])*M,gap('s',q)*M)
            print('upper light-triplet probability',w,'additional MeV in lower bound',2*(1-w)*np.ptp(levels)*M)
    assert seen==19
    print('19 mixed compositions verified.')

    Dd=19.09; Dmixed=24.27-3.66
    sxi=math.hypot(.03,.01)+.01
    sdd=math.hypot(.22,.02)
    print('data lower edge and uncertainty bound (arbitrary quoted-entry correlations)',
          2*Dmixed-Dd, 2*sxi+sdd)
    print('squared-norm coherent end addition would require at least',
          (2*math.sqrt(Dmixed)-math.sqrt(Dd))**2)

    sys.path.insert(0,str(folder))
    from sixth_triples import native_inputs
    from scipy.optimize import brentq
    _,rest,speed,incoming,_=native_inputs()
    assert max(incoming[3:])-min(incoming[3:])<1e-14
    for first,second in itertools.combinations('cbt',2):
        one,two=labels.index(first),labels.index(second)
        kappa=(speed[two]*rest[two])/(speed[one]*rest[one])
        repeated_ratio=(gap('s',first)/gap('d',first))/(gap('s',second)/gap('d',second))
        assert abs(kappa-repeated_ratio)<2e-9
        assert kappa>1
    kappa=(speed[4]*rest[4])/(speed[3]*rest[3])
    # The charm gaps are Belle's primary measurements (same Lambda_c reference
    # for the two ddc values). These do not employ the bottom data.
    Dsc=70.7; Ddc=231.98-167.29
    err_sc_high=math.hypot(.9,.1)
    err_dc=math.hypot(.11,.04)+math.hypot(.01,.02)
    def upper(n,k):
        return ((Dd+n*sdd)/2
                *(1+(Dsc+n*err_sc_high)/(k*(Ddc-n*err_dc))))
    def lower(n):
        return Dmixed-n*sxi
    empirical_edge=Dsc*Dd/(Ddc*(2*Dmixed-Dd))
    print('closure kappa and empirical upper bound:',kappa,empirical_edge)
    print('calibrated ssb [MeV] and direct lower bound:',Dd*Dsc/(Ddc*kappa),2*Dmixed-Dd)
    print('upper mixed gap [MeV] and observed mixed gap:',upper(0,kappa),Dmixed)
    print('four-error boxes upper and lower:',upper(4,kappa),lower(4))
    for k in (1.,kappa):
        overlap=brentq(lambda n:upper(n,k)-lower(n),0,12)
        print('first touching error boxes at kappa',k,'in multiples of component errors:',overlap)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('reproduction',type=Path)
    check(parser.parse_args().reproduction)
