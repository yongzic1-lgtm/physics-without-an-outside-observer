"""Colour and pair-singlet projections for charge-resolved baryon gaps.

Run with the reproduction directory. Exact integer vectors cover the four
three-end compositions. The scalar-envelope comparison uses only the two
elementary currents already present in b22 on each end.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import math
import sys

labels={'d':(0,0),'s':(0,1),'b':(0,2),'c':(1,1)}
pairs=((0,1),(0,2),(1,2))


def add(out,word,n):
    out[word]+=n
    if not out[word]:
        del out[word]


def op(vec,coef,which=(),pair=None):
    """Apply a transposition to the given slot labels and scale amplitudes."""
    result=defaultdict(F)
    for word,n in vec.items():
        new=list(map(list,word))
        for k in which:
            i,j=pair
            new[i][k],new[j][k]=new[j][k],new[i][k]
        add(result,tuple(tuple(end) for end in new),coef*n)
    return result


def plus(*vecs):
    result=defaultdict(F)
    for v in vecs:
        for k,a in v.items():
            add(result,k,a)
    return result


def state(word,spin):
    result=defaultdict(F)
    coeffs={'a':(-1,-1,2),'o':(-1,1,0),'C':(1,1,1)}[spin]
    for pos in range(3):
        ends=[(labels[x][0],int(i==pos),labels[x][1]) for i,x in enumerate(word)]
        for perm in permutations(ends):
            add(result,perm,F(coeffs[pos]))
    return result


def singlet_effect(psi):
    values=[]
    for p in pairs:
        values.extend((op(psi,F(1,12)),op(psi,F(-1,12),(0,),p),
                       op(psi,F(-1,12),(1,),p),op(psi,F(1,12),(0,1),p)))
    return plus(*values)


def dot(u,v):
    return sum(c*v.get(k,0) for k,c in u.items())


def exact():
    for word in ('ddb','dsb','ddc','ssc'):
        for spin in ('aC' if word!='dsb' else 'oaC'):
            psi=state(word,spin); E=singlet_effect(psi)
            norm=dot(psi,psi)
            mean=dot(psi,E)/norm
            second=dot(E,E)/norm
            expected={'ddb':F(0),'dsb':F(0),'ddc':F(1,4),'ssc':F(1,2)}
            assert mean==(F(0) if spin=='C' else expected[word])
            if word in ('ddb','dsb'):
                assert not E
                for p in pairs:
                    assert op(psi,1,(1,),p)==op(psi,1,(2,),p)
                level=plus(*(op(psi,1,(2,),p) for p in pairs))
                assert level==op(psi,3 if spin=='C' else 0)
            def contents(configuration):
                return sorted((s,l) for s,j,l in configuration)
            original=sorted(labels[f] for f in word)
            leak=sum(c*c for k,c in E.items() if contents(k)!=original)/norm
            print(word,spin,'<E>, <E^2>, outside fixed composition',mean,second,leak)
    # Unique colour singlet. The pair Casimir is (U_ij-I/3)/2.
    omega=defaultdict(F)
    for pi in permutations(range(3)):
        sign=(-1)**sum(pi[i]>pi[j] for i,j in pairs)
        omega[tuple((p,) for p in pi)]=F(sign)
    for pair in pairs:
        swapped=op(omega,1,(0,),pair)
        casimir=plus(op(swapped,F(1,2)),op(omega,F(-1,6)))
        assert casimir==op(omega,F(-2,3))


def tests(folder):
    sys.path.insert(0,str(folder))
    from sixth_triples import native_inputs
    _,rests,v,n,data=native_inputs()
    A=data['As']; d,s,b=1,2,4
    M=938.272089420197
    p_d=A*v[d]*v[b]*math.exp(rests[s]); p_s=A*v[s]*v[b]
    t_d=A*v[d]*v[b]; t_s=A*n[s]/rests[b]
    common=6*M*t_d
    low=3*M*(min(p_d,t_d)+min(p_s,t_s))
    high=3*M*(max(p_d,t_d)+max(p_s,t_s))
    print('ddb; dsb using departure, arrival, or both per-end envelopes [MeV]:',
          common,3*M*(p_d+p_s),3*M*(t_d+t_s),low,high)
    print('upper ratio, data ratio; upper after normalizing ddb to data:',
          high/common,20.61/19.09,(high/common)*19.09)
    assert high/common<20.61/19.09


if __name__=='__main__':
    exact()
    tests(Path(sys.argv[1]))
