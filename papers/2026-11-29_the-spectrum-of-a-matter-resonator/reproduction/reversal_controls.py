"""Relative Grover phase, all point-to-flag-pair and endpoint-source weights.

Exact integer polynomial evaluation, followed by rational Krylov compression.
When d=3 mod 4 the folded Clifford line matrices are i times the real matrices
built below.
That common factor cancels from U tensor conjugate(U). Run with --full for
characteristic polynomials of all supported flags, including invisible states.

Python 3.10+ with NumPy and SymPy. No local import, data file or path is used.
From any POSIX directory: python3 /path/to/reciprocal_projection_controls_1129.py
"""
from collections import Counter
from fractions import Fraction
import math
import sys

import numpy as np
import sympy as sp


def expected_support(d,folded,phase):
    if d==5:
        return {0:1360,2:3840,4:480,5:640,10:80}, \
            {(-1,80):48} if phase==-1 else {(-1,80):24,(1,80):24}
    if d==4:
        return {0:2304,2:1152,4:576,8:64}, {(-1,48):8}
    if not folded:
        return {0:336,2:96,3:96,4:24,6:24}, {}
    return ({0:72,2:72},{(-1,12):12}) if phase==-1 else ({0:36,1:96,4:12},{})


def expected_response(d,phase,z):
    if d==5 and phase==-1:
        return sp.Matrix([[12*(38-5*z)/(20*z**2-332*z+1363)]])
    if d==5:
        return sp.diag(30/(149-20*z),15/(2*(44-5*z)))
    if d==3:
        return sp.Matrix([[12/(12-z)]])
    return sp.Matrix([[8/(9*(6-z))]])


def walk(d, folded):
    mask=(1<<d)-1
    pts=[x for x in range(mask+1) if not folded or x.bit_count()%2==0]
    pos={x:i for i,x in enumerate(pts)}
    flags=[(x,j) for x in pts for j in range(d)]
    nodes=np.arange(len(flags))//d
    V=np.eye(len(pts),dtype=np.int64)[nodes]
    step=np.zeros((len(flags),len(flags)),dtype=np.int64)
    lines=[]
    for j in range(d):
        rows=np.zeros((len(pts),len(pts)),dtype=np.int64)
        for x in pts:
            y=x^(1<<j)
            n=(x&((1<<j)-1)).bit_count()
            if folded:
                n+=sum(m for m in range(d) if y&(1<<m))
                y^=mask
            rows[pos[y],pos[x]]=(-1)**n
            for k in range(d):
                step[d*pos[y]+j,d*pos[x]+k]=(-1)**n*(2-d*int(j==k))
        lines.append(rows)
    square=(-1)**(d*(d-1)//2) if folded else 1
    for j,line in enumerate(lines):
        assert np.array_equal(line@line,square*np.eye(len(pts),dtype=int))
        for earlier in lines[:j]:
            assert not np.any(line@earlier+earlier@line)
    assert np.array_equal(step.T@step,d*d*np.eye(len(flags),dtype=int))
    return pts, flags, V, step, sum(abs(m) for m in lines)


def pair_spectrum(d,folded,show_dark):
    pts,flags,V,step,adj=walk(d,folded)
    n=len(flags)
    powers=[np.eye(n,dtype=np.int64)]
    for _ in range(9):
        powers.append(powers[-1]@step)
    v=[V.T @ m for m in powers]
    z=sp.Symbol('z')
    for phase in [-1,1]:
        poly=np.convolve([1,phase],np.convolve([d,0,2*d-4,0,d],
           [d*d,0,-2*d*d+16*d-16,0,d*d]))
        den=128*(d-1)**2*d**18
        weights=[int(a)*d**(18-2*k) for k,a in enumerate(poly)]
        Q=sum(w*u[:,:,None]*u[:,None,:] for w,u in zip(weights,v))
        # V in the single compression is unnormalised; D has a factor 1/d.
        div=math.gcd(d*den,int(np.gcd.reduce(abs(Q).ravel())))
        Q//=div
        unit=Fraction(div,d*den)
        gram=sum(w*(u@V)**2 for w,u in zip(weights,v))
        # Unit of a point-to-adjacent-point entry is unconditionally 1/(4d).
        assert np.array_equal(4*d*gram,den*d*d*(d*np.eye(len(pts),dtype=int)+phase*adj))
        support=np.count_nonzero(Q,axis=0)
        f=pts.index(3)
        origins,ends=np.where((support==2)&(Q[0]!=0)&(Q[f]!=0))
        p=Q[0,origins,ends]
        q=Q[f,origins,ends]
        pairs=Counter((abs(int(a))*unit,np.sign(a)*int(b)*unit) for a,b in zip(p,q))
        count_expected,pairs_expected=expected_support(d,folded,phase)
        assert Counter(support.ravel())==count_expected
        assert pairs=={(Fraction(1,b),Fraction(a,b)):c for (a,b),c in pairs_expected.items()}
        print('d,folded,phase',d,folded,phase,'all',dict(sorted(Counter(support.ravel()).items())),
              'target pair amplitudes, count',pairs,flush=True)
        relevant=abs(p)==abs(q)
        if not np.any(relevant):
            continue
        aa,bb=origins[relevant],ends[relevant]
        et=sum(w*m[aa[:,None],aa]*m[bb[:,None],bb] for w,m in zip(weights,powers))
        kdiv=math.gcd(den,int(np.gcd.reduce(abs(et).ravel())))
        K=sp.Matrix(et//kdiv)*sp.Rational(4*d*kdiv,den)
        assert K==K.T
        if show_dark or (d,folded,phase)==(5,True,-1):
            charpoly=K.charpoly(z)
            if (d,folded,phase)==(5,True,-1):
                assert charpoly.eval(sp.Rational(38,5))!=0
            if show_dark:
                print('full end spectrum',sp.factor(charpoly.as_expr()),flush=True)
        raw=[sp.Matrix((p[relevant]+sg*q[relevant])//2) for sg in [-1,1]]
        active=[u for u in raw if not u.is_zero_matrix]
        cols,cur=sp.zeros(len(aa),0),active
        while True:
            for col in cur:
                aug=cols.row_join(col)
                if aug.rank()>cols.cols:
                    cols=aug
            cur=[K*col for col in cur]
            if all(cols.row_join(col).rank()==cols.cols for col in cur):
                break
        h=cols.T*cols
        acomp=h.inv()*cols.T*K*cols
        G=cols*(acomp-z*sp.eye(acomp.rows)).inv()*h.inv()*cols.T
        factor=sp.Rational(unit.numerator,unit.denominator)*4*d
        actual=sp.Matrix([[sp.factor(factor**2*(u.T*G*t)[0]) for t in active] for u in active])
        assert (actual-expected_response(d,phase,z)).applyfunc(sp.factor)==sp.zeros(*actual.shape)
        if (d,folded,phase)==(5,True,-1):
            w=active[0]
            residual=2*(K*w-9*w)
            assert (residual.T*w)[0]==0 and (residual.T*residual)[0]==(w.T*w)[0]
            assert K*residual==w/2+sp.Rational(38,5)*residual
            negative=(aa.copy(),bb.copy(),K,w)
        if (d,folded,phase)==(5,True,1):
            rr,cc,kminus,wminus=negative
            assert np.array_equal(aa,rr) and np.array_equal(bb,cc)
            # The positive relative phase internally identifies the two halves
            # of the negative source. Retain the signs of the latter source.
            diff=sp.Matrix([wminus[j] if p[j]*q[j]<0 else 0 for j in range(len(p))])
            same=wminus-diff
            assert (diff.T*diff)[0]==(same.T*same)[0]==24
            assert same-diff==2*(kminus*wminus-9*wminus)
            assert kminus*diff==sp.Rational(39,5)*diff+sp.Rational(7,10)*same
            assert kminus*same==sp.Rational(7,10)*diff+sp.Rational(44,5)*same
        print('active',cols.cols,'polynomial',sp.factor(acomp.charpoly(z).as_expr()),
              'resolvent',actual,flush=True)
        for u in active:
            m=(u.T*K*u)[0]/(u.T*u)[0]
            variance=(u.T*K**2*u)[0]/(u.T*u)[0]-m**2
            print('first moment, variance',m,variance,flush=True)
        a=sp.Rational(d, 2*(d*d-d-1))
        print('signed first return divided by elementary amplitude, reciprocal',a,1/a,flush=True)


if __name__=='__main__':
    for d,folded in [(5,True),(3,True),(3,False),(4,False)]:
        pair_spectrum(d,folded,'--full' in sys.argv)
