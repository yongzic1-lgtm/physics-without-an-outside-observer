"""Intrinsic electric-return candidates and comparisons with released PRad endpoint bins.

Run with Python, NumPy, SciPy and SymPy. No proton mass or radius sets the length
unit. The energy scale is determined by the weak comparison. Source for the bins, pp. 4--5:
https://www.jlab.org/prad/data/readme.pdf
"""
import csv
from fractions import Fraction as F
from itertools import product
from math import cos, exp, factorial, pi, sin, sqrt
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.linalg import eig


POINTS=tuple(x for x in range(32) if x.bit_count()%2==0)
STATES=list(product(POINTS,(-1,1),range(5)))
AT_POINT=[i for i,(x,sig,t) in enumerate(STATES) if x==0]
PREDECESSORS=[[STATES.index((x^(31^(1<<t)),-sig,r)) for r in range(5) if r!=t] for x,sig,t in STATES]
I=sp.Symbol('x')
Bpoly=(I+4)*(I**2-1)*(I**2-3*I+4)*(I**2+3*I+4)*(I**2-I+4)*(I**2+I+4)
Q=sp.Poly(Bpoly,I)
S=sp.div(sp.Poly(Q.eval(4)-Q.as_expr(),I),sp.Poly(4-I,I))
assert S[1].is_zero
POLY=[int(c) for c in S[0].all_coeffs()]


def B(v):
    return [sum(v[j] for j in a) for a in PREDECESSORS]


def centered_inverse(v):
    """Solve (I-B/4)f=v at zero mean, by the adjacency minimal polynomial."""
    assert sum(v)==0
    w=[0]*len(v)
    for c in POLY:
        w=[a+c*b for a,b in zip(B(w),v)]
    w=[F(4,int(Q.eval(4)))*a for a in w]
    assert all(x-F(y,4)==z for x,y,z in zip(w,B(w),v)) and sum(w)==0
    return w


def struck_series(ds):
    """Real Taylor variable y=i k. Eliminate all flags outside the return point."""
    f=[[F(1)]*len(STATES)]
    lam=[F(1)]
    for n in range(1,5):
        v=[F()]*len(STATES)
        for j in range(1,n+1):
            w=B(f[n-j])
            for h,(_,sig,t) in enumerate(STATES):
                v[h]+=((-sig*ds[t])**j)*w[h]/(4*factorial(j))
            if j<n:
                for h in AT_POINT:
                    v[h]-=lam[j]*f[n-j][h]
        lam.append(sum(v)/len(AT_POINT))
        for h in AT_POINT:
            v[h]-=lam[n]
        f.append(centered_inverse(v))
    norm=sum(x*x for x in ds)
    assert lam[1]==lam[3]==0 and lam[2]/norm==F(8,3)
    return F(sum(x**4 for x in ds),norm**2),lam[4]/norm**2


def archival(t,M):
    z=exp(-t/(6*M*M))
    return z**4*(1+z)/(16-8*z-3*z*z-3*z**3)


CHAR=np.array([i for i in product((-1,1),repeat=5) if np.prod(i)==1])
T0=(1-np.eye(5))*.25
STEPS=np.array([[0,0,0],[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2


def persistent(phases):
    # Fourier transform only the 16 discrete relation labels. The 10 by 10
    # compressed Green function still retains the signs and all five arrivals.
    leg=CHAR*np.exp(1j*phases)[None,:]
    mat=np.broadcast_to(np.eye(10,dtype=complex),(16,10,10)).copy()
    mat[:,:5,5:]=-leg[:,:,None]*T0
    mat[:,5:,:5]=-leg.conjugate()[:,:,None]*T0
    green=np.linalg.inv(mat).mean(axis=0)
    vals=1-1/np.linalg.eigvals(green)
    root=min(vals,key=lambda w:abs(w-1))
    assert abs(root.imag)<1e-10
    return root.real


def shell_average(q2,M,grid):
    c,weights=np.polynomial.legendre.leggauss(grid)
    result=0.
    for z,w in zip(c,weights):
        for j in range(2*grid):
            ph=j*pi/grid
            n=[sqrt(1-z*z)*cos(ph),sqrt(1-z*z)*sin(ph),z]
            result+=w*persistent((STEPS@n)*sqrt(q2)/M)/(4*grid)
    return result


def breit_candidates():
    n=np.array([0,1,-1,0,0])/sqrt(2)
    def kernel(k):
        leg=np.exp(1j*k*n)[:,None]
        none=np.zeros((5,5))
        return np.block([[none,leg*T0],[leg.conjugate()*T0,none]])
    def mode(k):
        values,left,right=eig(kernel(k),left=True,right=True)
        i=np.argmin(abs(values-1))
        l,r=left[:,i].conjugate(),right[:,i]
        return l/(l@r),r,values[i]
    slopes=[]
    for k in (.04,.02,.01):
        lp,rp,wp=mode(k/2)
        lm,rm,wm=mode(-k/2)
        site=((lp@rm)*(lm@rp)).real
        prop=kernel(0)
        step=((lp@prop@rm)*(lm@prop@rp)/(wp*wm)).real
        slopes.append(np.array([3*(1-site)/k**2,3*(1-step)/k**2]))
    extrapolated=(4*slopes[-1]-slopes[-2])/3
    assert np.allclose(extrapolated,[-4/15,-5/12],rtol=1e-8)
    print('local two-moving-pole candidate slopes (off normalized G)',extrapolated)


def main():
    breit_candidates()
    coeff=[struck_series(ds) for ds in ((0,1,-1,0,0),(0,1,1,-1,-1),(0,1,1,1,-3))]
    (g0,c0),(g1,c1),(g2,c2)=coeff
    h=(c1-c0)/(g1-g0)
    a=c0-h*g0
    assert c2==a+h*g2
    avg=a+h*F(9,20)
    print('struck return isotropic and anisotropic coefficients and angular average:',a,h,avg)
    print('struck curvature/slope^2:',2*avg/F(8,3)**2)
    for ds in ((0,1,-1,0,0),(0,1,1,-1,-1),(0,1,1,1,-3)):
        ds=np.array(ds)/np.linalg.norm(ds)
        expected=float(a)+float(h)*sum(ds**4)
        k=.03
        slope4=(persistent(k*ds)-1+(8/3)*k**2)/k**4
        assert abs(slope4-expected)<.02
    hbarc=.1973269804593025
    gf=1.1663787e-5
    M=sqrt(1.0268268587191457e-5/gf)
    print('independent weak scale in GeV',M,'length in fm',4*hbarc/M,
          'radius consistency',.84075*M/hbarc,'+/-',.00064*M/hbarc)
    length=hbarc/M
    print('Kac radius, fourth moments Gaussian/struck:',4*length,F(5,3)*412*length**4,120*float(avg)*length**4)
    for beam,low,high in [
        (1.101,(.000215,.99779,.00098,.00253),(.015468,.95565,.00480,.00250)),
        (2.143,(.000700,.99715,.00073,.00131),(.058188,.85109,.00377,.00547))]:
        tl,gl,sl,yl=low
        th,gh,sh,yh=high
        r=gh/gl
        k=archival(th,M)/archival(tl,M)
        p=shell_average(th,M,8)/shell_average(tl,M,8)
        assert abs(p-shell_average(th,M,5)/shell_average(tl,M,5))<3e-10
        stat=sqrt(sh*sh+r*r*sl*sl)/gl
        symin=abs(yh-r*yl)/gl
        symax=(yh+r*yl)/gl
        print(beam,'ratio gaussian persistent data stat unknown-correlation systematic interval:',k,p,r,stat,symin,symax)
    table=Path(__file__).with_name('prad_release_formfactors_1129.csv')
    if table.exists():
        with table.open(encoding='utf-8') as f:
            bins=list(csv.DictReader(f))
        for beam in ('1101','2143'):
            pulls=[]
            for row in (r for r in bins if r['beam_MeV']==beam):
                t,v,s,e=[float(row[x]) for x in ('Q2_GeV2','GE','stat','syst')]
                sigma=sqrt(s*s+e*e)
                pulls.append([t,(archival(t,M)-v)/sigma,(shell_average(t,M,5)-v)/sigma])
            print(beam,'number of bins and largest single-bin marginal residuals',len(pulls),
                  [max(pulls,key=lambda x:abs(x[i]))[i] for i in (1,2)])


if __name__=='__main__':
    main()
