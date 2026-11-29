"""Two-site source comparison on the unfolded five-cube and the folded seven-cube.

Python 3.10+ with NumPy and SymPy. All input is constructed here. From any
POSIX directory run python3 /path/to/reciprocal_dimension_1129.py.
"""
from fractions import Fraction
import math
from collections import Counter
import numpy as np
import sympy as sp


def right_clifford_walk(d, folded):
    # Right multiplication by e_j, then (in the folded case) by the volume
    # element. For d=7 a common factor i makes the signed involutions Hermitian.
    # It cancels on the relative walk, so all arrays below are real integers.
    mask=(1<<d)-1
    points=[x for x in range(mask+1) if not folded or x.bit_count()%2==0]
    pos={x:i for i,x in enumerate(points)}
    m=len(points)
    rawV=np.kron(np.eye(m,dtype=np.int64),np.ones((d,1),dtype=np.int64))
    R=np.zeros((m*d,m*d),dtype=np.int64)
    lines=[]
    for j in range(d):
        line=np.zeros((m,m),dtype=np.int64)
        for x in points:
            y=x^(1<<j)
            swaps=(x>>(j+1)).bit_count()
            if folded:
                swaps+=sum(d-1-r for r in range(d) if y&(1<<r))
                y^=mask
            line[pos[y],pos[x]]=1 if swaps%2==0 else -1
        lines.append(line)
        R[j::d,j::d]=line
    square=(-1)**(d*(d-1)//2) if folded else 1
    for j,g in enumerate(lines):
        assert np.array_equal(g@g,square*np.eye(m,dtype=int))
        assert all(not (g@h+h@g).any() for h in lines[:j])
    step=R@(2*rawV@rawV.T-d*np.eye(m*d,dtype=np.int64))
    assert np.array_equal(step.T@step,d*d*np.eye(m*d,dtype=int))
    return points,rawV,step,sum(abs(g) for g in lines)


def run(d,folded):
    pts,V,step,adj=right_clifford_walk(d,folded)
    n=step.shape[0]
    powers=[np.eye(n,dtype=np.int64)]
    for _ in range(9):
        powers.append(powers[-1] @ step)
    v=[V.T @ m for m in powers]
    z=sp.Symbol('z')
    for phase in [-1,1]:
        poly=np.convolve([1,phase],np.convolve([d,0,2*d-4,0,d],
           [d*d,0,-2*d*d+16*d-16,0,d*d]))
        den=128*(d-1)**2*d**18
        weights=[int(a)*d**(18-2*k) for k,a in enumerate(poly)]
        # Bound every intermediate integer accumulated below using norms.
        assert sum(abs(int(a)) for a in poly)*d**18 < 2**63
        assert all(abs(u).max()<=d**k for k,u in enumerate(v))
        f=pts.index(3)
        assert adj[0,f]==0
        def from_pt(x):
            return sum(w*u[x,:,None]*u[x,None,:] for w,u in zip(weights,v))
        g,h=from_pt(0),from_pt(f)
        rows,cols=np.where((g!=0)&(h!=0))
        others=[j for j in range(len(pts)) if j not in [0,f]]
        for j in others:
            out=sum(w*u[j,rows]*u[j,cols] for w,u in zip(weights,v))
            rows,cols=rows[out==0],cols[out==0]
        p,q=g[rows,cols],h[rows,cols]
        pairs=Counter((Fraction(abs(int(a)),d*den),Fraction(int(np.sign(a))*int(b),d*den)) for a,b in zip(p,q))
        count,denom=(24,80) if d==5 else (80,168)
        assert pairs=={(Fraction(1,denom),-Fraction(1,denom)):count}
        print("d,folded,phase",d,folded,phase,"two-end counts",pairs,flush=True)
        if len(p)==0:
            continue
        unit=math.gcd(*[abs(int(a)) for a in p])
        assert np.all(abs(q)==abs(p))
        et=sum(w*m[rows[:,None],rows]*m[cols[:,None],cols] for w,m in zip(weights,powers))
        kdiv=math.gcd(den,int(np.gcd.reduce(abs(et).ravel())))
        K=sp.Matrix(et//kdiv)*sp.Rational(4*d*kdiv,den)
        a,b=p//unit,q//unit
        active=[u for u in (sp.Matrix((a-b)//2),sp.Matrix((a+b)//2)) if not u.is_zero_matrix]
        W,cur=sp.zeros(len(rows),0),active
        while True:
            for col in cur:
                aug=W.row_join(col)
                if aug.rank()>W.cols:
                    W=aug
            cur=[K*col for col in cur]
            if all(W.row_join(col).rank()==W.cols for col in cur):
                break
        B=W.T*W
        J=B.inv()*W.T*K*W
        factor=sp.Rational(4*unit,den)
        G=W*(J-z*sp.eye(J.rows)).inv()*B.inv()*W.T
        actual=sp.Matrix([[sp.factor(factor**2*(a.T*G*b)[0]) for b in active] for a in active])
        expected=(12/(61-8*z) if d==5 else 280/(3*(461-42*z)))
        assert len(active)==1 and W.cols==1 and sp.factor(actual[0]-expected)==0
        print('Krylov',W.cols,'resolvent',actual,flush=True)
        for u in active:
            m=(u.T*K*u)[0]/(u.T*u)[0]
            var=(u.T*(K*K)*u)[0]/(u.T*u)[0]-m**2
            print('moments',m,var,flush=True)
    t=Fraction(1,d-1)
    g=(1+(d-2)*t*t)/((1+(d-1)*t*t)**2-d*t*t)
    first=1-1/g
    assert first==-Fraction(1,d*d-d-1)
    area=(-first)/Fraction(2,d)
    print('1/a_d',1/area,flush=True)


if __name__=="__main__":
    for args in [(5,False),(7,True)]:
        run(*args)
