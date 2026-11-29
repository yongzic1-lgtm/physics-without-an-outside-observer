"""The signed and flat steps on the same two four-component systems.

Run python -I -B bell_scalar_channel_1129.py (SymPy). All checks are exact.
"""
from itertools import combinations,product

import sympy as s


def clifford():
    x=s.Matrix([[0,1],[1,0]])
    y=s.Matrix([[0,-s.I],[s.I,0]])
    z=s.diag(1,-1)
    kron=s.kronecker_product
    return [kron(x,s.eye(2)),kron(y,s.eye(2)),kron(z,x),kron(z,y),-kron(z,z)]


def simplify(m):
    return m.applyfunc(lambda x:s.factor(s.expand(x)))


def main():
    I=s.I
    g=clifford()
    one=s.eye(4)
    eye=s.eye(16)
    axes=range(5)
    h,k=0,1
    color=(2,3,4)
    points=tuple(x for x in range(32) if x.bit_count()%2==0)
    face=3
    flips=[31^(1<<j) for j in axes]
    def word(x):
        out=one
        for i in axes:
            if x&(1<<i):
                out=out*g[i]
        return out
    assert word(31)==one
    pairing=g[1]*g[3]
    omega=s.Matrix([pairing[i,j]/2 for i,j in product(range(4),repeat=2)])
    kron=s.kronecker_product
    basis=s.Matrix.hstack(*[kron(word(x),one)*omega for x in points])
    assert basis.H*basis==eye
    left=[basis.H*kron(g[j],one)*basis for j in axes]
    both=[basis.H*kron(g[j],g[j])*basis for j in axes]
    flat=[]
    for j in axes:
        assert both[j]==s.diag(*[(-1)**((x>>j)&1) for x in points])
        compensate=(-1)**j*both[1]*both[3]
        for m in range(j):
            compensate*=both[m]
        swap=left[j]*compensate
        shifts=s.zeros(16)
        for src,x in enumerate(points):
            shifts[points.index(x^flips[j]),src]=1
            p=eye[:,src]*eye[:,src].T
            assert left[j]*p*left[j].H==shifts[:,src]*shifts[:,src].T
        assert swap==shifts
        flat.append(swap)
    result=eye
    for move in flat:
        result*=move
    assert result==eye
    for i,j in combinations(axes,2):
        assert left[i]*left[j]*left[i]*left[j]==-eye
        assert flat[i]*flat[j]*flat[i]*flat[j]==eye
    laplace=5*eye-sum(flat,s.zeros(16))
    q=s.symbols('q',positive=True,real=True)
    den=(2*q*q+6)
    source=eye[:,points.index(face)]-eye[:,0]
    w=s.zeros(16,1)
    w[0]=q
    w[points.index(face)]=-q
    for i,j in combinations(color,2):
        z=(1<<i)|(1<<j)
        w[points.index(z)]=-1
        w[points.index(z^face)]=1
    z=7-q
    assert simplify((laplace-z*eye)*w+((4-z)*(8-z))*source)==s.zeros(16,1)
    quarter=s.diag(*[I**((-1)**((x>>h)&1)) if (x&28).bit_count()==2 else 1 for x in points])
    real_flip=s.diag(*[-1 if (x&28).bit_count()==2 else 1 for x in points])
    probes=[basis.H*kron(g[i],g[j])*basis for i,j in product(axes,repeat=2)]
    area=basis.H*kron(I*g[h]*g[k],I*g[h]*g[k])*basis
    assert area==-both[h]*both[k]
    def correlation(v):
        return s.Matrix(5,5,lambda i,j:s.factor((v.H*probes[5*i+j]*v)[0]/den))
    def operator(v):
        return sum((a*word(x) for a,x in zip(v,points)),s.zeros(4))
    middle=g[h]*g[k]
    colour_plane=sum((g[i]*g[j] for i,j in combinations(color,2)),s.zeros(4))
    axis=g[color[0]]-g[color[1]]+g[color[2]]
    assert simplify(middle*colour_plane-axis)==s.zeros(4)
    assert simplify(operator(w)-(one-middle)*(q*one-colour_plane))==s.zeros(4)
    assert simplify(operator(quarter*w)-(one-middle)*(q*one-I*axis))==s.zeros(4)
    assert simplify(operator(real_flip*w)-(one-middle)*(q*one+colour_plane))==s.zeros(4)
    matrices=[]
    plane_matrices=[]
    for change in (eye,quarter,real_flip):
        v=change*w
        model=change*laplace*change.H
        assert change*source==source and change.H*change==eye
        assert simplify((model-z*eye)*v+((4-z)*(8-z))*source)==s.zeros(16,1)
        assert all(s.simplify(v[i]*s.conjugate(v[i])-w[i]**2)==0 for i in range(16))
        u=operator(v)
        assert simplify(u.H*u-den*one)==s.zeros(4)
        assert area*v==-v
        r=correlation(v)
        assert r[h,h]==r[k,k]==0
        assert r[h,k]==-r[k,h]
        for c in color:
            assert s.factor(r[c,c]-(q**2-1)/(q**2+3))==0
        cmat=r[2:,2:]
        assert s.factor(cmat.det()-r[h,k]**2)==0
        assert s.factor(s.trace(cmat.T*cmat)-1-2*r[h,k]**2)==0
        def sharp(m):
            return pairing*m.T*pairing.H
        complementary=[-I*g[h]*g[k]*g[c] for c in color]
        plane=s.Matrix(3,3,lambda i,j:s.factor((v.H*basis.H*
                       kron(g[color[i]],complementary[j])*basis*v)[0]/den))
        for chiral in (cmat+plane,cmat-plane):
            assert simplify(chiral.T*chiral-s.eye(3))==s.zeros(3)
            assert s.factor(chiral.det())==1
        common=s.factor(s.trace(u*sharp(u))/(4*den))
        assert s.factor(common*s.conjugate(common)-r[h,k]**2)==0
        plane_matrices.append(plane)
        matrices.append(r)
    r0,r1,r2=matrices
    c=(q*q-3)/(q*q+3)
    assert r0[h,k]==r2[h,k]==-1 and s.factor(r1[h,k]+c)==0
    for i,j in combinations(color,2):
        diff=lambda r:s.factor(r[j,i]-r[i,j])
        assert diff(r0)==4*q/(q*q+3) and diff(r1)==0 and diff(r2)==-4*q/(q*q+3)
    for id_,plane in enumerate(plane_matrices):
        if id_!=1:
            assert plane==s.zeros(3)
        else:
            for i,j in product(range(3),repeat=2):
                assert s.factor(plane[i,j]**2-(0 if i==j else (2*q/(q**2+3))**2))==0
    # A true change of the complete description transports the questions too.
    v=quarter*w
    for p in probes:
        assert s.expand((v.H*(quarter*p*quarter.H)*v-w.H*p*w)[0])==0
    # A conservative discrete current applied to the two-system density matrix
    # circulates without a sign; its natural intensity-only Bell state lacks
    # the crossed responses. Verify this for the entire off-diagonal tensor.
    mixture=s.diag(*[x**2/den for x in w])
    for i,j in product(axes,repeat=2):
        measured=s.factor(s.trace(mixture*probes[5*i+j]))
        assert measured==(r0[i,j] if i==j else 0)
    assert s.factor(s.trace(mixture*area))==-1
    print('All 16 sites, 80 native moves, 10 square comparisons and both dual-plane rotations verified.')
    print('Same-direction readings, any displayed lift:',tuple(r0.diagonal()))
    print('R_hk, canonical / conditional quarter / conditional sign:',*[x[h,k] for x in matrices])
    print('R_ba-R_ab in the three lifts:',*[s.factor(x[3,2]-x[2,3]) for x in matrices])
    print('Same h,k oriented-plane product: -1 for all phases and the incoherent mixture.')
    print('det(R_color)=R_hk^2, trace(R_color^T R_color)=1+2 R_hk^2 verified.')
    print('Complementary line-plane correlation, all six crossed moduli:',2*q/(q*q+3))
    print('Common action at the original agreement gives return probability R_hk^2.')


if __name__=='__main__':
    main()

