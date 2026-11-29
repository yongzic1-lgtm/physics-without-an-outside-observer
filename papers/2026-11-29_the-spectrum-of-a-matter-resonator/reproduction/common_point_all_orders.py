"""Arbitrary common-return order and exterior-three vertical halves.

Build the original signed five-line step. Integer comparisons check the
one-walk compression, the paired projection weights, and all vertical halves
on the three-end alternating holder, including their orientation.
"""
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

def point_step():
    even=[m for m in range(32) if m.bit_count()%2==0]
    index={m:i for i,m in enumerate(even)}
    A=np.zeros((16,16),dtype=np.int64)
    S=np.zeros((80,80),dtype=np.int64)
    for i,x in enumerate(even):
        for j in range(5):
            y=index[x ^ (31 ^ (1<<j))]
            parity=j+(x & ((1<<j)-1)).bit_count()+(x & 10).bit_count()
            sign=(-1)**parity
            A[y,i]=sign
            for k in range(5):
                S[y*5+j,i*5+k]=sign*(2-5*(j==k))
    assert np.array_equal(A@A,5*np.eye(16,dtype=np.int64))
    assert np.array_equal(S.T@S,25*np.eye(80,dtype=np.int64))
    return A,S

A,S=point_step()
A0=np.abs(A)
incidence=np.repeat(np.eye(16,dtype=np.int64),5,axis=0)
power=np.eye(80,dtype=np.int64)
cheb=[1,1]
for i in range(2,17): cheb.append(2*cheb[-1]-5*cheb[-2])
for n in range(17):
    small=incidence.T@power@incidence
    numerator=cheb[n]*(np.eye(16,dtype=np.int64) if n%2==0 else A)
    denom=5**((n+1)//2)
    assert np.array_equal(small, numerator*(5**(n+1)//denom))
    power=S@power

# Diagonalize the real 80-flag step once, then form the N-end point
# weights independently by multiplying the coefficients of its scalar
# Fourier series entry by entry. For definite-step probabilities the
# complex coordinates on conjugate factors give these same weights.
from scipy.linalg import schur
theta=np.arccos(1/np.sqrt(5.0))
labels=[(sign,k) for sign in (1,-1) for k in (-1,0,1)]
roots=np.array([sign*np.exp(1j*k*theta) for sign,k in labels])
T,V=schur(S.astype(float)/5,output="complex")
classes=np.argmin(abs(np.diag(T)[:,None]-roots[None,:]),axis=1)
proj={}
for i,key in enumerate(labels):
    basis=V[:,classes==i]
    reduced=incidence.T@basis/np.sqrt(5)
    proj[key]=reduced@reduced.conj().T
    assert basis.shape[1]==(24 if key[1]==0 else 8)
state={(1,0):np.ones((16,16),complex)}
for n in range(1,9):
    new={}
    for (sg,k),q in state.items():
        for (tg,l),r in proj.items():
            key=(sg*tg,k+l)
            if key not in new: new[key]=np.zeros((16,16),complex)
            new[key]+=q*r
    state=new
    B=(A if n%2 else A0)/(5**(n/2))
    eye=np.eye(16)
    for (sg,k),q in state.items():
        expected=np.zeros((16,16)) if (k+n)%2 else comb(n,(n-k)//2)*(eye+sg*B)/(2**(n+1))
        assert np.max(abs(q-expected))<1e-12
    if n%2==0:
        m=n//2
        assert np.max(abs(state[(1,0)]-state[(-1,0)]-comb(n,m)*A0/20**m))<1e-13
print("All common-point projection residues through eight systems verified from the 80-flag signed step.")
print("Zero/antiphase difference on adjacent point agreements at two, four, six, eight systems:")
print([sp.Rational(comb(2*m,m),20**m) for m in range(1,5)])

x = sp.Matrix([[0,1],[1,0]])
y = sp.Matrix([[0,-sp.I],[sp.I,0]])
z = sp.diag(1,-1)
one = sp.eye(2)
gam=[sp.kronecker_product(i,j) for i,j in ((x,one),(y,one),(z,x),(z,y),(-z,z))]
trip=list(combinations(range(4),3))
def exterior_three(a):
    return sp.Matrix([[a.extract(I,J).det() for J in trip] for I in trip])
def clean(a):
    return a.applyfunc(sp.simplify)
for g in gam:
    d=exterior_three(g)
    for t in (1,-1):
        h=(sp.eye(4)+t*sp.I*g)/sp.sqrt(2)
        assert clean(exterior_three(h)-(sp.eye(4)-t*sp.I*d)/sp.sqrt(2))==sp.zeros(4)
for a,b in combinations(gam,2):
    j=a*b
    d=exterior_three(j)
    h=(sp.eye(4)+j)/sp.sqrt(2)
    assert clean(exterior_three(h)-(sp.eye(4)+d)/sp.sqrt(2))==sp.zeros(4)
print("All five primitive vertical half-steps on the alternating triple reverse role orientation; all ten tangent-plane half-rotations preserve it.")

# On a spin ray of a registered line k orthogonal to the next one s,
# the two senses ending in the same question have probabilities 0 and 1.
k,s=gam[0],gam[1]
rho=(sp.eye(4)+k)/4
assert sp.trace(rho*s)==0
assert sp.simplify(sp.trace(rho*(sp.eye(4)-sp.I*s)**2/2))==0
