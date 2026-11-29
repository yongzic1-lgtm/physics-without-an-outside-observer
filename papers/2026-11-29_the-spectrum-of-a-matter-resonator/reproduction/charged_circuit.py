"""Integer and Gram transmission on a lineage between two returns to one of its genuine turns."""
import itertools, math
import numpy as np
x=np.array([[0,1],[1,0]]);y=np.array([[0,-1j],[1j,0]]);z=np.diag([1.,-1.]);I=np.eye(2)
gam=[np.kron(x,I),np.kron(y,I),np.kron(z,x),np.kron(z,y),-np.kron(z,z)]
p=[mask for mask in range(32) if mask.bit_count()%2==0]
point_words=[]
for mask in p:
 C=np.eye(4)
 for j,g in enumerate(gam):
  if mask & (1<<j):C=C@g
 point_words.append(C)
V=np.kron(np.eye(16),np.ones((5,1))/math.sqrt(5))
R=np.zeros((80,80))
for ix,(mask,C) in enumerate(zip(p,point_words)):
 for j,g in enumerate(gam):
  iy=p.index(mask^(31^(1<<j)))
  coeff=np.vdot(point_words[iy],g@C)/4
  assert abs(coeff.imag)<1e-15 and abs(coeff.real)==1
  R[5*iy+j,5*ix+j]=coeff.real
S=R@np.kron(np.eye(16),np.ones((5,5))-np.eye(5))
P=abs(S)/4
U=R@(2*V@V.T-np.eye(80))
np.testing.assert_allclose(U.T@U,np.eye(80),rtol=0,atol=2e-15)
E16=np.eye(16)
L=E16+sum(np.kron(g,g) for g in gam)
_,ev=np.linalg.eigh(L);Omega=ev[:,-1]
swap=E16.reshape(4,4,16).swapaxes(0,1).reshape(16,16)
face=np.kron(-1j*gam[0]@gam[1],np.eye(4))@Omega
psi=(Omega+face)/math.sqrt(2)
T=[E16,-swap,-4*np.outer(Omega,Omega.conj())]
def Gram(state):
 B=np.column_stack([op@state for op in T])
 return B.conj().T@B
gstar=Gram(psi)
np.testing.assert_allclose(gstar,[[1,0,-2],[0,1,-2],[-2,-2,8]],atol=1e-13)
grams=[]
for mask in p:
 C=np.eye(4)
 for j,g in enumerate(gam):
  if mask & (1<<j): C=C@g
 grams.append(Gram(np.kron(C,np.eye(4))@psi).real)
np.testing.assert_allclose(np.linalg.det(grams),0,atol=1e-12)
GHS=np.array([[np.trace(a.T.conj()@b).real/16 for b in T] for a in T])
h,k=0,1; fr=k;to=5*p.index(30)
Q=P.copy();Q[to,fr]=0
start=np.eye(80)[:,to]
visits=np.linalg.solve(np.eye(80)-Q,start)
cnt=P*visits[None,:]
np.testing.assert_allclose(visits,4.,atol=2e-12)
np.testing.assert_allclose(cnt[P>0],1.,atol=5e-13)
echo=cnt.sum(axis=0).reshape(16,5).sum(axis=1)
m=np.zeros_like(cnt); kept=np.zeros_like(cnt)
for a,q_ in zip(*np.nonzero(P)):
 px,prev=p[q_//5],q_%5
 kept[a,q_]=px!=0 and (px,prev)!=(30,h)
 m[a,q_]=(6+int(a%5==h))*kept[a,q_]
np.testing.assert_allclose((cnt*m).sum(),1836,atol=1e-10)
for lab,weights in [('all',cnt),('retained',cnt*kept),('scored',cnt*m)]:
 point=weights.sum(axis=0).reshape(16,5).sum(axis=1)
 G=np.einsum('i,ijk->jk',point/point.sum(),grams)
 if lab=='all':
  np.testing.assert_allclose(G,GHS,atol=2e-14);np.testing.assert_allclose(G,(5*np.eye(3)-np.ones((3,3)))/4,atol=2e-14)
 print(lab,'weights',set(np.round(point,7)),G,'det native 4G/5',np.linalg.det(4*G/5),'normmax',np.linalg.det(G)/max(np.linalg.eigvalsh(G))**3)

# Any Euler circuit is one physical recurrence to the charged turn, with no
# averaging. Generate one; the incidence proof below covers every ordering.
adj={j:list(np.flatnonzero(P[:,j])) for j in range(80)}
stk=[to];reverse=[]
while stk:
 j=stk[-1]
 if adj[j]:stk.append(adj[j].pop())
 else:reverse.append(stk.pop())
tour=reverse[::-1]
turns=list(zip(tour[:-1],tour[1:]))
idx=turns.index((fr,to))
turns=turns[idx+1:]+turns[:idx+1]
assert turns[0][0]==to and turns[-1]==(fr,to)
assert len(turns)==len(set(turns))==320 and sum(m[v,u] for u,v in turns)==1836
counts=np.bincount([u//5 for u,v in turns],minlength=16)
np.testing.assert_array_equal(counts,np.repeat(20,16))
local_amplitudes=np.array([U[v,u] for u,v in turns])
np.testing.assert_allclose(abs(local_amplitudes),2/5,atol=5e-16)
assert np.prod(np.sign(local_amplitudes))==1
np.testing.assert_allclose(np.einsum('i,ijk->jk',counts/320,grams),GHS,atol=2e-14)
euler_height=-np.log(abs(local_amplitudes)).sum()/(6*len(turns))
np.testing.assert_allclose(euler_height,math.log(5/2)/6,atol=1e-14)
print('Euler circuit: 320 distinct true turns, L=320, N=1836, positive sign; height',euler_height)

# A present comparison is a relative walk. Either participant can occupy the
# moving role. The same cycle Gram is obtained by moving the second instead.
other=[]
for mask in p:
 C=np.eye(4)
 for j,g in enumerate(gam):
  if mask & (1<<j):
   C=C@g
 other.append(Gram(np.kron(np.eye(4),C)@psi).real)
np.testing.assert_allclose(np.mean(other,axis=0),GHS,atol=2e-14)
np.testing.assert_allclose(Omega.conj()@L@Omega,6.,atol=2e-14)
t0=np.linalg.det(4*GHS/5).real; height=-math.log(t0)/6
# If both marks occupy the same turns their compensation is exact per turn.
np.testing.assert_allclose(P*(t0*math.exp(6*height))**kept,P,atol=2e-15)
# Keep the common transmission on all retained turns but reference its energy
# to the *single genuine electron turn*. The exact Palm mass of a first return
# then measures a different compensation.
weighted=P*t0**kept
cut=weighted.copy();cut[to,fr]=0
F=weighted[to,fr]*np.linalg.solve(np.eye(80)-cut,start)[fr]
print('matched-support height',height,'true-turn compensation',-math.log(F),'return',F)

# The signed finite current and unsigned point response can also carry both
# phase marks before elimination. At nonzero marks the unmarked Bass conversion
# is retained as an explicitly specified comparison.
from scipy.optimize import brentq
star=[p.index(31^(1<<i)) for i in range(5)]
Vstar=V[:,star]
dip=np.eye(16)[:,p.index(3)]-np.eye(16)[:,0];b80=V@dip
true=np.zeros_like(P);true[to,fr]=1
def schur(ss,mark,t):
 u=2/(5-ss+math.sqrt((5-ss)**2-16))
 phase=np.exp(t*mark); eye=np.eye(80)
 G=Vstar.T@np.linalg.solve(eye-u*S*phase,Vstar)
 D=(np.eye(5)-np.linalg.inv(G))/(2/5)
 H=5*u/(4*(1-u*u))*(b80@np.linalg.solve(eye-4*u*P*phase,b80)-2/5)
 return ss-np.linalg.det(D)+np.linalg.det(D[2:,2:])**2*H
st=brentq(lambda ss:schur(ss,m,0),-0.00007,-0.00002,xtol=1e-16)
hprobe=3e-11
responses=[schur(st,mark,1j*hprobe).imag/hprobe for mark in (m,true)]
ratio=responses[0]/responses[1]
np.testing.assert_allclose(st,-0.000041699110809994,atol=1e-15)
np.testing.assert_allclose(ratio,1183.51859663,rtol=3e-9)
print('common native point zero',st,'two-mark derivative ratio',ratio)

# First-return witnesses. The marked turn is traversed at the final step only.
def read_word(word):
 q=to;N=0;sign=1;electron_hits=[]
 for n,c in enumerate(word,1):
  line='hkabc'.index(c);pt=p[q//5]^(31^(1<<line));j=5*p.index(pt)+line
  assert S[j,q]!=0
  N+=int(m[j,q]);sign*=int(S[j,q])
  if true[j,q]:electron_hits.append(n)
  q=j
 assert q==to and electron_hits==[len(word)]
 return N,sign
assert [read_word(w) for w in ('akhakh','kahakh')]==[(25,-1),(25,1)]
assert [read_word(w) for w in ('kckbhcbhkhkh','khkchchckckh')]==[(50,-1),(51,-1)]
print('four equal-length first-return witnesses verified.')
