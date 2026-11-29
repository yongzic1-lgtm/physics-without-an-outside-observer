"""Exact complete native side-half-turn response on a conjugate pair and three common-orbital ends.

The spectators are the three inherited levels and the two spin states. The first
bit of an end is its side, measured in the participant's own h,k plane.
Uses integer matrices on unnormalised symmetric monomials. Requires NumPy only.
"""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb, factorial, prod
import numpy as np

ends = range(12)
triples = list(combinations_with_replacement(ends, 3))
idx = {t:i for i,t in enumerate(triples)}
d = len(triples)
g = np.array([prod(factorial(k) for k in Counter(t).values()) for t in triples], dtype=np.int64)
side = lambda i: i//6
spin = lambda i: i%2
nside = np.array([sum(map(side,t)) for t in triples])
I = np.eye(d, dtype=np.int64)
raw = np.zeros_like(I)
allflip = np.zeros_like(I)
side_swaps = np.zeros_like(I)
spin_swaps = np.zeros_like(I)

for j,t in enumerate(triples):
    for flips in product(range(2), repeat=3):
        got = tuple(sorted((y+6)%12 if f else y for y,f in zip(t,flips)))
        phase = (-1)**sum(side(y)*f for y,f in zip(t,flips))
        raw[idx[got],j] += phase
        if flips == (1,1,1):
            allflip[idx[got],j] += phase
    for i,k in combinations(range(3),2):
        s = list(t)
        s[i] = t[i]%6+6*side(t[k])
        s[k] = t[k]%6+6*side(t[i])
        side_swaps[idx[tuple(sorted(s))],j] += 1
        s = list(t)
        s[i] = t[i] - spin(t[i]) + spin(t[k])
        s[k] = t[k] - spin(t[k]) + spin(t[i])
        spin_swaps[idx[tuple(sorted(s))],j] += 1

assert np.array_equal(raw.T @ (g[:,None]*raw), 8*g[:,None]*I)
for p in (side_swaps,spin_swaps):
    assert np.array_equal(p@p,3*p)
    assert np.array_equal(p.T*g, g[:,None]*p)
assert np.array_equal(side_swaps@spin_swaps,spin_swaps@side_swaps)
K = raw-2*(I+allflip)
KK = K.T @ (g[:,None]*K)
B = np.array([[1,3,3,1],[3,1,1,3],[3,1,1,3],[1,3,3,1]])
sectors = []
for n in range(4):
    i = np.flatnonzero(nside==n)
    dot = np.ix_(i,i)
    P3 = side_swaps[dot]
    Iq = I[dot]
    P1 = 3*Iq-P3
    S3 = spin_swaps[dot]
    assert np.array_equal(3*KK[dot], (8*comb(3,n))*g[i,None]*P3)
    for m in range(4):
        j=np.flatnonzero(nside==m)
        A=raw[np.ix_(j,i)]
        cn = 4 if n in (1,2) and m in (1,2) else 0
        assert np.array_equal(3*A.T @ (g[j,None]*A),g[i,None]*(B[m,n]*P3+cn*P1))
    d3,d1 = (int(p.trace())//3 for p in (P3,P1))
    spin3in1 = int((P1@S3).trace())//9
    spin1in1 = d1-spin3in1
    sectors.append((len(i),d3,d1,spin1in1//2,spin3in1//4))
assert sectors == [(56,56,0,0,0),(126,56,70,19,8),(126,56,70,19,8),(56,56,0,0,0)]
print("Three ends: dimensions, side-I3/2, side-I1/2, retained physical-spin 1/2 and 3/2 multiplets:")
for n,sector in enumerate(sectors):
    print("Q =",n-1,sector)

# End and conjugate end, in matrix-unit order hh, hk, kh, kk, with one
# spectator pair. Each entry repeats for every pair of the six spectator labels.
H = np.array([[1,-1],[1,1]],dtype=np.int64)
raw2 = np.kron(H,H)
scalar = np.array([1,0,0,1],dtype=np.int64)
twop0 = np.outer(scalar,scalar)
twop1 = 2*np.eye(4,dtype=np.int64)-twop0
q = np.array([0,-1,1,0],dtype=int)
B2=np.array([[1,2,1],[2,0,2],[1,2,1]],dtype=np.int64)
for n in (-1,0,1):
    i=np.flatnonzero(q==n)
    for m in (-1,0,1):
        j=np.flatnonzero(q==m)
        rot=raw2[np.ix_(j,i)]
        rhs = B2[m+1,n+1]*twop1[np.ix_(i,i)] + 4*(m==0 and n==0)*twop0[np.ix_(i,i)]
        assert np.array_equal(2*rot.T@rot,rhs)
print("End and conjugate: side singlet 36, side triplet 3 x 36; all 9 charge transitions checked.")

# A check of the general odd-end theorem, in each irreducible side-spin sector.
# The degree l=2j symmetric power has one fixed-charge state for each n.
for l in range(1,32,2):
    allowed = [r for r in range(l+1) if (l-2*r)%8 in (1,7)]
    for n in range(l+1):
        # Coefficient of x^r in (1+x)^(l-n)(1-x)^n.
        coeffs=[sum((-1)**p*comb(n,p)*comb(l-n,r-p)
                    for p in range(max(0,r-(l-n)),min(n,r)+1))
                for r in range(l+1)]
        supported = all(x==0 or r in allowed for r,x in enumerate(coeffs))
        assert supported==(l==1)
print("For each fixed-charge weight, every half-integral side spin through 31/2 passes exactly at spin 1/2.")
