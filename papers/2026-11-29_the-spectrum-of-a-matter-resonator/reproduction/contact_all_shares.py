"""Exact self-contact returns of an antisymmetric three-line state."""
from fractions import Fraction as Q
from itertools import permutations
from math import prod

points = [p for p in range(32) if p.bit_count() % 2 == 0]
edges = [31 ^ (1 << i) for i in range(5)]
# The 16 characters of the even subset space are the even subsets themselves.
def green(x,y):
    return sum((Q((-1)**((s & (x^y)).bit_count()), 16*2*s.bit_count()) for s in points if s), Q(0))
F=3
d=[F ^ edges[i] for i in range(2,5)]
G=[[green(F,F)-green(F,b)-green(a,F)+green(a,b) for b in d] for a in d]
assert G == [[Q(7*(a==b)+5,32) for b in range(3)] for a in range(3)]
g,dg=Q(7,32), Q(15,32)
def exact_moments(weights):
    roots=[g*sum(weights)+dg*w for w in weights]
    m=[sum(e**k for e in roots)/3 for k in range(6)]
    r=[sum(weights[i]*v for i,v in enumerate(p)) for p in permutations([g,g,g+dg])]
    assert m==[sum(e**k for e in r)/6 for k in range(6)]
    for a in roots:
        assert a**3-3*m[1]*a*a+Q(3,2)*(3*m[1]**2-m[2])*a-(9*m[1]**3-9*m[1]*m[2]+2*m[3])/2==0
    if weights[1]==weights[2]:
        x,y=weights[:2]
        assert m[2]-m[1]**2==Q(25,512)*(x-y)**2
        assert m[3]-3*m[1]*m[2]+2*m[1]**3==Q(125,16384)*(x-y)**3
    return roots,m
for w in [(Q(1),Q(0),Q(0)), (Q(1,3),)*3, (Q(2,9),Q(7,18),Q(7,18)), (Q(1,8),Q(2,8),Q(5,8))]:
    roots,m=exact_moments(w)
    print("shares",w,"closed contact values",roots,"first two completed returns",m[1],m[2])
single=(Q(1),Q(0),Q(0))
roots,m=exact_moments(single)
assert m[2]==Q(97,512) and m[1]**2==Q(72,512)
# The first-return kernels sum all paths in the two-dimensional cyclic space.
z=Q(3,7)
continued_relation=1/(1-Q(3,8)*z-Q(25,512)*z*z/(1-Q(17,32)*z))
assert continued_relation == sum(1/(1-z*e) for e in roots)/3
print("Single-rider closure 1/[1-3z/8-(25/512)z**2/(1-17z/32)] verified.")
