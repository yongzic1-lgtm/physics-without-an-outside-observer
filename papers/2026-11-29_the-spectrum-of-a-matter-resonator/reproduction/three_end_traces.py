"""Three actual carried colour records with the same three pair readings."""
from fractions import Fraction
from itertools import permutations, product
from collections import deque


def mul(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def trans(a):
    return tuple(zip(*a))


def tr(a):
    return sum(a[i][i] for i in range(3))


I=((1,0,0),(0,1,0),(0,0,1))
A=((0,-1,0),(1,0,0),(0,0,1))
B=((1,0,0),(0,0,-1),(0,1,0))
gen={'A':A,'a':trans(A),'B':B,'b':trans(B)}
words={I:''}
q=deque([I])
while q:
    u=q.popleft()
    for letter,rule in gen.items():
        v=mul(u,rule)
        if v not in words:
            words[v]=words[u]+letter
            q.append(v)
groups={}
alternatives=[]
for u,v in product(words, repeat=2):
    key=tr(u),tr(v),tr(mul(trans(u),v))
    amp=Fraction(tr(u)*tr(v)-tr(mul(u,v)),6)
    records=groups.setdefault(key,{})
    complexity=len(words[u])+len(words[v]); entry=(complexity,words[u],words[v],amp)
    if amp**2 not in records or records[amp**2]>entry:
        records[amp**2]=entry
for key,data in groups.items():
    if len(data)>1:
        vals=sorted(data.values())
        alternatives.append((sum(x[0] for x in vals[:2]),key,vals))
for ans in sorted(alternatives)[:9]:
    print(ans)
assert len(words)==24
