"""Lift the unordered comparisons touching the six own arrivals onto real turns.

This checks the counting prescription as an equality on each turn, not just
the equality of two totals. The second part uses the system's carried h turn.
No particle masses, incoming contacts or mixing matrix occur.
"""
from collections import Counter
from itertools import combinations, permutations

LINES=tuple(range(5))
FULL=(1<<5)-1
POINTS=tuple(x for x in range(32) if x.bit_count()%2==0)


def flip(j):
    return FULL^(1<<j)


def pair_site(pair,origin):
    a,b=pair
    if b==5:
        return origin^flip(a)
    return origin^flip(a)^flip(b)


def native(origin,h):
    all_flags={(x,t) for x in POINTS for t in LINES}
    own={(origin,t) for t in LINES} | {(origin^flip(h),h)}
    distinct=all_flags-own
    scores=Counter()
    for f in distinct:
        x,t=f
        for a in own:
            for j in LINES:
                if j!=t:
                    scores[x,t,j]+=1
    own_pairs=list(combinations(range(6),2))
    assert {pair_site(pair,origin) for pair in own_pairs}==set(POINTS)-{origin}
    for pair in own_pairs:
        x=pair_site(pair,origin)
        for t in LINES:
            if t!=h:
                assert (x,t) in distinct
                scores[x,t,h]+=1
    native_scores={(x,t,j):6+int(j==h) for x,t in distinct for j in LINES if t!=j}
    assert dict(scores)==native_scores
    return scores


def rename(x,perm):
    return sum(1<<perm[k] for k in LINES if x & (1<<k))


def main():
    for origin in POINTS:
        for h in LINES:
            scores=native(origin,h)
            assert len(scores)==296 and sum(scores.values())==1836
    for perm in permutations(LINES):
        extended=perm+(5,)
        for pair in combinations(range(6),2):
            target=tuple(sorted(extended[k] for k in pair))
            assert rename(pair_site(pair,0),perm)==pair_site(target,0)
    print("459 unordered comparisons touching the six own records")
    print("6 x 74 across the distinction and 15 within; each resolves four ways")
    print("All 296 local multiplicities and total 1836 checked for all 16 origins and five carried lines")


if __name__=="__main__":
    main()

