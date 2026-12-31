"""brute force: source theorem thm:covering (every edge, every code) for small n; convex zigzag count; w-letter/compatibility"""
import itertools,random
from geo import *
rng=random.Random(5)
for n,reps in((4,20),(5,20),(6,12),(7,6)):
    for r in range(reps):
        S=rnd(n,KINDS[r%5] if n>=6 else rng.choice(['square','convex']),rng); cov={}; num={}
        for P in itertools.permutations(S):
            c=code(P); num[c]=num.get(c,0)+1; s=cov.setdefault(c,set())
            for i in range(n-1): s.add(frozenset(P[i:i+2]))
        assert len(cov)==2**(n-2) and all(len(s)==n*(n-1)//2 for s in cov.values())
        if len(hull(S))==n:
            z=(''.join('LR'[i%2] for i in range(n-2)),''.join('RL'[i%2] for i in range(n-2))); assert all(num[x]==n for x in z)
print('thm:covering brute force ok, n<=7; convex zigzag count = n ok')
