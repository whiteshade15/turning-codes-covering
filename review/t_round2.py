"""Round 2: new proof of (4.2) step by step; hypotheses of lean/Core.lean on real point sets (o = strict right, false on repeated arguments);
no-status-change claim of (2.4). Prints data for Vacuity.lean."""
import random,time,itertools
from geo import *
from t_r2psi import psi,side
rng=random.Random(99); t0=time.time(); cnt={}
def C(k,v=1): cnt[k]=cnt.get(k,0)+v
def R(a,b,c): return o(a,b,c)<0
def orient_ok(S):
    for a,b,c in itertools.permutations(S,3):
        assert R(b,a,c)==(not R(a,b,c)) and R(a,c,b)==(not R(a,b,c))
    for t in S:
        for s in S:
            if s==t: continue
            H=[z for z in S if not R(s,t,z)]          # includes s and t themselves
            for p in H:
                if p==t: continue
                for q in H:
                    if not R(p,t,q): continue
                    for r in H:
                        if r!=p and r!=t and R(q,t,r): assert R(p,t,r); C('trans')
while time.time()-t0<40:
    S=rnd(rng.randrange(6,13),rng.choice(KINDS),rng); n=len(S); orient_ok(S)
    for b0 in S:
        for r1 in S:
            if r1==b0: continue
            r2=rot(S,b0,r1,True); q=r2 and rot(S,r2,b0,False)
            if not q: continue
            assert q!=r2 and q not in(b0,r1)
            for z in S:
                if z not in(b0,r1,r2) and R(r1,b0,z): assert not R(b0,r2,z); C('hr2')          # and z is left of b0->r2
                if z not in(b0,r2,q) and not R(b0,r2,z): assert R(r2,q,z); C('hq')
                if z not in(b0,r1) and R(r1,b0,z): assert not R(q,r2,z); C('(4.2) new statement')
    for st in rng.sample([(a,b,t) for a in S for b in S if a!=b for t in 'LR'],20):
        seq=[st]
        while len(seq)<=n+2:
            a,b,t=seq[-1]; nx=psi(S,seq[-1])
            if nx is None or (side(S,a,b,F[t])-side(S,nx[0],nx[1],F[nx[2]])): break
            seq.append(nx)
        T_=len(seq); p=[seq[0][0]]+[s[1] for s in seq]; ab=[side(S,s[0],s[1],F[s[2]]) for s in seq]
        for i in range(T_-1):
            for z in S:
                if z not in p[i:i+3]: assert (z in ab[i])==(z in ab[i+1]); C('keep')
            assert p[i] in ab[i+1] and p[i+2] not in ab[i] and p[i]!=p[i+2]; C('pass/hit/skip')
        for i in range(T_): assert p[i] not in ab[i] and p[i+1] not in ab[i] and p[i]!=p[i+1]
        assert len(set(p))==T_+1 and not ab[0]&set(p); C('window concl.'); C('window T>=4',T_>=4)
for k,v in cnt.items(): print(k,v)
