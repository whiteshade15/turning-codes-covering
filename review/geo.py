"""Independent exact integer helpers (referee)."""
import random
from functools import cmp_to_key
def o(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def T(a,b,c):
    d=o(a,b,c); assert d!=0; return 'L' if d>0 else 'R'
F={'L':'R','R':'L'}
def genpos(S):
    n=len(S)
    if len(set(S))<n: return False
    for i in range(n):
        seen=set()
        from math import gcd
        for j in range(n):
            if i==j: continue
            x=S[j][0]-S[i][0]; y=S[j][1]-S[i][1]; g=gcd(x,y); x//=g; y//=g
            if x<0 or (x==0 and y<0): x,y=-x,-y
            if (x,y) in seen: return False
            seen.add((x,y))
    return True
def rnd(n,kind,rng):
    while True:
        if kind=='square': S=[(rng.randrange(10**5),rng.randrange(10**5)) for _ in range(n)]
        elif kind=='convex':
            S=[(x,x*x) for x in rng.sample(range(-10*n,10*n),n)]
        elif kind=='wheel':
            S=[]
            while len(S)<n-max(1,n//4):
                a=rng.randrange(-1000,1001); b=rng.choice([-1,1]); 
                S.append((a*1000,b*(10**6*2-a*a)))
            S+=[(rng.randrange(-1000,1000),rng.randrange(-1000,1000)) for _ in range(n-len(S))]
        elif kind=='cluster':
            S=[]
            c=[(rng.randrange(10**7),rng.randrange(10**7)) for _ in range(max(3,n//5))]
            while len(S)<n:
                p=rng.choice(c); S.append((p[0]+rng.randrange(3000),p[1]+rng.randrange(3000)))
        elif kind=='triple': # three curved arms (few hull points, deep centre)
            S=[]
            for i in range(n):
                r=rng.randrange(100,10**4); e=r*r//10**4
                x,y=[(r*10,e),(-r*5-e,r*9),(-r*5+e,-r*9)][i%3]; S.append((x+rng.randrange(3),y+rng.randrange(3)))
        if genpos(S): return S
KINDS=['square','convex','wheel','cluster','triple']
def code(P): return ''.join(T(P[i],P[i+1],P[i+2]) for i in range(len(P)-2))
def peel(v,Q,w):
    """path from v through all Q (list without v), code w read from the 2nd vertex; v must be a hull vertex"""
    path=[v]; rest=list(Q); i=0
    while rest:
        p=path[-1]
        # last step: code irrelevant if only one left
        want = w[i] if i<len(w) else 'L'
        cand=rest[0]
        for z in rest[1:]:
            if T(p,cand,z)!=want: cand=z
        assert all(z==cand or T(p,cand,z)==want for z in rest), "peel: not a hull vertex"
        path.append(cand); rest.remove(cand); i+=1
    return path
def attach(pre,mid,post,w):
    """(0.2): pre before mid[0], post after mid[-1]; full code w wanted"""
    k=len(pre)
    # reversed path mid[0],x_k,x_{k-1}...: letters are flips of w_{k-1},...,w_1 (1-based)
    wr=[F[w[i-1]] for i in range(k-1,0,-1)]
    A=peel(mid[0],pre,wr)[::-1]
    s=k+len(mid)            # position of last mid vertex; next vertex has letter w_s (1-based)
    B=peel(mid[-1],post,list(w[s-1:]))
    return A+list(mid[1:-1])+B
def hull(S):
    return [p for p in S if any(all(z in(p,q) or o(p,q,z)>0 for z in S) for q in S if q!=p)]
def hullccw(S):
    n={}
    for p in S:
        for q in S:
            if p!=q and all(z in(p,q) or o(p,q,z)>0 for z in S): n[p]=q
    s=next(iter(n)); r=[s]
    while n[r[-1]]!=s: r.append(n[r[-1]])
    return r
def right(S,a,b): return {z for z in S if z!=a and z!=b and o(a,b,z)<0}
def left(S,a,b): return {z for z in S if z!=a and z!=b and o(a,b,z)>0}
def rot(S,b,a,ccw):
    """first point met rotating ray b->a about b (ccw or cw) through an angle <pi, or None"""
    C=[z for z in S if z not in(a,b) and (o(b,a,z)>0)==ccw]
    if not C: return None
    c=C[0]
    for z in C[1:]:
        if (o(b,c,z)>0)!=ccw: c=z
    return c
