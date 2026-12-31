#!/usr/bin/env python3
"""Exact checks (integers) of the lemmas of PROOF.md on random sets, and full constructions of Case I and
Case II paths. python3 verify.py ; seed fixed ; last line: ALL CHECKS PASSED"""
import random, itertools, sys
from functools import cmp_to_key
from math import comb
random.seed(20261231)
def o(a,b,c):
    v=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]); return (v>0)-(v<0)
L,R=1,-1
def rnd(n,kind="disc"):
    while 1:
        P=[]
        while len(P)<n:
            x,y=random.randint(-10**4,10**4),random.randint(-10**4,10**4)
            if kind=="square" or x*x+y*y<=10**8: P.append((x,y))
        if kind=="convex":
            xs=random.sample(range(-400,400),n); P=[(x,x*x) for x in xs]
        if kind=="near": # convex plus a few inside
            xs=random.sample(range(-400,400),n-n//6); P=[(x,x*x) for x in xs]
            while len(P)<n:
                x=random.randint(-300,300); P.append((x,x*x+random.randint(1,60000)))
        if len(set(P))==n and all(o(*t) for t in itertools.combinations(P,3)): return P
def code(p): return [o(p[i],p[i+1],p[i+2]) for i in range(len(p)-2)]
def peel(v,Q,w):
    """path from hull vertex v over Q; the letter at the k-th later vertex is w[k]"""
    Q=list(Q); path=[v]; cur=v
    for k in range(len(Q)):
        s=w[k] if k<len(w) else L     # all the rest on side s of cur->next
        nx=[q for q in Q if all(o(cur,q,z)==s for z in Q if z!=q)]
        assert len(nx)==1; cur=nx[0]; Q.remove(cur); path.append(cur)
    return path
def attach(mid,X,Y,w):
    """X before mid[0], Y after mid[-1]; returns spanning path"""
    p=len(X)
    pre=peel(mid[0],X,[-w[p-2-i] for i in range(p-1)] ) if p else [mid[0]]
    q=p+len(mid)              # index (1-based) of last mid vertex ; next vertex q+1 has letter w_q = w[q-1]
    suf=peel(mid[-1],Y,w[q-1:]) if Y else [mid[-1]]
    return pre[::-1]+mid[1:-1]+suf
def psi(S,s):
    a,b,t=s
    B=[z for z in S if o(a,b,z)==t]
    if not B: return None,None
    # rotate ray b->a towards the below side: first below point; a' such that no other below point lies in wedge(a,a')
    for c in B:
        if all(z==c or o(b,c,z)==o(b,a,c) for z in B): break
    else: raise AssertionError
    back=[z for z in S if z not in (a,b,c) and o(a,b,z)==-t and o(b,c,z)==-t]
    # above before = side -t of a->b ; below after = side -t of b->c
    front=[z for z in S if z not in (a,b,c) and o(a,b,z)==t and o(b,c,z)==t]
    assert not front
    return (b,c,-t),back
def lemmas(S):
    n=len(S); img=set(); undefd=0; tot=0; zz=good=0
    nxt={}
    for a in S:
        for b in S:
            if a==b: continue
            for t in (L,R):
                u,back=psi(S,(a,b,t)); nxt[a,b,t]=(u,back)
                if u is None: undefd+=1; continue
                assert u not in img; img.add(u); tot+=len(back)
                if not back:
                    k=sum(o(a,b,z)==-t for z in S); k2=sum(o(u[0],u[1],z)==t for z in S); assert k2==k+1
    assert undefd<=2*n and tot<=2*n*n
    # good windows of length 5, zigzag codes
    T=5
    for s in random.sample(sorted(nxt),min(400,len(nxt))):
        st=[s]; ok=True
        while len(st)<T:
            u,back=nxt[st[-1]]
            if u is None or back: ok=False;break
            st.append(u)
        if not ok: continue
        p=[st[0][0]]+[x[1] for x in st]; assert len(set(p))==len(p)
        X=[z for z in S if o(p[0],p[1],z)==-s[2]]; Y=[z for z in S if z not in p and z not in X]
        k=len(X)
        w=[s[2]*(-1)**(i-k) for i in range(n-2)]   # w_{k+1}=w[k]=tau
        P=attach(p,X,Y,w); assert sorted(P)==sorted(S) and code(P)==w; good+=1
    # (0.4)
    for a in random.sample(S,min(8,n)):
        Q=[z for z in S if z!=a]; r=sorted(sum(o(a,b,z)==R for z in Q) for b in Q)
        for k in range(1,n): assert sum(x<k for x in r)<=2*k-1
    # (3.2)
    for b in random.sample(S,min(8,n)):
        depth=min(min(sum(o(b,a,z)==s for z in S) for s in (L,R)) for a in S if a!=b) # closed-line variant
        for t in (L,R):
            assert sum(1 for a in S if a!=b and nxt[a,b,t][1])<3*(depth+1)
    # (4.2)
    c42=0
    for b0,r1 in random.sample(list(itertools.permutations(S,2)),min(200,n*(n-1))):
        A=[z for z in S if o(r1,b0,z)==R]
        if not A: continue
        r2=[c for c in A if all(z==c or o(b0,c,z)==L for z in A)][0]
        N=[z for z in S if o(b0,r2,z)==L]
        if not N: continue
        q=[c for c in N if all(z==c or o(r2,c,z)==R for z in N)][0]
        for z in S:
            if z not in (b0,r1): assert not (o(r1,b0,z)==R and o(q,r2,z)==R)
        c42+=1
    return good,c42
# ---------- Case II complete construction by random search of the middle path ----------
def caseII(S,w,H,t,tries=4000):
    """w zigzag. middle: r1,b0,...,q,r2 containing >= t edges of H, letters r1=L,b0=R,... parity by w"""
    n=len(S)
    for _ in range(tries):
        b0,r1=random.sample(S,2)
        A=[z for z in S if o(r1,b0,z)==R]
        if not A: continue
        r2=[c for c in A if all(z==c or o(b0,c,z)==L for z in A)][0]
        N=[z for z in S if o(b0,r2,z)==L]
        if not N: continue
        q=[c for c in N if all(z==c or o(r2,c,z)==R for z in N)][0]
        path=[r1,b0]; used={r1,b0,r2,q}; h=0; want=R
        for step in range(14):
            x,y=(path[-2],path[-1]) if want==R else (path[-1],path[-2])  # x letter L, y letter R
            C=[z for z in S if z not in used and o(x,y,z)==R]
            if not C: break
            G=[z for z in C if frozenset((path[-1],z)) in H]
            z=random.choice(G) if G and random.random()<.8 else random.choice(C)
            h+=frozenset((path[-1],z)) in H
            path.append(z); used.add(z); want=-want
            if want==L and h>=t: # last vertex has letter L: try to finish with q, r2
                x,y=path[-1],path[-2]
                if o(x,y,q)==R and o(x,q,r2)==R:
                    mid=path+[q,r2]
                    X=[z for z in S if z not in mid and o(r1,b0,z)==L]; Y=[z for z in S if z not in mid and z not in X]
                    assert all(o(q,r2,z)==L for z in Y)            # this is (4.2)
                    if len(X)>=1 and w[len(X)-1]==L:
                        P=attach(mid,X,Y,w); assert sorted(P)==sorted(S) and code(P)==w
                        assert sum(frozenset(e) in H for e in zip(P,P[1:]))>=t
                        return P
    return None
# ---------- Case I complete construction ----------
def caseI(S,w,H,m,tries=3000):
    n=len(S); m0=m-0
    js=[j for j in range(m+1,(n-2)//2+1) if w[j-1]==w[j]]
    if not js: return None
    j=js[0]; p=j-m
    adj={v:[] for v in S}
    for e in H:
        a,b=tuple(e); adj[a].append(b); adj[b].append(a)
    for _ in range(tries):
        y=[random.choice(S)]
        while len(y)<m:
            i=len(y)
            C=[z for z in adj[y[-1]] if z not in y and (i<2 or o(y[-2],y[-1],z)==w[p+i-2])]
            if not C: break
            y.append(random.choice(C))
        if len(y)<m: continue
        side=[z for z in S if z not in y and o(y[0],y[1],z)==w[p-1]]
        if len(side)<p: continue
        X=random.sample(side,p); Z=[z for z in S if z not in y and z not in X]
        u,v=y[-2],y[-1]; tau,lam=w[j-2],w[j-1]
        for c in Z:
            if o(u,v,c)!=tau: continue
            for d in Z:
                if d!=c and o(v,c,d)==lam and all(o(c,d,z)==lam for z in Z if z not in (c,d)):
                    P=attach(y+[c,d],X,[z for z in Z if z not in (c,d)],w)
                    assert sorted(P)==sorted(S) and code(P)==w
                    assert sum(frozenset(e) in H for e in zip(P,P[1:]))>=m-1
                    return P
    return None
def main():
    g=c=0
    for kind,ns in (("disc",(12,25,40)),("square",(30,)),("convex",(20,40)),("near",(24,36))):
        for n in ns:
            for _ in range(3):
                a,b=lemmas(rnd(n,kind)); g+=a; c+=b
    print("lemmas: good windows completed",g,"; checks of (4.2)",c); assert g>100
    ok=tot=0
    for n in (30,45,60):
        for _ in range(6):
            S=rnd(n); E=[frozenset(e) for e in itertools.combinations(S,2)]
            H=set(random.sample(E,len(E)//4))
            for w0 in (L,R):
                w=[w0*(-1)**i for i in range(n-2)]; tot+=1; ok+=caseII(S,w,H,4) is not None
    print("case II constructions",ok,"of",tot); assert ok==tot
    ok=tot=0
    for kind in ("disc","convex","near"):
        for n in (40,60):
            for _ in range(6):
                S=rnd(n,kind); E=[frozenset(e) for e in itertools.combinations(S,2)]
                H=set(random.sample(E,len(E)//3))
                if random.random()<.5: w=[random.choice((L,R)) for _ in range(n-2)]
                else:
                    w=[(-1)**i for i in range(n-2)]; j=random.randint(8,(n-2)//2)
                    w[j:]=[-x for x in w[j:]]
                tot+=1; ok+=caseI(S,w,H,5) is not None
    print("case I constructions",ok,"of",tot); assert ok==tot
    print("ALL CHECKS PASSED")
main()
