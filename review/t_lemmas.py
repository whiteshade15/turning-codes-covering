"""(0.4),(2.1)-(2.4),(3.2),(4.1),(4.2),(4.3 back-wedge claim)"""
import sys,random,time
from geo import *
rng=random.Random(20261231); t0=time.time(); LIM=float(sys.argv[1]) if len(sys.argv)>1 else 50
cnt={}
def C(k,v=1): cnt[k]=cnt.get(k,0)+v
def inwedge(b,a,c,z,opp=False):
    """z strictly in the (convex) wedge at b between rays ba, bc (or the opposite one)"""
    s=1 if o(b,a,c)>0 else -1
    x,y=o(b,a,z)*s, o(b,z,c)*s
    return (x<0 and y<0) if opp else (x>0 and y>0)
def psi(S,st):
    a,b,t=st; c=rot(S,b,a,ccw=(t=='R'))
    return None if c is None else (b,c,F[t])
def side(S,a,b,t): return left(S,a,b) if t=='L' else right(S,a,b)
def zig(n,first): return ''.join('LR'[(i+(first=='R'))%2] for i in range(n-2))
while time.time()-t0<LIM:
    kind=rng.choice(KINDS); n=rng.randrange(6,17); S=rnd(n,kind,rng); C('sets')
    # 0.4
    for x in S:
        Q=[q for q in S if q!=x]
        for k in range(1,n):
            for f in(left,right):
                m=sum(len(f(Q,x,q))<k for q in Q); assert m<=2*k-1; C('0.4'); C('0.4 tight',m==min(2*k-1,n-1))
    st=[(a,b,t) for a in S for b in S if a!=b for t in 'LR']
    img={}; undefd=0; tot=0; bw={}
    for s in st:
        a,b,t=s; r=psi(S,s); below=side(S,a,b,t); above=side(S,a,b,F[t])
        if r is None: undefd+=1; assert not below; continue
        assert r not in img; img[r]=s
        c=r[1]; assert c in below
        assert not any(inwedge(b,a,c,z) for z in S if z not in(a,b,c))
        B={z for z in S if z not in(a,b,c) and inwedge(b,a,c,z,True)}
        bw[s]=B; tot+=len(B)
        assert side(S,b,c,F[r[2]])==(above-B)|{a}; assert side(S,b,c,r[2])==(below-{c})|B
        assert B<=above; C('2.2')
    assert undefd<=2*n and tot<=2*n*n; C('2.1')
    for b in S:
        for t in 'LR':
            seen=set()
            for a in S:
                if a!=b and (a,b,t) in bw: assert not(bw[(a,b,t)]&seen); seen|=bw[(a,b,t)]
        # 3.2 : d = min points in an open half-plane at b -> 'not deep' for every threshold D>d
        # open half planes: line through b and point a, tilted either way or not
        d=min(min(len(left(S,b,a)),len(right(S,b,a))) for a in S if a!=b); D=d+1
        for t in 'LR':
            m=sum(1 for a in S if a!=b and bw.get((a,b,t))); assert m<3*D; C('3.2'); C('3.2 max ratio x100',0)
            cnt['3.2 max ratio x100']=max(cnt['3.2 max ratio x100'],100*m//(3*D))
    # 2.4 with every length T, codes alternating on the needed window only, random elsewhere
    for s in rng.sample(st,min(len(st),12)):
        seq=[s]; 
        while True:
            P=[seq[0][0]]+[q[1] for q in seq]; k=len(side(S,s[0],s[1],F[s[2]])); TT=len(seq)
            if k>=1 and k+TT<=n-2:
                w=[rng.choice('LR') for _ in range(n-2)]
                for i in range(0,TT+1): w[k+i-1]= s[2] if i%2==1 else F[s[2]]
                assert len(set(P))==TT+1
                X=side(S,s[0],s[1],F[s[2]]); Y=[z for z in S if z not in X and z not in P]
                assert not (X&set(P))
                full=attach(list(X),P,Y,w); assert sorted(full)==sorted(S) and code(full)==''.join(w); C('2.4'); C('2.4 T>=4',TT>=4)
            if bw.get(seq[-1],1): break     # undefined or non-empty back wedge
            seq.append(psi(S,seq[-1]))
            if len(seq)>n+3: assert False
    # 4.2 and the claim in 4.3
    for b0 in S:
        for r1 in S:
            if r1==b0: continue
            r2=rot(S,b0,r1,True)
            if r2 is None: continue
            q=rot(S,r2,b0,False)
            if q is None: continue
            assert q not in(r1,b0,r2)
            for z in S:
                if z in(b0,r1,r2,q): continue
                if o(r1,b0,z)<0: assert o(q,r2,z)>0
                C('4.2')
            C('4.2 as WRITTEN fails at z=r1 (on r1->b0, right of q->r2)', o(q,r2,r1)<0)
            lost=right(S,b0,r1)-right(S,q,r2)-{r1,r2,q}
            assert all(inwedge(b0,r1,r2,z,True) or inwedge(r2,b0,q,z,True) for z in lost); C('4.3 lost points')
# 4.1 with the explicit block construction
import math
def angsort(b,P):
    up=lambda z:(z[1]-b[1],z[0]-b[0])>(0,0)
    return sorted(P,key=cmp_to_key(lambda y,z:(-1 if up(y) else 1) if up(y)!=up(z) else (-1 if o(b,y,z)>0 else 1)))
def test41(S,b):
    N=len(S); P=angsort(b,[z for z in S if z!=b]); M=N-1
    d=min(min(len(left(S,b,a)),len(right(S,b,a))) for a in P); q=d//9
    if q==0: return False
    sh=rng.randrange(M); P=P[sh:]+P[:sh]; B=M//q; assert (B+1)*q>M
    def opp(i0,i1):  # indices of points in arc opposite to block: z with -z between P[i0],P[i1]
        x,y=P[i0],P[i1]
        return [i for i in range(M) if i not in(i0,i1) and o(b,x,P[i])<0 and o(b,y,P[i])>0]
    ok=[k for k in range(B) if len(opp(k*q,k*q+q-1))<=2*q]; assert ok
    for k in ok[:3]:
        s=k*q; blk=lambda i:(i%M)//q   # block B is the short one
        J1=[s+i for i in range(q)]
        run=[]; i=s+q
        while o(b,P[s],P[i%M])>0: run.append(i%M); i+=1
        assert len(run)>8*q
        fb=[c for c in range(B) if all(c*q+j in run for j in range(q))]; assert fb
        c2=max(fb,key=lambda c:run.index(c*q)); g=c2*q; J2=[g+j for j in range(q)]
        # points strictly between beta+pi and g+pi : -z between beta and g
        be=P[s+q-1]; J3=[i for i in range(M) if i not in(g,s+q-1) and o(b,be,P[i])<0 and o(b,P[g],P[i])>0]
        assert len(J3)>4*q
        J3s=[J3[0],J3[-1]]+[rng.choice(J3) for _ in range(6)]
        for x in {J1[0],J1[-1],rng.choice(J1)}:
            for y in {J2[0],J2[-1],rng.choice(J2)}:
                for z in J3s:
                    assert o(b,P[x],P[y])>0 and o(b,P[y],P[z])>0 and o(b,P[z],P[x])>0; C('4.1 triangles')
    C('4.1 sets'); return True
t1=time.time()
while time.time()-t1<LIM/2:
    S=rnd(rng.randrange(40,130),rng.choice(['square','triple','cluster','wheel']),rng)
    for b in rng.sample(S,6)+S[-3:]: test41(S,b)
for k,v in cnt.items(): print(k,v)
print('ALL OK',round(time.time()-t0,1),'s')
