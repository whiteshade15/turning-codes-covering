"""Case II, Section 4 end to end: 19 clusters (flat arcs) + single r_1 + background points; run steps 1-7, completion, parity trick.
Checks the full code, for both zigzag phases and random letters outside the central range."""
import sys,random,time
from geo import *
rng=random.Random(4242); t0=time.time(); LIM=float(sys.argv[1]) if len(sys.argv)>1 else 60
cnt={}
def C(k,v=1): cnt[k]=cnt.get(k,0)+v
BIG=10**13; N1=56
def arc(c):
    while True:
        dx,dy=rng.randrange(-300,301),rng.randrange(-300,301)
        if abs(dx)+abs(dy)>200: break
    s=rng.choice([-1,1])
    return [(c[0]+20000*dx*i-s*dy*i*i, c[1]+20000*dy*i+s*dx*i*i) for i in range(N1)]
def rp(): return (rng.randrange(BIG),rng.randrange(BIG))
def intri(b,a): s=[o(a[i],a[(i+1)%3],b)>0 for i in range(3)]; return len(set(s))==1
def build():
    cen={}
    for k in range(4):
        while True:
            b=rp(); A=[rp() for _ in range(3)]
            if intri(b,A): break
        for i in range(3):
            if o(A[0],b,A[1])>0: A=A[::-1]
        if not all(o(A[i],b,A[(i+1)%3])<0 for i in range(3)): 
            A=[A[0],A[2],A[1]]; assert all(o(A[i],b,A[(i+1)%3])<0 for i in range(3))
        cen['B%d'%k]=b
        for i in range(3): cen['A%d%d'%(k,i)]=A[i]
    for x in 'UVC': cen[x]=rp()
    if o(cen['U'],cen['V'],cen['B1'])<0: cen['U'],cen['V']=cen['V'],cen['U']
    if not(o(cen['U'],cen['V'],cen['B1'])>0>o(cen['U'],cen['V'],cen['B2'])): return C('reject 1')
    P={k:arc(c) for k,c in cen.items()}; r1=rp(); bg=[rp() for _ in range(rng.randrange(40,150))]
    S=[z for v in P.values() for z in v]+[r1]+bg
    b0=P['B0'][N1//2]
    r2=rot(S,b0,r1,True)
    if r2 is None: return C('reject 2')
    q=rot(S,r2,b0,False)
    if q is None or r2 in(b0,) : return C('reject 3')
    for k in P: P[k]=[z for z in P[k] if z not in(r2,q)]
    if any(o(q,r2,z)>0 for z in P['B3']+P['C']): return C('reject 4')
    if any(o(c,b,q)>0 for c in P['C'][::5] for b in P['B3']): return C('reject 5')
    # homogeneity (0.3)
    ks=list(P)
    for k in ks:
        for i in ks:
            if i==k: continue
            s={o(x,P[i][j],P[i][j+1])>0 for x in (P[k][0],P[k][-1]) for j in range(len(P[i])-1)}
            s|={o(P[k][0],P[i][0],P[i][-1])>0, o(P[k][-1],P[i][0],P[i][-1])>0}
            if len(s)>1: return C('reject 6')
    for i in ks:   # r1 as an element of R_1, homogeneous with the others
        if len({o(r1,P[i][j],P[i][j+1])>0 for j in range(len(P[i])-1)})>1: return C('reject 7')
        if i!='B0' and len({o(r1,b0,z)>0 for z in P[i]})>1: return C('reject 8')
    for k in range(4):
        for a in range(3):
            for p in ks:
                if p in('B%d'%k,'A%d%d'%(k,a)): continue
                if len({o(x,y,z)>0 for x in P['A%d%d'%(k,a)][::9] for y in P['B%d'%k][::9] for z in P[p][::9]})>1: return C('reject 9')
    if len({o(u,v,z)>0 for u in P['U'][::9] for v in P['V'][::9] for z in P['B1']})>1 or len({o(u,v,z)>0 for u in P['U'][::9] for v in P['V'][::9] for z in P['B2']})>1: return C('reject 10')
    if not genpos(S): return C('reject 11')
    return S,P,r1,b0,r2,q
def path(S,P,r1,b0,r2,q,t,extra):
    Q=[r1,b0]; used={r1,b0,r2,q}
    def ok(z):            # next letter from the 2-colouring: position parity: L,R,L,...
        want='R' if len(Q)%2==0 else 'L'
        assert T(Q[-2],Q[-1],z)==want and z not in used,'bad move'
        Q.append(z); used.add(z)
    def free(k):          # any unused element, near the middle
        L=[z for z in P[k] if z not in used]; return L[len(L)//2]
    def ladderstep(x,k,cur,jump=0):   # next in part k, right of x->cur
        i=P[k].index(cur); inc=o(x,cur,P[k][i+1] if i+1<len(P[k]) else P[k][i-1])<0
        if i+1>=len(P[k]): inc=not inc
        I=range(i+1,len(P[k])) if inc else range(i-1,-1,-1)
        L=[P[k][j] for j in I if P[k][j] not in used]; assert len(L)>jump,'run out'; return L[jump]
    info={}
    def cluster(k,b,x,goal,replace,first=False):
        """b in B_k last, x tail. ends having moved to part `goal`, replacing 'head' or 'tail'"""
        B='B%d'%k
        i=next(i for i in range(3) if T(x,b,P['A%d%d'%(k,i)][0])=='R')       # M1
        a=free('A%d%d'%(k,i)); ok(a)
        if first:                                                            # long jump M2
            b=ladderstep(a,B,b,jump=13); ok(b)
            sgn=o(r1,b0,b)>0; far=next(i2 for i2 in range(3) if (o(r1,b0,P['A%d%d'%(k,i2)][0])>0)!=sgn)
            done=0
            while True:
                if i==far and not done:
                    if extra:
                        A='A%d%d'%(k,i); ia=P[A].index(a)
                        a=min((z for z in P[A] if z not in used and o(a,b,z)<0),key=lambda z:abs(P[A].index(z)-ia))   # M3, 2nd form
                        ok(a); b=ladderstep(a,B,b); ok(b)
                    done=1
                if done and i==(far+3)%3 and done==2: break
                done=2 if done else 0
                i=(i+1)%3; a=free('A%d%d'%(k,i)); ok(a); b=ladderstep(a,B,b); ok(b)
            assert all((o(r1,b0,z)>0)==sgn for z in Q if z in P[B] and z!=b0),'B0 side'
        else: b=ladderstep(a,B,b); ok(b)
        g=next(i for i in range(3) if T(P['A%d%d'%(k,i)][0],b,P[goal][0])=='R')   # M4
        while True:                               # now a in A_ki, b last
            if i==g and replace=='tail': break
            i=(i+1)%3; a=free('A%d%d'%(k,i)); ok(a)
            if i==g and replace=='head': break    # a last
            b=ladderstep(a,B,b); ok(b)
        z=free(goal); ok(z); return a,b,z
    a,b,b1=cluster(0,b0,r1,'B1','head',first=True)
    a,b,u=cluster(1,b1,a,'U','tail')
    v=free('V'); ok(v)
    for _ in range(t):
        # u right of u->v direction
        i=P['U'].index(u)
        u2=[z for z in P['U'] if z not in used and o(u,v,z)<0]; u2=min(u2,key=lambda z:abs(P['U'].index(z)-i)); ok(u2)
        uu=u2; b2next=v
        if _<t-1:
            j=P['V'].index(v); v2=[z for z in P['V'] if z not in used and o(uu,v,z)<0]; v=min(v2,key=lambda z:abs(P['V'].index(z)-j)); ok(v)
        u=uu
    hu=sum(1 for i in range(len(Q)-1) if {Q[i] in P['U'],Q[i+1] in P['U']}=={True,False} and (Q[i] in P['V'] or Q[i+1] in P['V']))
    assert hu==2*t
    b2=free('B2'); ok(b2)
    a,b,b3=cluster(2,b2,u,'B3','head')
    a,b,c=cluster(3,b3,a,'C','tail')
    used.discard(q); ok(q); used.discard(r2); ok(r2)
    return Q
def trial():
    X=build()
    if X is None: return
    S,P,r1,b0,r2,q=X; n=len(S); t=rng.randrange(1,5)
    Z=[]
    ps=[path(S,P,r1,b0,r2,q,t,e) for e in(0,1)]
    for Q in ps: Z.append([z for z in S if z not in Q and o(r1,b0,z)>0])
    assert len(ps[1])==len(ps[0])+2 and len(Z[0])-len(Z[1])==1; C('parity trick ok')
    for ph in 'LR':
        done=0
        for Q,Z1 in zip(ps,Z):
            k=len(Z1); Z2=[z for z in S if z not in Q and z not in set(Z1)]
            assert all(o(q,r2,z)>0 for z in Z2)
            w=[('LR'[(i+(ph=='R'))%2]) for i in range(n-2)]
            if k==0 or w[k-1]!='L': continue
            lo,hi=k-1,k-1+len(Q)-1
            if len(Z2)==0: continue
            w=[w[i] if lo<=i<=hi else rng.choice('LR') for i in range(n-2)]
            full=attach(Z1,Q,Z2,w); assert sorted(full)==sorted(S) and code(full)==''.join(w); done=1; C('full path'); cnt['max|P0|']=max(cnt.get('max|P0|',0),len(Q)); cnt['max n']=max(cnt.get('max n',0),n)
        C('phase realised' if done else 'phase missed (Z small)')
while time.time()-t0<LIM: C('tries'); trial()
for k,v in cnt.items(): print(k,v)
print('ALL OK')
