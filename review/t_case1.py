"""Case I end to end: ladder on a (1.1)-homogeneous pair U,V, set X, reserved R0, escape (1.2), whole code checked.
U,V are found by brute force greedy search in random sets or taken as short flat arcs. m is a parameter (proof: m>=8)."""
import sys,random,time
from geo import *
rng=random.Random(77); t0=time.time(); LIM=float(sys.argv[1]) if len(sys.argv)>1 else 50
cnt={}
def C(k,v=1): cnt[k]=cnt.get(k,0)+v
def arc(cx,cy,dx,dy,N):   # flat arc of N points, direction (dx,dy)
    return [(cx+dx*i*4-dy*i*i//1, cy+dy*i*4+dx*i*i//1) for i in range(N)]
def make(mode,M,extra):
    while True:
        big=10**7
        if mode=='convex':
            N=2*M+extra; xs=sorted(rng.sample(range(-40*N,40*N),N)); S=[(x,x*x) for x in xs]
            i=rng.randrange(0,N-2*M+1); j=rng.randrange(i+M,N-M+1); U=S[i:i+M]; V=S[j:j+M]
        else:
            d=lambda:rng.choice([-1,1])*rng.randrange(1,60)
            ext=[(rng.randrange(big),rng.randrange(big)) for _ in range(extra)]
            if mode=='interior': U=arc(big//2+rng.randrange(-big//5,big//5),big//2+rng.randrange(-big//5,big//5),d(),d(),M); V=arc(big//2+rng.randrange(-big//5,big//5),big//2+rng.randrange(-big//5,big//5),d(),d(),M)
            else: # one class on the hull: V = points on a big parabola below
                xs=sorted(rng.sample(range(-3000,3000),M)); V=[(big//2+x*1000,-big+x*x//4) for x in xs]
                U=arc(big//2+rng.randrange(-big//5,big//5),big//2+rng.randrange(-big//5,big//5),d(),d(),M)
                if mode=='bothhull':
                    ys=sorted(rng.sample(range(-3000,3000),M)); U=[(big//2+x*1000,2*big-x*x//4) for x in ys]
            S=U+V+ext
        if not genpos(S): continue
        if rng.random()<.5: U,V=V,U
        # orient orders by (1.1), test homogeneity
        if o(U[0],V[0],U[1])>0: U=U[::-1]
        if o(U[0],V[0],V[1])>0: V=V[::-1]
        if all(o(U[i],v,U[j])<0 for i in range(M) for j in range(i+1,M) for v in V) and all(o(u,V[i],V[j])<0 for i in range(M) for j in range(i+1,M) for u in U): return S,U,V
def updown(pat,lo,hi):
    """distinct indices in [lo,hi) realising pattern pat ('+'/'-')"""
    n=len(pat)+1
    # descents blocks reversed
    r=[];i=0
    while i<n:
        j=i
        while j<n-1 and pat[j]=='-': j+=1
        r+=list(range(j,i-1,-1)); i=j+1
    slack=hi-lo-n; assert slack>=0; s=rng.randrange(slack+1); return [lo+s+x for x in r]
def run(mode):
    m=rng.randrange(4,9); M=m+6; S,U,V=make(mode,M,rng.randrange(10,60)); n=len(S)
    Lam=hullccw(S); LS=set(Lam)
    cu={u in LS for u in U}; cv={v in LS for v in V}
    if len(cu)>1 or len(cv)>1: C('skip mixed'); return
    maj={2*len(right(S,u,v))>=n-2 for u in U for v in V}
    if len(maj)>1: C('skip major'); return
    maj='R' if maj.pop() else 'L'
    if not(m+1<=(n-2)//2): return
    # code with first double >= m+1 at j
    long=rng.random()<.6 and 2*m+1<=(n-2)//2
    j=rng.randrange(2*m+1,(n-2)//2+1) if long else rng.randrange(m+1,min(2*m,(n-2)//2)+1)
    w=[rng.choice('LR') for _ in range(n-2)]
    for i in range(m+1,j): w[i]=F[w[i-1]]       # w_{i+1} != w_i for i=m+1..j-1
    w[j]=w[j-1]; W=lambda i:w[i-1]; p=j-m; sig=W(p); tau=W(j-1); lam=W(j)
    first,second,cl=(U,V,'UV') if maj==sig else (V,U,'VU')
    pats={'U':'','V':''}
    for i in range(2,m):      # letter at y_i compares y_{i-1},y_{i+1}
        c=cl[(i-2)%2]; at=cl[(i-1)%2]; l=W(p+i-1)
        pats[c]+= '+' if (l=='R')==(at=='V') else '-'
    A=updown(pats[cl[0]],2,M-2); B=updown(pats[cl[1]],2,M-2)
    y=[None]*m
    y[0::2]=[first[i] for i in A][:len(y[0::2])]; y[1::2]=[second[i] for i in B][:len(y[1::2])]
    assert None not in y and code(y)==''.join(W(p+i-1) for i in range(2,m))
    ym=y[-1]; cls,oth=(first,second) if m%2 else (second,first)
    if ym in LS: R0=cls[:2]+cls[-2:]; C('Lambda class')
    else:
        R0=None; H=Lam[:]; rng.shuffle(H)
        import itertools
        for t in itertools.combinations(H,3):
            s=[o(t[i],t[(i+1)%3],ym)>0 for i in range(3)]
            if len(set(s))==1 and not set(t)&set(y): R0=list(t);break
        if R0 is None: C('skip T(v)'); return
        C('interior class')
    assert not set(R0)&set(y)
    side=left(S,y[0],y[1]) if sig=='L' else right(S,y[0],y[1])
    if long: assert not side&set(y); 
    room=[z for z in side if z not in R0 and z not in y]
    if long: assert len(room)>=p; C('long p')
    elif len(room)<p: C('skip small n'); return
    X=rng.sample(room,p)
    Z=[z for z in S if z not in X and z not in y]; u,v=y[-2],y[-1]
    tside=left(Z,u,v) if tau=='L' else right(Z,u,v)
    if ym in LS:
        h=hullccw(Z+[v]); 
        if lam=='R': h=h[::-1]
        i=h.index(v); h=h[i+1:]+h[:i]; I=[i for i,e in enumerate(h) if e in tside]; assert len(I)>=2
        c,d=h[I[0]],h[I[0]+1]
    else:
        h=hullccw(Z)
        if lam=='R': h=h[::-1]
        assert v not in hullccw(Z+[v])
        I=[i for i,e in enumerate(h) if e in tside]; assert I; i=rng.choice(I); c,d=h[i],h[(i+1)%len(h)]
    assert T(u,v,c)==tau and T(v,c,d)==lam and all(T(c,d,z)==lam for z in Z if z not in(c,d)); C('(1.2)')
    full=attach(X,y+[c,d],[z for z in Z if z not in(c,d)],w)
    assert sorted(full)==sorted(S) and code(full)==''.join(w); C('full path '+mode)
while time.time()-t0<LIM: run(rng.choice(['convex','interior','onehull','bothhull']))
for k,v in cnt.items(): print(k,v)
print('ALL OK')
