#include "common.h"
// tests of 0.4, 2.1-2.4, 3.2, 4.1(angular triangle), 4.2, Case I escape and full path
S_t randset(int n,int type){ S_t s; const ll W=1000000000LL; do{ s.clear(); for(int i=0;i<n;i++){
   if(type==0)s.push_back({rnd(-W,W),rnd(-W,W)});
   else if(type==1){double a=rnd(0,1000000000)*2*M_PI/1e9; s.push_back({(ll)(W*cos(a)),(ll)(W*sin(a))});}
   else if(type==2){double a=(i%3)*2*M_PI/3,r=W*(rnd(1,1000)/1000.0); s.push_back({(ll)(r*cos(a))+rnd(-W/50,W/50),(ll)(r*sin(a))+rnd(-W/50,W/50)});}
   else {double a=rnd(0,1000000000)*2*M_PI/1e9; double r=(i%2)?W:W/100.0*rnd(1,100)/100; s.push_back({(ll)(r*cos(a)),(ll)(r*sin(a))});}}
 }while(!genpos(s)); return s;}
int side(const S_t&s,int a,int b,int c){return ori(s[a],s[b],s[c]);}
struct St{int a,b,t; bool operator<(const St&o)const{return tie(a,b,t)<tie(o.a,o.b,o.t);} };
int kk(const S_t&s,St x){int k=0;for(int z=0;z<(int)s.size();z++)if(z!=x.a&&z!=x.b&&side(s,x.a,x.b,z)==-x.t)k++;return k;}
// returns false if undefined; bw = number of points in back wedge
bool psi(const S_t&s,St x,St&y,int&bw){int r=-1;int n=s.size();for(int z=0;z<n;z++)if(z!=x.a&&z!=x.b&&side(s,x.a,x.b,z)==x.t){ if(r<0||side(s,x.b,r,z)==x.t) r=z;} // tau=R(-1): ccw from b->a : earliest z has others... 
  if(r<0)return false; // first met: tau=R rotate ccw: z before r iff z right (=-1=t) of b->r
  y={x.b,r,-x.t}; bw=0; for(int z=0;z<n;z++)if(z!=x.a&&z!=x.b&&z!=r){bool abo=side(s,x.a,x.b,z)==-x.t,ab2=side(s,x.b,r,z)==x.t; if(abo&&!ab2)bw++; CHECK(!(!abo&&ab2),"2.2 only above->below");}
  CHECK(side(s,x.b,r,x.a)==x.t,"2.2 a above"); CHECK(kk(s,y)==kk(s,x)+1-bw,"2.2 k"); return true;}
int main(int c,char**v){ rng.seed(atoi(v[1])); double lim=atof(v[2]); auto t0=clock(); long g=0,sets=0,c1=0,c1a[2]={0,0},c42=0; int deepc=0;
 while((clock()-t0)/(double)CLOCKS_PER_SEC<lim){ sets++; int type=rng()%4,n=rnd(14,34); S_t s=randset(n,type);
  // 0.4
  for(int o=0;o<n;o++)for(int d:{1,-1}){vector<int> cnt; for(int q=0;q<n;q++)if(q!=o){int k=0;for(int z=0;z<n;z++)if(z!=o&&z!=q)k+=side(s,o,q,z)==d;cnt.push_back(k);} for(int k=1;k<n;k++){int m=0;for(int x:cnt)m+=x<k;CHECK(m<=2*k-1,"0.4");}}
  set<St> im; int und=0; vector<int> mind(n,n); for(int b=0;b<n;b++)for(int z=0;z<n;z++)if(z!=b)for(int e:{0,1}){int L=0,R=0;for(int q=0;q<n;q++)if(q!=b&&q!=z)(side(s,b,z,q)==1?L:R)++; mind[b]=min({mind[b],L,R});}
  map<St,pair<St,int>> f; for(int b=0;b<n;b++)for(int t:{1,-1}){int tot=0,ne=0;for(int a=0;a<n;a++)if(a!=b){St y;int bw; if(!psi(s,{a,b,t},y,bw)){und++;continue;} CHECK(im.insert(y).second,"2.1"); f[{a,b,t}]={y,bw};tot+=bw;ne+=bw>0;} CHECK(tot<=n-1,"2.3"); CHECK(ne<3*(mind[b]+1),"3.2");}
  CHECK(und<=2*n,"undefined count");
  // 2.4
  for(int rep=0;rep<3;rep++){ int CC=rnd(1,3),T=rnd(1,8); vector<int> w(n-2); for(auto&x:w)x=rng()%2?1:-1; int ph=rng()%2; for(int i=CC;i<=n-2-CC;i++)w[i-1]=(i+ph)%2?1:-1; // slightly weaker than C>=m0+2
   for(auto&kv:f){ St x=kv.first; int k=kk(s,x); if(k<CC||k>n-2-CC-T)continue; vector<St> ws={x}; bool good=true; for(int i=1;i<T&&good;i++){auto it=f.find(ws.back()); if(it==f.end()||it->second.second)good=false; else ws.push_back(it->second.first);} if(!good)continue; bool comp=false; for(auto&y:ws)comp|=w[kk(s,y)]==y.t; if(!comp)continue;
     vector<int> core={x.a}; for(auto&y:ws)core.push_back(y.b); vector<char> in(n,0); for(int q:core){CHECK(!in[q],"2.4 distinct");in[q]=1;} vector<int> X,Y; for(int z=0;z<n;z++)if(z!=x.a&&z!=x.b&&side(s,x.a,x.b,z)==-x.t){CHECK(!in[z],"2.4 X");X.push_back(z);in[z]=1;} for(int z=0;z<n;z++)if(!in[z])Y.push_back(z);
     auto r=attach(s,core,X,Y,w); verify(s,r,w,"2.4"); g++; }}
  // 4.2
  for(int b=0;b<n;b++)if(mind[b]>=1)for(int r1=0;r1<n;r1++)if(r1!=b){St y,z;int bw; CHECK(psi(s,{r1,b,-1},y,bw)&&psi(s,y,z,bw),"4.2 def"); int r2=y.b,q=z.b; CHECK(q!=r1&&q!=b,"q"); for(int x=0;x<n;x++)if(x!=b&&x!=r1)CHECK(!(side(s,r1,b,x)==-1&&side(s,q,r2,x)==-1),"4.2"); c42++;}
 }
 // Case I
 auto t1=clock(); while((clock()-t1)/(double)CLOCKS_PER_SEC<lim){ // U,V clusters (convex arcs), inside or on hull
  const ll W=1000000000000LL; int t=1,m=2*t+6,M=m+10; S_t s; bool uh=rng()%2,vh=rng()%2; int extra=rnd(80,160); vector<int>U,V; double a0=rnd(0,6283)/1000.0,da=rnd(300,5900)/1000.0;
  for(int z=0;z<2;z++){bool h=z?vh:uh; double a=z?a0+da:a0; for(int i=0;i<M;i++){ (z?V:U).push_back(s.size()); if(h){double e=a+(i+0.2)*0.1/M; s.push_back({(ll)(W*cos(e)),(ll)(W*sin(e))});} else {static P c0,d; static double th; if(!i){c0={rnd(-W/3,W/3),rnd(-W/3,W/3)};th=rnd(0,6283)/1000.0;} double u=(i-M/2)*W/2000.0,ww=i*i*W/1e6; s.push_back({c0.x+(ll)(u*cos(th)-ww*sin(th)),c0.y+(ll)(u*sin(th)+ww*cos(th))});}}}
  for(int i=0;i<extra;i++){ if(rng()%8==0){double e=rnd(0,1000000000)*2*M_PI/1e9;s.push_back({(ll)(W*cos(e)),(ll)(W*sin(e))});} else {double e=rnd(0,1000000000)*2*M_PI/1e9,r=W*0.9*sqrt(rnd(0,1000000)/1e6); s.push_back({(ll)(r*cos(e)),(ll)(r*sin(e))});}}
  if(!genpos(s))continue; int n=s.size();
  auto hullv=[&](const vector<int>&Q){vector<int> r; for(int v:Q){bool h=false; for(int z:Q)if(z!=v){bool ok=true;for(int q:Q)if(q!=v&&q!=z&&side(s,v,z,q)!=1){ok=false;break;} if(ok){h=true;break;}} if(h)r.push_back(v);} return r;};
  vector<int> all(n);iota(all.begin(),all.end(),0); auto H=hullv(all); set<int> La(H.begin(),H.end());
  auto homo=[&](vector<int>&K){int k=0;for(int x:K)k+=La.count(x);return k==0?0:k==(int)K.size()?1:-1;}; int hu=homo(U),hv=homo(V); if(hu<0||hv<0)continue;
  // orders (1.1) and homogeneous major side
  auto sg=[&](vector<int>&K,vector<int>&I){int c=0;for(int q:K)for(size_t i=0;i<I.size();i++)for(size_t j=i+1;j<I.size();j++){int z=side(s,q,I[i],I[j]);if(c&&z!=c)return 0;c=z;}return c;};
  // orient u->v; u' right of u->v : (u,v,u')=-1 <=> (v,u',u)=-1 <=> (v,u,u')=+1
  int a=sg(V,U),b=sg(U,V); if(!a||!b)continue; if(a!=1)reverse(U.begin(),U.end()); if(b!=-1)reverse(V.begin(),V.end());
  CHECK(side(s,U[0],V[0],U[1])==-1&&side(s,U[0],V[0],V[1])==-1,"1.1");
  int maj=0;bool hom=true; for(int u:U)for(int v:V){int R=0;for(int z=0;z<n;z++)if(z!=u&&z!=v)R+=side(s,u,v,z)==-1; int mm=2*R>=n-2?-1:1; if(maj&&mm!=maj)hom=false; maj=mm;} if(!hom)continue;
  // word with doubles random density
  vector<int> w(n-2); int pd=rnd(1,3),x=1; int per= pd==1?2:pd==2?20:60; w[0]=1; for(int i=1;i<n-2;i++)w[i]=(rng()%per==0)?w[i-1]:-w[i-1];
  int j=0; for(int i=m+1;i<=(n-2)/2;i++)if(w[i-1]==w[i]){j=i;break;} if(!j)continue; int p=j-m; (void)x;
  int sig=w[p-1],tau=w[j-2],lam=w[j-1];
  bool startU = sig==maj; // y1->y2 = u->v has major side maj
  // T(v)
  auto Tri=[&](int v){ for(int z=0;z<200000;z++){int A=H[rng()%H.size()],B=H[rng()%H.size()],C=H[rng()%H.size()]; if(A==B||B==C||A==C)continue; int o1=side(s,A,B,v),o2=side(s,B,C,v),o3=side(s,C,A,v); if(o1==o2&&o2==o3)return vector<int>{A,B,C};} CHECK(0,"T");return vector<int>();};
  // up/down selection for each class via ranks
  vector<int> cls(m); vector<vector<int>> sq(2); vector<vector<int>> up(2); for(int i=0;i<m;i++){cls[i]=(i%2==0)==startU?0:1; sq[cls[i]].push_back(i);} // letter at y_{i+1} (0-index i) = w_{p+i}
  for(int e=0;e<2;e++)for(size_t k=1;k<sq[e].size();k++){int let=w[p+sq[e][k]-1-1]; // letter at the vertex between, 0-idx vertex sq-1, letter w_{p+idx}
     up[e].push_back(e==0?(let==-1):(let==1)); }
  vector<int> y(m); bool okk=true; for(int e=0;e<2;e++){ auto&P0=e?V:U; int L=sq[e].size(); vector<int> pos(L); // standard: assign distinct ranks realizing pattern
     int lo=0,hi=L-1; for(int k=0;k<L-1;k++){ if(up[e][k])pos[k]=lo++; else pos[k]=hi--; } pos[L-1]=lo; for(int k=0;k<L;k++)y[sq[e][k]]=P0[2+pos[k]]; }
  vector<int> R0; auto&Yc=cls[m-1]?V:U; if(cls[m-1]?hv:hu) R0={Yc[0],Yc[1],Yc[M-2],Yc[M-1]}; else { bool f=false; for(int z=0;z<50&&!f;z++){R0=Tri(y[m-1]); f=true; for(int q:R0)for(int i:y)f&=q!=i;} if(!f)continue; }
  set<int> no(y.begin(),y.end()); for(int q:R0){CHECK(!no.count(q),"R0");no.insert(q);}
  vector<int> X; for(int z=0;z<n;z++)if(!no.count(z)&&side(s,y[0],y[1],z)==sig)X.push_back(z);
  CHECK((int)X.size()>=p|| p<=m,"room X"); if((int)X.size()<p){okk=false;} if(!okk)continue; shuffle(X.begin(),X.end(),rng); X.resize(p);
  set<int> rem(all.begin(),all.end()); for(int q:X)rem.erase(q); for(int q:y)rem.erase(q); vector<int> Z(rem.begin(),rem.end()); int vv=y[m-1],uu=y[m-2];
  vector<int> Q=Z; bool inL=cls[m-1]?hv:hu; if(inL)Q.push_back(vv); auto hh=hullv(Q); 
  int cc=-1,d=-1; for(int q:hh)if(q!=vv&&side(s,uu,vv,q)==tau){ for(int e:hh)if(e!=q){bool ok=true;for(int z:Q)if(z!=q&&z!=e&&side(s,q,e,z)!=lam){ok=false;break;} if(ok&&e!=vv){cc=q;d=e;}} if(cc>=0)break;}
  CHECK(cc>=0,"escape"); for(int z:Z)if(z!=cc&&z!=d)CHECK(side(s,cc,d,z)==lam,"escape side"); CHECK(side(s,vv,cc,d)==lam,"escape v");
  vector<int> core=y; core.push_back(cc);core.push_back(d); vector<int> Y; for(int z:Z)if(z!=cc&&z!=d)Y.push_back(z);
  auto r=attach(s,core,X,Y,w); verify(s,r,w,"CaseI"); c1++; c1a[inL]++; }
 printf("seed %s sets %ld good-window paths %ld, (4.2) pairs %ld, CaseI paths %ld (last class interior %ld, hull %ld)\n",v[1],sets,g,c42,c1,c1a[0],c1a[1]);}
