#include "common.h"
// independent test of Section 4. usage: sec4 seed seconds
const ll W=1000000000000000LL; const int m1=44;
enum{U,V,R1,C,B0,B1,B2,B3,A0}; // A_ki = A0+3k+i ; total 20 parts
int A(int k,int i){return A0+3*k+i;} int B(int k){return B0+k;}
S_t s; vector<vector<int>> part; 
int sgnpair(int k,int i){return ori(s[part[k][0]],s[part[i][0]],s[part[i].back()]);}
int sgn3(int a,int b,int c){return ori(s[part[a][0]],s[part[b][0]],s[part[c][0]]);}
bool segpart(S_t&o,double maxlen,P*ctr=0,double rad=1){ // curved monotone segment
  double L=W*maxlen*pow(10,-4.0*rnd(0,1000)/1000.0), th=rnd(0,1000000)*2*M_PI/1e6;
  P c={rnd(-W,W),rnd(-W,W)}; if(ctr){c.x=ctr->x+(ll)(rad*c.x);c.y=ctr->y+(ll)(rad*c.y);}
  double cur=(rng()%2?1:-1)*0.3*pow(10,-rnd(0,300)/100.0); o.clear(); double t=-1;
  for(int j=0;j<m1;j++){ t+=2.0/m1*(rnd(50,150)/100.0); double a=t*L,b=cur*t*t*L+ (rnd(-100,100)/1e6)*L/m1;
    P q={c.x+(ll)(a*cos(th)-b*sin(th)),c.y+(ll)(a*sin(th)+b*cos(th))}; if(llabs(q.x)>W||llabs(q.y)>W) return false; o.push_back(q);}
  return true;}
// (0.3): constancy, on a subsample step st (st=1: complete check)
bool pairOK(const vector<int>&K,const vector<int>&I,int st){int c=0; for(size_t q=0;q<K.size();q+=st) if(st>1) for(size_t j=0;j+1<I.size();j++){int z=ori(s[K[q]],s[I[j]],s[I[j+1]]); if(!z||(c&&z!=c))return false;c=z;} else for(size_t j=0;j<I.size();j+=st) for(size_t l=j+st;l<I.size();l+=st){int z=ori(s[K[q]],s[I[j]],s[I[l]]); if(!z||(c&&z!=c))return false;c=z;} return true;}
bool triOK(const vector<int>&K,const vector<int>&I,const vector<int>&J,int st){int c=0; for(size_t a=0;a<K.size();a+=st)for(size_t b=0;b<I.size();b+=st)for(size_t d=0;d<J.size();d+=st){int z=ori(s[K[a]],s[I[b]],s[J[d]]);if(!z||(c&&z!=c))return false;c=z;} return true;}
bool consistent(const vector<int>&o,int id,int st){int np=part.size(); for(int k=0;k<np;k++)if(k!=id&&part[k].size()){ if(!pairOK(part[k],o,st)||!pairOK(o,part[k],st))return false;}
  for(int k=0;k<np;k++)if(k!=id&&part[k].size())for(int l=k+1;l<np;l++)if(l!=id&&part[l].size())if(!triOK(part[k],part[l],o,st))return false; return true;}
bool allOK(){for(int k=0;k<20;k++)for(int l=0;l<20;l++)if(k!=l&&!pairOK(part[k],part[l],1))return false; for(int a=0;a<20;a++)for(int b=a+1;b<20;b++)for(int c=b+1;c<20;c++)if(!triOK(part[a],part[b],part[c],1))return false;return true;}
void add(int id,const S_t&o){ part[id].clear(); for(auto&q:o){part[id].push_back(s.size()); s.push_back(q);} }
int firstRot(int b,int a,int dir){ // first point met rotating ray b->a about b, dir=+1 ccw, <pi ; -1 if none
  int r=-1; for(int i=0;i<(int)s.size();i++) if(i!=b&&i!=a&&ori(s[b],s[a],s[i])==dir) if(r<0||ori(s[b],s[r],s[i])==-dir) r=i; return r;}
struct Build{ // path builder
  vector<vector<int>> pt; vector<char> used; vector<int> core; int tail,head; // indices of points
  int tp,hp; // parts
  map<int,int> idx; // point -> index in part
  int jumps=0;
  void init(int r2,int q){ used.assign(s.size(),0); pt=part; for(auto&v:pt){vector<int> n; for(int x:v) if(x!=r2&&x!=q){idx[x]=n.size();n.push_back(x);} v=n;} }
  void use(int p){CHECK(!used[p],"dist");used[p]=1;core.push_back(p);}
  int freept(int part){ auto&v=pt[part]; int mid=v.size()/2; for(int d=0;d<mid;d++) for(int e:{mid+d,mid-d}) if(!used[v[e]]) return v[e]; CHECK(0,"free");return -1;}
  int further(int part,int from,int dir,int jump=1){ auto&v=pt[part]; int i=idx[from]+dir*jump; while(i>=0&&i<(int)v.size()&&used[v[i]]) i+=dir; CHECK(i>=0&&i<(int)v.size(),"room"); return v[i];}
  void newHead(int p,int prt){ CHECK(ori(s[tail],s[head],s[p])==-1,"right(head)"); use(p); head=p; hp=prt;}
  void newTail(int p,int prt){ CHECK(ori(s[tail],s[head],s[p])==-1,"right(tail)"); use(p); tail=p; tp=prt;}
  // direction in part Q such that x'in Q beyond x is right of tail->head, where moving elt in Q, other in O; moving = head or tail
  void M1(int k){ vector<int> ok; for(int i=0;i<3;i++) if(ori(s[tail],s[head],s[pt[A(k,i)][0]])==-1) ok.push_back(i); CHECK(!ok.empty(),"M1"); int i=ok[rng()%ok.size()]; newTail(freept(A(k,i)),A(k,i)); }
  void M2(int jump=1){ // tail in A_ki last, head b: b' with (a,b,b')=R ; sign (a; b_j,b_l) j<l = s
    int dir = sgnpair(tp,hp)==-1?1:-1; newHead(further(hp,head,dir,jump),hp);}
  void M3a(int k){ int i=(tp-A0)%3; int nx=A(k,(i+1)%3); newTail(freept(nx),nx);}
  void M3b(){ // (a,b,a')=R <=> (b,a',a)=R <=> (b,a,a')=L
    int dir=sgnpair(hp,tp)==1?1:-1; newTail(further(tp,tail,dir),tp);}
  bool canLeave(int k,int Pt){return ori(s[tail],s[head],s[pt[Pt][0]])==-1;}
};
int main(int c,char**v){ rng.seed(atoi(v[1])); double lim=atof(v[2]); auto t0=clock(); long rej=0,ok=0,tries=0,ins=0,r2in=0,qin=0; double maxL=0; map<int,int> ph; 
 while((clock()-t0)/(double)CLOCKS_PER_SEC<lim){ tries++; s.clear(); part.assign(20,{}); S_t o; bool good=true;
  double ml = (rng()%3==0)?0.3:(rng()%2?0.05:0.005);
  auto place=[&](int id,function<bool()> cond,int maxt,P*ctr=0,double rad=1){ for(int z=0;z<maxt;z++){ if(!segpart(o,ml,ctr,rad))continue; int s0=s.size(); // quick test on ends then full
      vector<int> sv=part[id]; for(auto&q:o)s.push_back(q); part[id].clear(); for(int j=0;j<m1;j++)part[id].push_back(s0+j); bool q=cond()&&consistent(part[id],id,m1-1)&&consistent(part[id],id,8); part[id]=sv; s.resize(s0); if(!q)continue; add(id,o); return true;} return false;};
  auto T=[&]{return true;};
  auto tri=[&](int k){ // three parts around B_k, ccw
    for(int z=0;z<40;z++){ int s0=s.size(); bool g=true; P ctr=s[part[B(k)][m1/2]]; double rad= rng()%2?1:0.3;
      for(int i=0;i<3&&g;i++) g=place(A(k,i),[&]{ if(i==1) return sgn3(A(k,0),B(k),A(k,1))==-1; if(i==2) return sgn3(A(k,1),B(k),A(k,2))==-1&&sgn3(A(k,2),B(k),A(k,0))==-1; return true;},60,&ctr,rad);
      if(g) return true; for(int i=0;i<3;i++)part[A(k,i)].clear(); s.resize(s0);} return false;};
  int bg=rnd(60,200); for(int i=0;i<bg;i++) s.push_back({rnd(-W,W),rnd(-W,W)});
  P o0={0,0};
  good=place(B0,T,50,&o0,0.4)&&place(R1,T,50)&&tri(0)&&place(U,T,50,&o0,0.7)&&place(V,T,50,&o0,0.7)
    &&place(B1,[&]{return sgn3(U,V,B1)==1;},200,&o0,0.8)&&place(B2,[&]{return sgn3(U,V,B2)==-1;},200,&o0,0.8)&&tri(1)&&tri(2);
  if(!good)continue;
  int b0=part[B0][m1/2],r1=part[R1][rnd(0,m1-1)]; int r2=firstRot(b0,r1,1); if(r2<0)continue; int q=firstRot(r2,b0,-1); if(q<0)continue;
  auto rt=[&](int prt){for(int x:part[prt]) if(ori(s[q],s[r2],s[x])!=-1)return false; return true;};
  good=place(B3,[&]{return rt(B3);},200,&o0,0.8)&&place(C,[&]{ if(!rt(C))return false; for(int x:part[C])for(int y:part[B3]) if(ori(s[x],s[y],s[q])!=-1)return false; return true;},300)&&tri(3);
  if(!good)continue; if(b0!=part[B0][m1/2])abort();
  int r2n=firstRot(b0,r1,1),qn=firstRot(r2n,b0,-1); if(r2n!=r2||qn!=q)continue; // definition of r2,q w.r.t. final S
  if(!genpos(s)||!allOK()){rej++;continue;}
  int n=s.size();
  for(auto&pp:part)for(int x:pp){r2in+=x==r2;qin+=x==q;}
  // (4.2)
  for(int z=0;z<n;z++) if(z!=b0&&z!=r1) CHECK(!(ori(s[r1],s[b0],s[z])==-1&&ori(s[q],s[r2],s[z])==-1),"4.2");
  int t=rnd(1,4),m0=2*t+6; bool deep=true; 
  for(int phase=0;phase<2;phase++){ // w alternates on [m0+1,n-2-m0], arbitrary outside
    vector<int> w(n-2); for(auto&x:w)x=rng()%2?1:-1; for(int i=m0+1;i<=n-2-m0;i++) w[i-1]=((i+phase)%2)?1:-1;
    unsigned long long st=rng(); bool done=false; int zz[2];
    for(int ver=0;ver<2;ver++){ rng.seed(st); Build b; b.init(r2,q); 
      b.tail=r1;b.tp=R1;b.head=b0;b.hp=B0; b.use(r1);b.use(b0);
      b.M1(0); int J=9; b.M2(J); // jump
      int side=ori(s[r1],s[b0],s[b.head]); int io=-1; for(int i=0;i<3;i++) if(ori(s[r1],s[b0],s[part[A(0,i)][0]])==-side) io=i; CHECK(io>=0,"parity i");
      // complete turn
      bool insd=false; for(int z=0;z<3;z++){ b.M3a(0); b.M2(); if((b.tp-A0)==io&&!insd){insd=true; if(ver){b.M3b();b.M2();}} } CHECK(insd,"turn");
      // leave to B1 as head: tail last
      auto leaveHead=[&](int k,int Q){ for(int z=0;z<4;z++){ b.M3a(k); if(b.canLeave(k,Q)){ b.newHead(b.freept(Q),Q); return;} b.M2(); } CHECK(0,"leaveHead");};
      auto leaveTail=[&](int k,int Q){ b.M1(k); for(int z=0;z<4;z++){ b.M2(); if(b.canLeave(k,Q)){ b.newTail(b.freept(Q),Q); return;} b.M3a(k);} CHECK(0,"leaveTail");};
      leaveHead(0,B1); leaveTail(1,U);
      b.newHead(b.freept(V),V); int nu=1;
      for(int z=0;z<t;z++){ // u_{i+1}, then v_{i+1}
        int du=sgnpair(V,U)==1?1:-1; b.newTail(b.further(U,b.tail,du),U); nu++;
        if(z<t-1){int dv=sgnpair(U,V)==-1?1:-1; b.newHead(b.further(V,b.head,dv),V);} }
      b.newHead(b.freept(B2),B2); b.M1(2); b.M2(); leaveHead(2,B3); leaveTail(3,C); b.newHead(q,-1); b.newTail(r2,-1);
      for(int x:b.core) if(b.idx.count(x)){bool isB0=false; for(int y:part[B0])isB0|=y==x; if(isB0&&x!=b0)CHECK(ori(s[r1],s[b0],s[x])==side,"same side");}
      vector<int> Z1,Z2; for(int z=0;z<n;z++) if(!b.used[z]) (ori(s[r1],s[b0],s[z])==1?Z1:Z2).push_back(z);
      zz[ver]=Z1.size(); if((int)Z1.size()<m0+1||(int)Z2.size()<m0+1){deep=false;break;}
      if(w[Z1.size()-1]!=1) {if(ver)CHECK(zz[1]==zz[0]-1,"parity");continue;}
      if(ver)CHECK(zz[1]==zz[0]-1,"parity");
      auto r=attach(s,b.core,Z1,Z2,w); verify(s,r,w,"final"); 
      set<int> us(part[U].begin(),part[U].end()),vs(part[V].begin(),part[V].end()); int e=0; for(int i=0;i+1<n;i++) e+=(us.count(r[i])&&vs.count(r[i+1]))||(vs.count(r[i])&&us.count(r[i+1])); CHECK(e>=2*t,"edges");
      if(ver)ins++; done=true; ph[phase]++; }
    if(!deep)break; CHECK(done,"both versions fail"); }
  if(deep)ok++; }
 printf("seed %s tries %ld rejected at full check %ld, structures ok %ld, versions with inserted pair %ld, phases %d %d, r2 in a part %ld, q in a part %ld\n",v[1],tries,rej,ok,ins,ph[0],ph[1],r2in,qin);}
