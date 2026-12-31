#include "common.h"
// (4.1): the block construction itself, plus the count of triangles
int main(int c,char**v){rng.seed(atoi(v[1]));double lim=atof(v[2]);auto t0=clock();long ok=0;double worst=1e9;
 while((clock()-t0)/(double)CLOCKS_PER_SEC<lim){int n=rnd(20,150);S_t s={{0,0}};int ty=rng()%4;const ll W=1000000000;int g=rnd(2,9);
  for(int i=1;i<n;i++){double a=rnd(0,1000000000)*2*M_PI/1e9; if(ty==1)a=(rng()%3)*2*M_PI/3+a/20; if(ty==2)a=(rng()%g)*2*M_PI/g+a/50; if(ty==3&&rng()%2)a=a/10; s.push_back({(ll)(W*cos(a)),(ll)(W*sin(a))});}
  if(!genpos(s))continue; int md=n;for(int z=1;z<n;z++){int L=0;for(int q=1;q<n;q++)if(q!=z)L+=ori(s[0],s[z],s[q])==1;md=min({md,L,n-2-L});} int l=md/9;if(l<1)continue; // md plays delta n
  vector<int> o;for(int i=1;i<n;i++)o.push_back(i);sort(o.begin(),o.end(),[&](int a,int b){bool ha=s[a].y<0||(s[a].y==0&&s[a].x<0),hb=s[b].y<0||(s[b].y==0&&s[b].x<0);if(ha!=hb)return ha<hb;return ori(s[0],s[a],s[b])==1;});
  int N=n-1,rot=rnd(0,N-1);rotate(o.begin(),o.begin()+rot,o.end());int Bn=N/l;bool found=false;
  for(int J=0;J<Bn&&!found;J++){int a=o[J*l],b=o[J*l+l-1];auto le=[&](int x,int y){return ori(s[0],s[x],s[y])==1;}; // y in (x,x+pi)
    int opp=0;for(int q:o)if(!le(a,q)&&q!=a&&!( !le(b,q)&&q!=b))opp++; // q in (a+pi,a+2pi) and q in (b,b+pi)
    if(l>1&&!le(a,b))continue; if(opp>2*l)continue; int J2=-1;for(int d=1;d<Bn;d++){int K=(J+d)%Bn;bool in=true;for(int q=K*l;q<K*l+l;q++)in&=le(b,o[q])&&le(a,o[q]);if(in)J2=K;else break;} CHECK(J2>=0,"J2");
    int gg=o[J2*l];vector<int>J3;for(int q:o)if(!le(b,q)&&q!=b&&le(gg,q))J3.push_back(q);CHECK((int)J3.size()>4*l-1,"J3");
    for(int x=J*l;x<J*l+l;x++)for(int y=J2*l;y<J2*l+l;y++)for(int z:J3)CHECK(le(o[x],o[y])&&le(o[y],z)&&le(z,o[x]),"tri");found=true;}
  CHECK(found,"J1"); ok++;long T=0; for(int i=1;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){int A=ori(s[0],s[i],s[j]),B=ori(s[0],s[j],s[k]),C=ori(s[0],s[k],s[i]);T+=A==B&&B==C;} worst=min(worst,T/pow(md/10.0,3));}
 printf("4.1 ok %ld, min ratio triangles/(delta n/10)^3 = %.1f\n",ok,worst);}
