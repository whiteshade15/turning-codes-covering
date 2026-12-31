#pragma once
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 LL;
struct P{ll x,y;}; 
static mt19937_64 rng(1);
ll rnd(ll a,ll b){return a+(ll)(rng()%(unsigned long long)(b-a+1));}
// +1 = L (ccw), -1 = R
int ori(const P&a,const P&b,const P&c){LL d=(LL)(b.x-a.x)*(c.y-a.y)-(LL)(b.y-a.y)*(c.x-a.x);return d>0?1:d<0?-1:0;}
typedef vector<P> S_t;
#define CHECK(c,msg) do{ if(!(c)){printf("FAIL %s line %d: %s\n",msg,__LINE__,#c);exit(1);} }while(0)
bool genpos(const S_t&s){int n=s.size(); for(int i=0;i<n;i++){ // sort directions around i
  vector<pair<ll,ll>> d; for(int j=0;j<n;j++)if(j!=i){ll x=s[j].x-s[i].x,y=s[j].y-s[i].y; if(!x&&!y)return false; if(x<0||(x==0&&y<0)){x=-x;y=-y;} d.push_back({x,y});}
  sort(d.begin(),d.end(),[](auto&a,auto&b){return (LL)a.second*b.first<(LL)b.second*a.first;});
  for(size_t k=1;k<d.size();k++) if((LL)d[k-1].second*d[k].first==(LL)d[k].second*d[k-1].first) return false;}
  return true;}
// peeling: path from v over Q (not containing v), letters code[0..|Q|-2]; also first-step free
vector<int> peel(const S_t&s,int v,vector<int> Q,const vector<int>&code){
  vector<int> path={v}; int cur=v; for(size_t k=0;!Q.empty();k++){ int want = k<code.size()?code[k]:1; // all others on side `want` of cur->next
    int b=Q[0]; for(int q:Q) if(q!=b&&ori(s[cur],s[b],s[q])==-want) b=q;
    for(int q:Q) if(q!=b) CHECK(ori(s[cur],s[b],s[q])==want,"peel");
    path.push_back(b); Q.erase(find(Q.begin(),Q.end(),b)); cur=b;}
  return path;}
// attach: core path, X before, Y after, full code w (n-2 letters, 0-indexed: w[i-1]=w_i)
vector<int> attach(const S_t&s,const vector<int>&core,const vector<int>&X,const vector<int>&Y,const vector<int>&w){
  int p=X.size(); // core[0] at position p+1, letter w_p ; reversed-complement code for X
  vector<int> c1; for(int i=p-1;i>=1;i--) c1.push_back(-w[i-1]);
  vector<int> a=peel(s,core[0],X,c1); reverse(a.begin(),a.end()); 
  vector<int> r=a; for(size_t i=1;i<core.size();i++) r.push_back(core[i]);
  int pos=r.size(); // last core at position pos, its letter w_{pos-1}; next vertex letter w_pos
  vector<int> c2; for(int i=pos;i<=(int)w.size();i++) c2.push_back(w[i-1]);
  vector<int> b=peel(s,core.back(),Y,c2); for(size_t i=1;i<b.size();i++) r.push_back(b[i]);
  return r;}
void verify(const S_t&s,const vector<int>&r,const vector<int>&w,const char*m){
  int n=s.size(); CHECK((int)r.size()==n,m); vector<char> u(n,0); for(int i:r){CHECK(!u[i],m);u[i]=1;}
  for(int i=0;i+2<n;i++) CHECK(ori(s[r[i]],s[r[i+1]],s[r[i+2]])==w[i],m);}
