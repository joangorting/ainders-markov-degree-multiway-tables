// Exhaustive upper bound for the 16-row determinants at k=4.
// Split by first trit. Tabulate the two halves of a Laplace expansion.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
#include <map>
#include <cstdint>
using namespace std;
using mask=uint32_t;
using vec=array<int8_t,10>;
constexpr mask lim=1u<<27;
int B[27][8];
int8_t dets[lim];
vector<mask> subsets[9];
vector<array<int,27>> group;
int pop(mask a){return __builtin_popcount(a);}
int low(mask a){return __builtin_ctz(a);}
int sign(mask a,mask b){
  int res=0;
  while(a){
    mask x=a&-a;
    res+=pop(b&(x-1));a-=x;
  }
  return (res&1)?-1:1;
}
void init(){
  for(int x=0;x<27;x++)for(int y=0;y<8;y++){
    int t=1,z=x,w=y;
    for(int i=0;i<3;i++){t*=z%3==2?-1:(z%3==w%2);z/=3;w/=2;}
    B[x][y]=t;
  }
  for(mask s=0;s<lim;s++){
    int j=pop(s); if(j>8)continue;
    subsets[j].push_back(s);
    // Expand against the last column. Previous masks use one fewer column.
    if(!j){dets[s]=1;continue;}
    int d=0,f=j%2?1:-1;
    for(mask a=s;a;a&=a-1){
      d+=f*B[low(a)][j-1]*dets[s^(a&-a)];f=-f;
    }
    assert(abs(d)<128);dets[s]=d;
  }
  map<int,int> hist;for(mask s:subsets[8])hist[abs(dets[s])]++;
  for(auto [d,c]:hist)cout<<"det3 "<<d<<" count "<<c<<endl;
  assert(hist.size()==3&&hist[1]==527121&&hist[2]==1080);
  using tri=array<int,3>; vector<tri> perm;
  tri p={0,1,2};
  do {perm.push_back(p);}while(next_permutation(p.begin(),p.end()));
  for(auto a:perm)for(auto b:perm)for(auto c:perm)for(auto h:perm){
    array<int,27> g;
    for(int x=0;x<27;x++){
      int t[3]={x%3,x/3%3,x/9};
      g[x]=a[t[h[0]]]+3*b[t[h[1]]]+9*c[t[h[2]]];
    }
    group.push_back(g);
  }
}
vector<mask> reps(int c){
  set<mask> done;vector<mask> out;
  for(mask s:subsets[c]){
    if(done.count(s))continue;
    out.push_back(s);
    for(auto g:group){
      mask t=0;
      for(mask a=s;a;a&=a-1)t|=1u<<g[low(a)];
      done.insert(t);
    }
  }
  assert(done.size()==subsets[c].size());return out;
}
map<vec,mask> patterns(int n,const vector<mask>& tails,const vector<int>& sg){
  map<vec,mask> pat;
  for(mask a:subsets[n]){
    vec v={};int flip=0;
    for(int j=0;j<int(tails.size());j++){
      mask b=tails[j];
      if(!(a&b)){
        int x=dets[a|b];
        if(x)x*=sign(a,b)*sg[j];
        if(!flip&&x)flip=x<0?-1:1;
        v[j]=x*flip;
      }
    }
    if(flip)pat.try_emplace(v,a);
  }
  return pat;
}
int main(){
  init();
  cout<<"8-row first block: upper bound 4 from single product"<<endl;
  int global=4;
  for(int a:{7,6})for(int b=a;b>=(16-a+1)/2;b--){
    int c=16-a-b,best=0;
    auto cs=reps(c);size_t tests=0;
    for(mask C:cs){
      vector<mask> l,r;vector<int> s;
      for(mask t=C;t;t=(t-1)&C)if(pop(t)==8-a){
        l.push_back(t);r.push_back(C^t);s.push_back(sign(t,C^t));
      }
      assert(l.size()<=10);
      auto L=patterns(a,l,vector<int>(s.size(),1)), R=patterns(b,r,s);
      tests+=L.size()*R.size();
      for(auto &[x,u]:L)for(auto &[y,v]:R){
        int sum=0;for(int j=0;j<10;j++)sum+=x[j]*y[j];
        best=max(best,abs(sum));
        if(abs(sum)>global){
          global=abs(sum);
          cout<<"witness "<<global<<" masks "<<u<<" "<<v<<" "<<C<<endl;
        }
      }
    }
    cout<<"split "<<a<<" "<<b<<" "<<c<<" orbits "<<cs.size()<<" pattern pairs "<<tests<<" max "<<best<<endl;
  }
  cout<<"max determinant "<<global<<endl;
}
