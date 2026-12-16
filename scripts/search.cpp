// Random pivot walks and steepest determinant exchanges, all integral.
#include <algorithm>
#include <cassert>
#include <numeric>
#include <random>
#include <iostream>
#include <vector>
#include <cstdlib>
using namespace std;
using Z = long long;
Z M[729][64], B[729][64],d, best,vol;
int I[64],m,n,k;
mt19937 gen(722309);
void pivot(int a,int b){
 Z p=M[a][b];assert(p);
 // If d and all exchange determinants have magnitude below 2^30,
 // the signed product differences and all divisions fit in int64_t.
 assert(abs(p)<(1LL<<30));
 for(int i=0;i<m;i++){
   Z x=M[i][b];
   if(i==a)continue;
   for(int j=0;j<n;j++)if(j!=b){
     Z v=p*M[i][j]-x*M[a][j];
     assert(abs(v/d)<(1LL<<30)&&v%d==0);
     M[i][j]=v/d;
   }
 }
 fill_n(M[a],n,0); M[a][b]=p; d=p;I[b]=a;
}
void score(int trial){
 if(abs(d)<best)return;
 for(int j=0;j<n;j++){
   Z g=0; for(int i=0;i<m&&g!=1;i++)g=gcd(g,M[i][j]);
   if(abs(d)/g>best || abs(d)>vol){
     vol=max(vol,abs(d));best=max(best,abs(d)/g);
     cout<<trial<<" "<<abs(d)<<" "<<abs(d)/g<<" "<<j;for(int l=0;l<n;l++)cout<<" "<<I[l];cout<<endl;
   }
 }
}
int main(int argc,char**argv){
 assert(argc==3||argc==4);k=atoi(argv[1]);n=1<<k;m=1;for(int i=0;i<k;i++)m*=3;
 for(int i=0;i<m;i++)for(int j=0;j<n;j++){
   int a=i,b=j,c=1;while(a||b){c*=a%3==2?-1:(a%3==b%2);a/=3;b/=2;}B[i][j]=c;
 }
 for(int trial=1;trial<=atoi(argv[2]);trial++){
  for(int j=0;j<n;j++){int a=j,t=1,x=0;while(a){x+=(a%2)*t;t*=3;a/=2;}I[j]=x;}
  d=1;for(int i=0;i<m;i++)copy_n(B[i],n,M[i]);
  for(int t=0;t<2*n;t++){
   int i,j;do{i=gen()%m;j=gen()%n;}while(!M[i][j]);
   pivot(i,j);
  }
  if(argc==4){
   int blocked[64]={},banned[729]={};
   for(int t=1;t<=atoi(argv[3]);t++){
     int a=-1,b=-1,count=0;Z mx=0;
     for(int i=0;i<m;i++)if(banned[i]<t)for(int j=0;j<n;j++){
       Z u=abs(M[i][j]);
       if(u>=mx&&u&&i!=I[j]&&blocked[j]<t){
        if(u>mx){count=0;mx=u;}
        if(gen()%++count==0){a=i;b=j;}
       }
     }
     score(trial);
     if(a<0)break;
     blocked[b]=t+gen()%(n/4);banned[I[b]]=t+6+gen()%(n/2);
     pivot(a,b);
   }
  }
  for(int t=0;t<4*n;t++){
   int a=-1,b=-1,count=0;Z mx=abs(d);
   for(int i=0;i<m;i++)for(int j=0;j<n;j++){
     Z u=abs(M[i][j]);if(u>=mx&&i!=I[j]){
      if(u>mx){count=0;mx=u;}
      if(gen()%++count==0){a=i;b=j;}
     }
   }
   if(mx==abs(d))score(trial);
   if(a<0)break;
   pivot(a,b);
  }
  score(trial);
 }
}
