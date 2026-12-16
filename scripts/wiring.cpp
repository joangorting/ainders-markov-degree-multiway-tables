// Sparse exhaustive audit of the zero-prefix layer of the h=5 construction.
// g++ -std=c++17 -O3 -Wall -Wextra -pedantic wiring.cpp -o wiring && ./wiring
// Only the wiring is checked. Bulk products, gains and recurrence are not tested.
// The line alphabet has b=q-1 digits. Fields below are least significant first.
// Off-path sites are pinned to zero. All wire rows sum over a FULL b-point line.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using W = std::uint64_t;
using List = std::vector<W>;
void check(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }

// Forward/backward traversal of the inner factor across outer steps.
List product(const List& outer,const List& inner) {
    List z;
    z.reserve(outer.size()*inner.size());
    bool rev=false;
    for (W x:outer) {
        for (std::size_t i=0;i<inner.size();++i)
            z.push_back(x+inner[rev ? inner.size()-1-i : i]);
        rev=!rev;
    }
    return z;
}
void audit(int base,int j,int r,int d,int n) {
    const W b=base;
    const int m=d+n*j, t=6, u=t+r;
    check(base>=2 && n>=1 && d>=1 && r>=1 && j>=u+3,"parameters");
    const W mult=W(1)<<63;
    List pw{1};
    for (int i=1;i<=m;++i) {
        check(pw.back()<mult/b,"word size");
        pw.push_back(pw.back()*b);
    }
    auto digit=[&](W w,int a){ return w/pw[a]%b; };
    auto color=[&](W w){ W s=0; for(;w;w/=b) s+=w%b; return s%b; };
    auto gray=[&](int dim,W start,bool punctured){
        List ret{0};
        for(int i=0;i<dim;++i){
            List one;
            for(W z=0;z<b;++z) one.push_back(((z+digit(start,i))%b)*pw[i]);
            ret=product(one,ret);
        }
        check(ret.front()==start,"gray start");
        if(punctured){
            check(start==0 && ret.size()>1 && ret[1]==1,"punctured start");
            ret.erase(ret.begin());
        }
        return ret;
    };
    auto scaled=[](List a,W factor){ for(auto& x:a)x*=factor;return a; };
    auto pos=[&](int l){return d+l*j;};
    // Letter digits are endpoint, A, B, data 1, data 2, gamma, tag, outside.
    const W iStar=pw[t], I=pw[u]+iStar, O=I+1;
    const W A=pw[1], B=pw[2], U=pw[3], V=pw[4], G=pw[5];
    W allI=0,allO=0;
    for(int l=0;l<n;++l) {allI+=I*pw[pos(l)];allO+=O*pw[pos(l)];}
    const W last=allI+pw[pos(0)];
    W N=(pw[r]-1)*pw[d]*n;
    for(int l=1;l<n;++l) N*=pw[j]-pw[u];
    List path;path.reserve(N*11+8*n+4);
    // A bit on a destination records a multiplier, deliberately NOT a wire row.
    auto here=[&](){return path.back()&(mult-1);};
    auto append=[&](W w,bool multiplication=false) {
        check(w<pw[m],"overflow");
        if (!path.empty()) check(w!=here(),"stationary step");
        path.push_back(w|(multiplication ? mult:0));
    };
    append(allI);
    W ports=0;
    for (int l=0;l<n;++l) {
        const W stride=pw[pos(l)];
        List z=scaled(gray(r,0,true),iStar*stride);
        for(int p=0;p<n;++p) if(p!=l) {
            auto out=scaled(gray(j-u,0,true),pw[u]);
            auto lo=gray(u,p<l?iStar+1:iStar,false);
            z=product(z,scaled(product(out,lo),pw[pos(p)]));
        }
        z=product(z,scaled(gray(d-1,0,false),b));
        List seq=z;
        // Out at switch 0; back on 1..b-1, ending at 1 for either parity.
        for(std::size_t a=z.size();a>0;--a)
            for(W h=1;h<b;++h) seq.push_back(z[a-1]+(a%2 ? b-h:h));
        if(l%2)std::reverse(seq.begin(),seq.end());
        check(seq.size()*n==N && seq.front()%pw[d]==W(l%2)
              && seq.back()%pw[d]==W(1-l%2),"switch endpoints");
        if(l==0) {
            check(seq.front()==allI-pw[u]*stride,"first input");
            append(seq.front());
        } else {
            // Previous slot is active at its output. Transfer using gamma flags.
            const W old=pw[pos(l-1)];
            append(here()+G*old);
            append(here()-pw[u]*stride);
            append(here()+G*stride);
            append(here()-G*old);
            append(here()+pw[u]*old);
            append(here()-G*stride);
            check(here()==seq.front(),"slot bridge");
        }
        for(std::size_t e=0;e<seq.size();++e){
            W x=seq[e];
            check(here()==x && (x/stride)%pw[t]==0
                  && (x/stride)%pw[j]<pw[u] && (x/stride)%pw[j]>=pw[t],"port");
            for(int p=0;p<n;++p) if(l!=p)
                check((x/pw[pos(p)])%pw[j]>=pw[u],"ordinary context");
            append(x+stride,true);++ports;
            if(e+1==seq.size()) break;
            W y=seq[e+1],a=color(x),c=color(y);
            check(a!=c,"improper color");
            append(here()+A*stride);
            if(a) append(here()+a*U*stride);
            if(c) append(here()+c*V*stride);
            append(here()+B*stride);
            append(y+(1+A+B+a*U+c*V)*stride);
            append(here()-stride);
            append(here()-A*stride);
            if(c)append(here()-c*V*stride);
            if(a)append(here()-a*U*stride);
            append(here()-B*stride);
            check(here()==y,"context link");
        }
    }
    append(here()+pw[u]*pw[pos(n-1)]);
    check(here()==allO+W(n%2),"exit");
    if(n%2)append(allO);
    for(int l=n-1;l>0;--l)append(here()-pw[pos(l)]);
    check(here()==last && ports==N,"last output");
    List sorted=path;
    W faces=0;
    for(W& w:sorted){
        w&=mult-1;
        bool inside=(w%pw[d]==0);
        for(int p=0;p<n && inside;++p) {
            const W x=(w/pw[pos(p)])%pw[j];
            inside=(x/pw[u]==1 && (p==0 || x%b==0));
        }
        if(inside){
            check(w==allI || w==last,"contaminated face");++faces;
        }
    }
    check(faces==2,"face size");
    std::sort(sorted.begin(),sorted.end());
    check(std::adjacent_find(sorted.begin(),sorted.end())==sorted.end(),"collision");
    W wires=0,others=0;
    for(std::size_t e=1;e<path.size();++e){
        const W x=path[e-1]&(mult-1),y=path[e]&(mult-1);
        int a=0;
        while(a<m && digit(x,a)==digit(y,a))++a;
        check(a<m && x/pw[a+1]==y/pw[a+1],"not a single-coordinate step");
        if(path[e]&mult)continue;
        ++wires;
        W from=digit(x,a),to=digit(y,a),baseword=x-from*pw[a];
        for(W z=0;z<b;++z)if(z!=from && z!=to){
            ++others;
            check(!std::binary_search(sorted.begin(),sorted.end(),baseword+z*pw[a]),
                  "third occupied site");
        }
    }
    check(wires+N+1==path.size() && others==(b-2)*wires,"accounting");
    std::cout<<"PASS b="<<b<<" q="<<b+1<<" j="<<j<<" r="<<r<<" d="<<d
      <<" n="<<n<<" k="<<m+r<<" N="<<N<<" vertices="<<path.size()
      <<" wire_lines="<<wires<<" other_sites_checked="<<others
      <<" duplicates=0 occupied_extra=0 new_face_dimension="<<1+n*(r+5)
      <<" occupied_on_face="<<faces<<std::endl;
}
int main(){
    audit(2,11,2,2,2);
    audit(4,10,1,5,1);
    audit(3,10,1,1,2);
}
