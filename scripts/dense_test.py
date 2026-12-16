"""Exact tests for the high-density construction. Integers use low bit first for the port."""
from itertools import product
from math import prod
import json
from flint import fmpq_mat as M
from test_word import frame,diag
def gray(b):
    return [i^(i>>1) for i in range(1<<b)]
def grid(lists):
    z=[()]
    for l in reversed(lists):
        z=[(v,)+x for k,v in enumerate(l) for x in (z if k%2==0 else z[::-1])]
    return z

def adj(x,y):
    return sum((v^w).bit_count() for v,w in zip(x,y))==1

def wiring(n,r,j,d):
    L=1<<r; p=8*L; q=1<<j
    assert q>p and d>=1 and r>=1
    used={}; edges=[]
    def new(x,bit): assert x not in used;used[x]=bit;return x
    def tie(a,b):
        assert adj(a,b) and used[a]==used[b]
        edges.append((a,b))
    # Port coordinate fields b, tag, helper bits. Active tags are nonzero.
    def port(t,b): return 2*t+b
    i,jj=2,3
    ui,uj=p+i,p+jj
    context_bits=gray((p.bit_length()-1))
    def reg(v):
        return [p*a+(b^(v%p)) for a,b in grid([gray(j-(p.bit_length()-1))[1:],context_bits])]
    z=0;prev=None; start=None
    for l in range(n):
        seed=[uj if a<l else ui for a in range(n) if a!=l]
        lists=[gray(r)[1:],*[reg(b) for b in seed],gray(d-1)]
        path=grid(lists)
        path=[(t,tuple(x[:-1]),2*x[-1]+(l%2)) for t,*x in path]
        path=path+[(t,x,w^1) for t,x,w in reversed(path)]
        def point(v,b,h=0):
            t,x,w=v
            return (w,)+x[:l]+(port(t,b)+h,)+x[l:]
        for k,v in enumerate(path):
            a=new(point(v,0),z)
            if prev is None: start=a
            elif not k:
                temp=list(a);temp[l]=jj
                bridge=new(tuple(temp),z)
                tie(prev,bridge);tie(bridge,a)
            else:
                h=(2*L)<<(k%2)
                u=new(point(path[k-1],1,h),z)
                mid=new(point(path[k-1],0,h),z)
                w=new(point(v,0,h),z)
                tie(prev,u);tie(u,mid);tie(mid,w);tie(w,a)
            z+=1
            prev=new(point(v,1),z)
    assert z==n*(L-1)*(q-p)**(n-1)*(1<<d)
    x=new((0,)+(ui,)*n,0)
    y=new((n%2,)+(uj,)*n,z)
    tie(start,x);tie(prev,y)
    if n%2:
        u=new((0,)+y[1:],z);tie(y,u);y=u
    for a in range(n,1,-1):
        u=new(y[:a]+(ui,)+y[a+1:],z);tie(y,u);y=u
    assert adj(x,y)
    face={a:b for a,b in used.items() if a[0]==0 and all(p<=c<2*p for c in a[1:]) and all(c%2==0 for c in a[2:])}
    assert face=={x:0,y:z}
    assert len(used)-len(edges)==z+1
    print('wire PASS',n,r,j,d,'transmissions',z,'edges',len(edges),'new port bits',1+n*(p.bit_length()-2))
    return used,edges,x,y

def local():
    # Build arbitrary-size sparse-faced seeds from a genuine four-axis circuit.
    cert=json.load(open('certificates.json'))['4']['cert']
    b=frame(4)
    v=cert['primitive_binary']
    assert v[9]==1 and abs(v[11])==5
    R=M([b.tolist()[a] for a in cert['R_indices']])
    assert R.rank()==15 and R*M(16,1,v)==M(15,1)
    # Check tensor interpolation on an unpadded seed. Two exceptions i,j, ordinary letters elsewhere.
    n=2; q=16; i=9; j=11
    rows=M([[int(a==i) for a in range(q)]]+R.tolist())
    def T(A):
        return M([[A[a,c]*A[b,d] for c,d in product(range(q),repeat=2)] for a,b in product(range(q),repeat=2)])
    X=T(rows)
    B=[a*q+b for a,b in product(range(q),repeat=2) if a==i or b==i]
    F=[a*q+b for a,b in product(range(q),repeat=2) if (a==j and b not in (i,j)) or (b==j and a not in (i,j))]
    E=[(i if a==j else a)*q+(i if b==j else b) for a,b in map(lambda t:divmod(t,q),F)]
    basis=M([X.tolist()[a*q+b] for a,b in product(range(1,q),repeat=2)]+[[int(c==l) for c in range(q*q)] for l in B])
    inv=basis.inv()
    assert abs(basis.det())==1
    H=M([[inv[f,(q-1)**2+B.index(e)] for e in E] for f in F])
    assert H==v[j]*diag([1]*len(E))
    print('tensor interpolation PASS',basis.nrows(),len(E),v[j])
    # Prefix sums distinguish tags because all unrelated port values vanish.
    for r in (1,2,3,6):
        tags=range(1,2**r)
        for t in tags:
            for a in tags:
                for s in (0,1):
                    assert sum((v[9+2*s] if u==a else 0) for u in tags if not u&~t)==(v[9+2*s] if not a&~t else 0)
    print('prefix isolation PASS')
if __name__=='__main__':
    local()
    for args in [(1,3,7,3),(2,2,6,2),(3,1,5,1),(3,2,6,2),(4,1,5,1)]:
        wiring(*args)
