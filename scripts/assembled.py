"""Generate actual ternary rows. Test whole instances independently by unimodular elimination."""
from itertools import product
from flint import fmpz_mat
import json
from dense_test import wiring

# Unsigned binary subcube rows, checkerboard variables.
def bits(x): return [u for u in range(x.bit_length()) if x>>u & 1]
def submasks(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x

def idx(k,x,y):
    # A row code in [0,3**k). Vary exactly the coordinates of disagreement.
    return sum((2 if ((x^y)>>l)&1 else (x>>l)&1)*3**l for l in range(k))

def inst(n,r,j,d,base=None):
    L=1<<r; p=8*L; q=1<<j; k=n*j+r+d
    assert j>r+3 and (base is not None or j>=r+6)
    used,edges,start,end=wiring(n,r,j,d)
    def ptr(t,w,*x): return t+L*(w+(sum(a<<(j*l) for l,a in enumerate(x))<<d))
    # Lift the search seed, moving 9,11 to positions 2*t and 2*t+1.
    old=json.load(open('certificates.json'))['4']['cert']
    def coords(y,t):
        u=(y^9)
        return (u>>1&1) + 2*t + p*((u&1)+2*(u>>2))
    def local(t):
        names=[coords(x,t) for x in range(16)]
        rows=[(a,a) for a in range(q) if a not in names]
        for c in old['R_indices']:
            x=sum((c//(3**a)%3==1)<<a for a in range(4))
            y=x+sum((c//(3**a)%3==2)<<a for a in range(4))
            rows.append((names[x],names[y]))
        if base:
            old_k,old_rows,old_i,old_o,old_gain,axes=base
            assert old_k==j and len(axes)>=r+3 and old_i^old_o==1<<axes[0]
            perm=axes[:r+3]+[a for a in range(j) if a not in axes[:r+3]]
            def move(a):
                return sum((((a^old_i)>>b)&1)<<i for i,b in enumerate(perm))^(2*t)
            rows=[(move(row[0]),move(row[1])) for row in old_rows]
        # Select a pivot order for the 15 nontrivial local equations with
        # the starting vertex excluded. Respect it on product rows.
        basis={};pairs=[]
        for a,b in rows:
            row=expand(a,b)
            while True:
                u=next((x for x in row if x in basis),None)
                if u is None: break
                f=row.pop(u)
                for y,c in basis[u].items():
                    tmp=row.get(y,0)-f*c
                    if tmp: row[y]=tmp
                    else: row.pop(y,None)
            x=next(x for x,c in row.items() if x!=2*t and abs(c)==1)
            s=row.pop(x);basis[x]={l:v*s for l,v in row.items()}
            pairs.append((a,b,x))
        return pairs
    rows=[]
    for t in range(1,L):
        R=local(t)
        for w in range(1<<d):
            for z in product(R,repeat=n):
                a,b,x=zip(*z)
                rows.append((ptr(t,w,*a),ptr(t,w,*b),ptr(t,w,*x)))
            for x in product(range(q),repeat=n):
                if 2*t not in x: continue
                if sum(l<p for l in x)==1:
                    for side in [0,1]:
                        f=tuple(2*t+side if l==2*t else l for l in x)
                        rows.append((ptr(0,w,*f),ptr(t,w,*f)))
                else:
                    a=ptr(t,w,*x);rows.append((a,a))
    for w in range(1<<d):
        for x in product(range(q),repeat=n):
            if (w,)+x not in used:
                a=ptr(0,w,*x);rows.append((a,a))
    for e,f in edges: rows.append((ptr(0,*e),ptr(0,*f)))
    # Optional audit of the actual ternary row codes.
    assert len(rows)==len(set(idx(k,z[0],z[1]) for z in rows))==(1<<k)-1
    axes=[r+d]+[r+d+j*l+a for l in range(n) for a in range(1,r+3)]
    gain=5 if base is None else base[4]
    return k,rows,ptr(0,*start),ptr(0,*end),gain**used[end],axes

def expand(a,b):
    return {i:1-2*(i.bit_count()%2) for l in submasks(a^b) for i in [l^(a&b)]}

def run(n,r,j,d,dense,base=None):
    instance=inst(n,r,j,d,base)
    k,rows,i,o,gain,axes=instance
    m=1<<k
    mat=[expand(z[0],z[1]) for z in rows]+[{i:1}]
    if dense:
        A=fmpz_mat(m,m)
        for l,row in enumerate(mat):
            for b,c in row.items(): A[l,b]=c
        assert abs(A.det())==1
        A[m-1,i]=0;A[m-1,o]=1
        assert abs(A.det())==gain
    # Greedy exact unimodular sparse row reduction. Independent of the block proof.
    basis={}; trail=[]; maxrow=0
    for l,row in enumerate(mat):
        v=int(l==m-1)
        while True:
            maxrow=max(maxrow,len(row))
            u=next((x for x in row if x in basis),None)
            if u is None: break
            b,a=basis[u];f=row.pop(u);v-=f*a
            for y,c in b.items():
                tmp=row.get(y,0)-f*c
                if tmp: row[y]=tmp
                else: row.pop(y,None)
        assert row
        pivot=next((x for x,c in row.items() if abs(c)==1),None)
        if l<m-1 and len(rows[l])==3:
            pivot=rows[l][2]
            assert abs(row[pivot])==1
        if pivot is None: raise ValueError((l,len(row),list(row.items())[:15]))
        s=row.pop(pivot)
        basis[pivot]=({x:c*s for x,c in row.items()},s*v)
        trail.append(pivot)
    assert len(basis)==m
    sol={}
    for x in reversed(trail):
        b,a=basis[x]
        sol[x]=a-sum(c*sol[y] for y,c in b.items())
    assert sol[i]==1 and sol[o]==gain
    assert all(sum(c*sol[x] for x,c in expand(z[0],z[1]).items())==0 for z in rows)
    assert all(sol[i^h]==0 for h in submasks(sum(1<<l for l in axes)) if h not in [0,i^o])
    print('assembled PASS',k,m,'unit pivots',len(trail),'largest row',maxrow,'base-5 exponent',next(e for e in range(gain.bit_length()+1) if 5**e==gain),'FLINT',dense,flush=True)
    return instance
if __name__=='__main__':
    a=run(1,1,7,1,True)
    b=run(1,2,8,1,True)
    run(1,1,9,1,False,a)
    run(1,2,11,1,False,b)
    run(2,1,7,1,False)
    run(2,2,8,1,False)
