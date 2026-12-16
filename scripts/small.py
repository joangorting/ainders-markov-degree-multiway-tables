"""python3 small.py   (standard library, no -O)
Complete finite instance of the b=3, h=5 step with j=10, r=d=n=1.
Use unsigned indicator rows. A wildcard ranges over ALL three digits.
Order: prefix, switch, three outside digits, tag, A,B,u,v,gamma,endpoint.
Each singleton/line has a fresh unit pivot, except the six 15x15 blocks
verified by exact determinants. Ordering by these steps makes the anchored
matrix block lower triangular. No symbolic or floating-point rank estimate.
"""
from fractions import Fraction
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions")
R = [48,6,22,38,46,67,27,12,17,35,18,69,74,79,57]
v = [1,-8,-1,5,-1,6,0,-5,0,2,1,-3,2,-2,-1,5]
bits = list(product(range(2),repeat=4))
ternary = list(product(range(3),repeat=4))
size = 3**12
weights = [3**i for i in reversed(range(12))]
solved = bytearray(size)
value = [0]*size
star = -1


def index(p):
    assert len(p)==12 and all(0<=i<=2 for i in p)
    return sum(i*w for i,w in zip(p,weights))


def row(mask):
    return [index(p) for p in product(*(range(3) if i==star else [i] for i in mask))]


def determinant(m):
    a = [[Fraction(x) for x in r] for r in m]
    det = 1
    for i in range(len(a)):
        z = next(j for j in range(i,len(a)) if a[j][i])
        if z!=i:
            a[z],a[i] = a[i],a[z]
            det = -det
        det *= a[i][i]
        for j in range(i+1,len(a)):
            f = a[j][i]/a[i][i]
            for k in range(i,len(a)):
                a[j][k] -= f*a[i][k]
    return det


def letter(a,w,t,h=(0,0,0,0,0),e=0,out=(0,0,0)):
    return (a,w,*out,t,*h,e)


def seed(t,w,p):
    return letter(t,w,t,e=p[3],out=p[:3])


def at(x,e=0,A=0,B=0,u=0,z=0):
    t,w = x
    return letter(0,w,t,(A,B,u,z,0),e)


def tail(e,w=0):
    return letter(0,w,1,e=e,out=(1,0,0))


# Nonzero-tag path at switch 0; return in alternating switch order ending at 1.
contexts = [(1,0),(2,0),(2,1),(2,2),(1,2),(1,1)]
assert set(contexts)==set(product([1,2],range(3)))
path = [tail(0),at(contexts[0])]
for i,x in enumerate(contexts):
    assert path[-1]==at(x)
    path.append(at(x,1))
    if i+1==len(contexts):
        break
    y = contexts[i+1]
    a,c = sum(x)%3,sum(y)%3
    assert a!=c
    for p in [at(x,1,1),at(x,1,1,0,a),at(x,1,1,0,a,c),at(x,1,1,1,a,c),
              at(y,1,1,1,a,c),at(y,0,1,1,a,c),at(y,0,0,1,a,c),
              at(y,0,0,1,a),at(y,0,0,1),at(y)]:
        if path[-1]!=p:
            path.append(p)
path.extend([tail(1,1),tail(1)])
assert len(path)==len(set(path))
live = set(map(index,path))
for t,w in contexts:
    live.update(index(seed(t,w,p)) for p in bits)
assert len(live)==len(path)+16*len(contexts)

# Each excluded index has its own permitted singleton equation, with a unit pivot.
pins = 0
for i in range(size):
    if i not in live:
        assert not solved[i] and value[i]==0
        solved[i] = 1
        pins += 1
anchor = index(path[0])
assert not solved[anchor]
solved[anchor],value[anchor] = 1,1
equations = []
mults = {at(x):x for x in contexts}
blocks = []
wire_count = 0


def pivot(mask,p):
    r = row(mask)
    k = index(p)
    assert [i for i in r if not solved[i]]==[k]
    value[k] = -sum(value[i] for i in r if i!=k)
    solved[k] = 1
    equations.append(r)


for x,y in zip(path,path[1:]):
    if x not in mults:
        mask = tuple(l if l==r else star for l,r in zip(x,y))
        assert mask.count(star)==1
        assert set(row(mask)) & live == {index(x),index(y)}
        pivot(mask,y)
        wire_count += 1
        continue
    t,w = mults[x]
    assert y==at((t,w),1)
    ids = [index(seed(t,w,p)) for p in bits]
    pivot((star,*x[1:]),seed(t,w,bits[0]))
    assert solved[ids[0]] and not any(solved[i] for i in ids[1:])
    rows = []
    for z in R:
        pattern = tuple(star if i==2 else i for i in ternary[z])
        r = row(seed(t,w,pattern))
        assert all(solved[j] or j in ids[1:] for j in r)
        rows.append(r)
    m = [[int(i in r) for i in ids[1:]] for r in rows]
    det = determinant(m)
    assert abs(det)==1
    blocks.append(int(det))
    for j in range(1,16):
        value[ids[j]] = v[j]*value[ids[0]]
        solved[ids[j]] = 1
    equations.extend(rows)
    pivot((star,*y[1:]),y)
    assert value[index(y)]==-8*value[index(x)]

assert len(blocks)==6 and all(solved)
assert pins+len(equations)==size-1
assert all(sum(value[i] for i in r)==0 for r in equations)
assert all(value[i]==0 for i in range(size) if i not in live)
assert value[anchor]==1 and abs(value[index(path[-1])])==8**6
face = row((0,0,1,0,0)+(star,)*7)
assert len(face)==3**7
assert {i for i in face if value[i]}=={anchor,index(path[-1])}
print("PASS b=3 q=4 j=10 r=d=n=1 k=12 variables",size)
print("zero equations",pins+len(equations),"singleton pins",pins,
      "block rows",15*len(blocks),"prefix rows",2*len(blocks),"wire rows",wire_count)
print("15x15 block determinants",blocks,"absolute anchored determinant",abs(prod(blocks)))
print("input",value[anchor],"exit",value[index(path[-1])],"absolute gain",8**6)
print("clean face size",len(face),"occupied sites",2)

# Lift to q=4 using T=[I_3; -1,-1,-1] on each digit.
# Implicit zero coordinates are never stored. Each nonzero grid site
# contributes at 2^12 addresses, replacing any chosen digits by 3.
from collections import defaultdict
table = defaultdict(int)
for i in live:
    if value[i]==0:
        continue
    digits = [i//p%3 for p in weights]
    key = sum(z*4**(11-l) for l,z in enumerate(digits))
    terms = [(key,value[i])]
    for l,z in enumerate(digits):
        offset = (3-z)*4**(11-l)
        terms += [(k+offset,-a) for k,a in terms]
    for k,a in terms:
        table[k] += a
table = {k:a for k,a in table.items() if a}
for l in range(12):
    sums = defaultdict(int)
    shift = 2*l
    for k,a in table.items():
        sums[k & ~(3<<shift)] += a
    assert not any(sums.values())
# Check restriction back to original coordinates, including sparse zeros.
restored = {}
for k,a in table.items():
    digits = [(k>>(2*i)) & 3 for i in reversed(range(12))]
    if 3 not in digits:
        restored[index(digits)] = a
assert restored=={i:value[i] for i in live if value[i]}
print("lifted support",len(table),"max abs",max(map(abs,table.values())),
      "L1",sum(map(abs,table.values())),"all 12 marginal tables zero")

