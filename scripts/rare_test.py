"""Check compression of two large tensor maps on the one-exception sets."""
from flint import fmpq_mat as M
from itertools import product
from math import prod
from test_word import unit,diag

def restrict(T,outs,ins):
    return M([[prod(T[x,y] for x,y in zip(a,b)) for b in ins] for a in outs])
def test(q,n,H):
    # Simulate the general local reflection associated with a ratio H.
    i,j=0,1
    v=M(q,1,[1,H]+list(range(2,q)))
    w=M(q,1,[H,1]+list(range(-q,-2)))
    I=diag([1]*q)
    R=I-2*v*M(1,q,[1]+[0]*(q-1))
    S=I-2*w*M(1,q,[0,1]+[0]*(q-2))
    E=[x for x in product(range(q),repeat=n) if x.count(i)==1 and j not in x]
    F=[tuple(j if t==i else t for t in x) for x in E]
    assert len(E)==n*(q-2)**(n-1)
    U=restrict(R,F,E); V=restrict(S,E,F)
    assert U==V==-2*H*diag([1]*len(E))
    assert V*U==4*H*H*diag([1]*len(E))
    print(q,n,H,len(E),'OK')
if __name__=='__main__':
    test(4,5,8)
    test(8,3,11)
    test(16,3,8)
    test(32,2,64)
