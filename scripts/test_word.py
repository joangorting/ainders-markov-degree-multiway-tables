from flint import fmpz_mat as Z,fmpq as Q,fmpq_mat as M
from itertools import product
from math import prod
def frame(k):
 return Z([[prod(a==b if a!=2 else -1 for a,b in zip(x,y)) for y in product(range(2),repeat=k)] for x in product(range(3),repeat=k)])
def unit(n,i,j,d=1):
 t=M(n,n);t[i,j]=d;return t
def diag(d):
 t=M(len(d),len(d))
 for i,x in enumerate(d): t[i,i]=x
 return t
def test():
 n=16; b=frame(4)
 ids=[27,2,6,10,26,31,39,44,46,50,51,55,68,70,72,76]
 a=M([b.tolist()[j] for j in ids])
 I=diag([1]*n)
 i,j=8,4
 D=lambda p:I-unit(n,p,p,2)
 R=a.inv()*D(0)*a
 u=R*D(i)
 v=u*D(j)*u.inv()*D(j)
 print(a.det(),v-I)
 assert v==I+unit(n,j,i,Q(-1,2))
 J=M([[int(k^12==l) for l in range(n)] for k in range(n)])
 x=v.inv();y=J*v*J
 # U(2) L(-1/2) U(2) U(-1) L(1) U(-1)
 z=x**4*y*x**4*v**2*(J*x*J)**2*v**2
 print(z)
 assert z==I+unit(n,j,j)-unit(n,i,i,Q(1,2))
if __name__=='__main__': test()
