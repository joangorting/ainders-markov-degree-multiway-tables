"""Finite integer checks. The Lean proof also covers the infinite tail."""
def mu(j,r,d,n):
    return (2**r-1)*2**d*n*(2**j-2**(r+3))**(n-1)
if not __debug__: raise RuntimeError("Enable assertions")
assert mu(7,2,1,2)==1152
assert 373*2**363 < 99*22*1152*mu(17,5,1,21)
for n in (4,5):
    assert min(7*n+9,40)*2**(7*n+2) <=322*22*mu(7,1,0,n)
for n in range(2,94):
    assert (17*n+23)*2**(17*n+6)<=322*22*1152*mu(17,5,0,n)
assert 2*50*2**40<=322*22*1152*mu(17,5,1,2)
for k in range(32,1600):
    j,r,z=(7,1,1) if k<40 else (17,5,1152)
    n=(k-r-1)//j; d=k-r-n*j
    assert 1<=d<=j and n>0 and (k+1)*2**(k+1)<=322*22*z*mu(j,r,d,n)
for h,u in [(117751,42),(442379,47)]:
    assert 2**(128*u)<h**322<2**(128*(u+1))
print('PASS: 94 compressed comparisons, 1568 dimensions, tail input and both crossings.')
