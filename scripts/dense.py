"""Cross-check the sparse solution of small.py using a dense integer tensor.
Requires Python 3, NumPy and small.py in the same folder. Run without -O.
Does not independently regenerate the wiring or prove rank a second time.
"""
import numpy as np
from small import value, table
x = np.array(value,dtype=np.int64).reshape((3,)*12)
# The sum of absolute input values bounds ANY lifted coordinate, since the
# tensor entries are 0,+1,-1. This bound also suffices for all partial sums.
assert int(np.abs(x).sum())*4**12 < 2**63
for i in range(12):
    x=np.concatenate((x,-x.sum(axis=i,keepdims=True)),axis=i)
assert x.shape==(4,)*12
for i in range(12):
    assert not x.sum(axis=i).any()
idx=np.flatnonzero(x)
assert len(idx)==len(table)
assert all(table[int(i)]==int(x.flat[i]) for i in idx)
assert np.gcd.reduce(x.ravel())==1
positive=int(x[x>0].sum())
negative=-int(x[x<0].sum())
assert positive==negative==1499062284
# Two layers p and n plus two zero layers. Swapping the layers preserves
# every line sum. The cost in positive entries is the sum of both masses.
assert np.array_equal(x.clip(min=0)-(-x).clip(min=0),x)
print('PASS dense check',x.size,'cells, gcd 1, all marginals zero, matches sparse lift')
print('layer masses',positive,negative,'degree of the forced move',positive+negative)
