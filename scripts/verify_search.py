"""Exact FLINT replay of the integral exchange search and exhaustive small cases."""
from pathlib import Path
import json, math
from flint import fmpz_mat
from smith_ternary_fibers import kernel,exhaustive,certify

def results(k):
    b=kernel(k)
    if k<=3:
        a=exhaustive(k,b)
        c=max(a['R_counts'],key=lambda t:(t['height'],t['l1']))
        witness=certify(k,b,c['example_R'])
        return dict(exhaustive=True,det_hist=a['abs_det_counts'],max_l1=a['max_circuit_l1'],cert=witness)
    trials=[]
    if k==4:
        raw=Path('exhaustive4.log').read_text().splitlines()
        assert raw[-1]=='max determinant 8'
        for line in raw:
            if line.startswith('witness'):
                v=line.split()
                ids=[27*t+i for t,x in enumerate(v[3:]) for i in range(27) if int(x)>>i&1]
                assert len(ids)==16 and abs(fmpz_mat([b.tolist()[j] for j in ids]).det())==int(v[1])
    for method in (['search','tabu'] if k>4 else ['search']):
      for line in Path('%s%d.txt'%(method,k)).read_text().splitlines():
        trial,det,h,mark,*ids=map(int,line.split())
        a=fmpz_mat([b.tolist()[j] for j in ids]) if k<5 else fmpz_mat([[b[i,j] for j in range(2**k)] for i in ids])
        assert abs(a.det())==det
        adj,den=(a.inv()*det).numer_denom()
        assert den==1
        orders=[det//math.gcd(*map(int,c)) for c in adj.transpose().tolist()]
        assert h==orders[mark]
        trials.append((max(orders),det,trial,orders.index(max(orders)),ids,method))
    best,d,t,i,ids,method=max(trials)
    c=certify(k,b,ids[:i]+ids[i+1:])
    assert c['primitive_height']>=best
    return dict(exhaustive_height=(k==4),search_method=method,best_volume_seen=max(t[1] for t in trials),trial=t,cert=c)

if __name__=='__main__':
    data={}
    for k in range(2,7):
        a=data[k]=results(k)
        c=a['cert']
        print(k,c['abs_det'],c['gcd'],c['primitive_height'],math.log2(c['primitive_height'])/(2**k),c['l1'],c['anchor_abs'],a.get('best_volume_seen'))
    Path('certificates.json').write_text(json.dumps(data,indent=2)+'\n')
