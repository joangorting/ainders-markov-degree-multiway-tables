"""Exact kernel, Smith form and circuit certificates for ternary tables."""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod
from flint import fmpz_mat as Mat

H = ((1, 0), (0, 1), (-1, -1))


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def words(q, k):
    return list(product(range(q), repeat=k))


def kernel(k):
    return Mat([[prod(H[t][u] for t, u in zip(x, b)) for b in words(2, k)]
                for x in words(3, k)])


def rows(b, ix):
    return Mat([[b[i, j] for j in range(b.ncols())] for i in ix])


def factors(a):
    d = a.snf()
    check(d.is_snf(), 'Smith form')
    return [int(d[i,i]) for i in range(min(a.nrows(), a.ncols())) if d[i,i]]


def arithmetic(a, determined=None):
    ds = factors(a) if determined is None else determined
    check(len(ds) == a.rank() > 0, 'rank')
    return dict(smith=ds, determinantal_divisor=prod(ds))


def cofactors(r):
    n = r.ncols()
    check(r.nrows() == n-1, 'cofactor shape')
    data = r.tolist()
    return [(-1)**j * int(Mat([row[:j]+row[j+1:] for row in data]).det())
            for j in range(n)]


def mv(b, y):
    return list(map(int, (b * Mat(len(y), 1, y)).entries()))


def linecheck(z, k):
    for i in range(k):
        stride = 3**i
        for j in range(len(z)):
            if (j//stride) % 3 == 0:
                check(z[j]+z[j+stride]+z[j+2*stride] == 0, 'nonzero line')


def certify(k, b, ids):
    """Verify all signed maximal minors independently of the exchange search."""
    r = rows(b, ids)
    c = cofactors(r)
    g = gcd(*c)
    # When all (s-1)-minors have gcd one, the determinantal-divisor
    # theorem fixes both Smith lists. Avoid coefficient swell in rectangular SNF.
    forced = g == 1 and k >= 6
    sn = arithmetic(r, [1]*r.nrows() if forced else None)
    check(g > 0 and g == sn['determinantal_divisor'], 'cofactor content')
    y = [u//g for u in c]
    z = mv(b, y)
    check(gcd(*z) == 1 and all(z[i] == 0 for i in ids), 'primitive support')
    linecheck(z, k)
    peak, mass = max(map(abs, z)), sum(map(abs, z))
    v = next(i for i,t in enumerate(z) if abs(t) == peak)
    square = rows(b, [v]+ids)
    check(int(square.det()) == z[v]*g, 'Laplace expansion')
    check(peak*g <= cap(k), 'Hadamard')
    sq = arithmetic(square, [1]*r.nrows()+[peak] if forced else None)
    check(sq['determinantal_divisor'] == peak*g, 'square Smith')
    adj, den = (square.inv()*(peak*g)).numer_denom()
    check(den == 1, 'adjugate')
    contents = [gcd(*map(int,col)) for col in adj.transpose().tolist()]
    orders = [peak*g//t for t in contents]
    check(contents[0]==g and lcm(*orders)==sq['smith'][-1], 'pointed orders')
    # The lifted pair has disjoint support, with negative and positive parts swapped.
    lift = z + [-u for u in z] + [0]*len(z)
    linecheck(lift, k+1)
    check(sum(max(t,0) for t in lift) == mass, 'positive mass')
    coprime = [i for i,t in enumerate(z) if t and gcd(t,peak) == 1]
    u = min(coprime, key=lambda i: abs(z[i])) if coprime else None
    return dict(k=k, smith_method="determinantal divisors" if forced else "FLINT SNF",
                R_indices=ids, R=sn, signed_cofactors=c, primitive_binary=y,
                appended_index=v, square=sq, abs_det=peak*g, gcd=g,
                row_deletion_gcds=contents, coordinate_orders=orders,
                primitive_height=peak, support=sum(t != 0 for t in z), l1=mass,
                lift_degree=mass, coprime_anchor=u, anchor_abs=abs(z[u]) if u is not None else None)


def cap(k):
    s = 2**k
    return isqrt(s**s // 3**(k*s//2))


def exhaustive(k,b):
    """All (s-1)-sets via point transitivity and stabilizer orbits."""
    from itertools import permutations
    xs = words(3,k)
    m,s = 3**k, 2**k
    q = s-1
    perms = [[xs.index(tuple((-x[j])%3 if flip[j] else x[j] for j in p)) for x in xs]
             for p in permutations(range(k)) for flip in words(2,k)]
    seen, distribution, raw = set(), Counter(), Counter()
    reps = {}
    for rest in combinations(range(1,m),q-1):
        if rest in seen:
            continue
        orbit = {tuple(sorted(p[j] for j in rest)) for p in perms}
        seen.update(orbit)
        ids = [0,*rest]
        c = cofactors(rows(b,ids))
        g = gcd(*c)
        if not g:
            distribution[(0,0,0,0)] += len(orbit)
            continue
        z = mv(b,[t//g for t in c])
        key = (g, max(map(abs,z)), sum(map(abs,z)), sum(t!=0 for t in z))
        distribution[key] += len(orbit)
        reps.setdefault(key,ids)
        for t in z:
            if t:
                raw[g*abs(t)] += len(orbit)
    check(len(seen) == comb(m-1,q-1), 'pointed coverage')
    def unpoint(n, divisor):
        check((n*m) % (q*divisor) == 0, 'incidence count')
        return n*m//(q*divisor)
    hist = {d:unpoint(c,s) for d,c in raw.items()}
    hist[0] = comb(m,s)-sum(hist.values())
    check(hist[0] >= 0 and sum(d*d*c for d,c in hist.items()) == 3**(k*s//2), 'Cauchy-Binet')
    out = [dict(gcd=t[0], height=t[1], l1=t[2], support=t[3], count=unpoint(n,1),
                example_R=reps.get(t)) for t,n in sorted(distribution.items())]
    check(sum(t['count'] for t in out) == comb(m,q), 'unpointed coverage')
    return dict(k=k, delta=max(hist), abs_det_counts=hist, M=max(t[1] for t in reps),
                max_circuit_l1=max(t[2] for t in reps), R_counts=out)
