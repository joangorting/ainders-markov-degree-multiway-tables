"""Exact certificate for a protected seven-bit seed. Standard-library Python 3.10+."""
from fractions import Fraction
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")

# Zero-based row labels for B_7. Last trit varies fastest.
I = [
    3, 5, 9, 11, 12, 14, 27, 29, 30, 32,
    36, 38, 39, 41, 81, 83, 84, 86, 90, 92,
    93, 95, 108, 110, 111, 113, 117, 119, 120, 122,
    2159, 243, 1692, 637, 1807, 430, 290, 1956, 476, 2016,
    308, 1104, 611, 1737, 523, 1909, 293, 2026, 407, 327,
    1871, 576, 1796, 478, 2042, 351, 623, 462, 2167, 2148,
    1780, 364, 446, 1542, 1288, 735, 1426, 826, 1630, 1722,
    2119, 834, 1000, 967, 1490, 765, 1996, 1255, 1994, 1450,
    1298, 1641, 2101, 1476, 2045, 740, 906, 1566, 919, 1330,
    1355, 945, 1577, 2172, 971, 1035, 1919, 411, 976, 1233,
    1231, 1398, 986, 999, 1973, 1186, 1778, 1413, 2013, 1203,
    1852, 1054, 1782, 1059, 1115, 1855, 1151, 1308, 1147, 1906,
    1950, 1084, 1184, 1089, 1333, 1860, 1850,
]

# Binary restriction, before checkerboard sign change. Last bit varies fastest.
y = [
    1, -4251286, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 4, 76, 17158, 119244, -119235, -155, 694,
    -119257, 119266, 33065, -31568, -9, 0, -130099, 128602, -76, 72,
    0, 100075, 0, 1121, -274, 111, 0, 4, -33141, 1605445,
    -265, -1232, 1497, 0, -8, 1351861, 8, 669024, 7, -7,
    -11, -798, 12, -21, -993512, 993512, 0, -1152270, 8555, 9131,
    -4, -72, 0, -550181, 1, 7, 3, -7, 0, 21,
    632684, -33452, -9, 9, 152746, -1087229, 10, -49074, -87, 0,
    -9, 971, 166, -166, 0, 0, -104796, 93939, 9, -151460,
    2302, -9131, 76, 0, -76, -68158, 32262, -33387, -3, 166,
    15544, 33431, 19183, 0, 0, -9, -34727, 33230,
]


def row(label):
    trits = [(label // 3**j) % 3 for j in reversed(range(7))]
    factors = ((1, 0), (0, 1), (-1, -1))
    return [
        prod(factors[t][b] for t, b in zip(trits, bits))
        for bits in product(range(2), repeat=7)
    ]


def determinant(matrix):
    """Fraction-free elimination, with divisibility checked at every step."""
    a = [list(r) for r in matrix]
    n = len(a)
    sign, previous = 1, 1
    for i in range(n-1):
        chosen = next((p for p in range(i,n) if a[p][i]), None)
        if chosen is None:
            return 0
        if chosen != i:
            a[i], a[chosen] = a[chosen], a[i]
            sign *= -1
        for p in range(i+1, n):
            for t in range(i+1, n):
                x = a[i][i]*a[p][t] - a[p][i]*a[i][t]
                a[p][t], rem = divmod(x, previous)
                assert rem == 0
        previous = a[i][i]
    return sign*a[-1][-1]


def dense(j, face, e, r, d, n):
    assert min(r,d,n) >= 1 and j > r+3 and face >= r+3
    k = r+d+n*j
    gain_multiplier = (2**r-1)*2**d*n*(2**j-2**(r+3))**(n-1)
    return k, 1+n*(r+2), e*gain_multiplier


if __name__ == "__main__":
    assert len(I) == len(set(I)) == 127 and all(0 <= i < 3**7 for i in I)
    assert len(y) == 128 and y[:32] == [1, -4251286]+[0]*30
    zero = [row(i) for i in I]
    assert all(sum(a*b for a,b in zip(r,y)) == 0 for r in zero)
    assert determinant([row(0)]+zero) == 1
    assert determinant([row(1)]+zero) == -4251286
    v = [((-1)**i.bit_count())*a for i,a in enumerate(y)]
    assert v[:32] == [1, 4251286]+[0]*30
    assert v[1] >= 2**22
    first = dense(7, 5, 1, 2, 1, 2)
    assert first == (17,9,1152)
    k, f, e = dense(*first, 5, 1, 21)
    assert (k,f) == (363,148) and f >= k//4+3
    cert = Fraction(22*e, (k+10)*2**k)
    assert cert > Fraction(1,99)
    print("PASS. Seed gain 4251286, face dimension 5, determinants +1 and -4251286.")
    print("Dimension 363, protected face 148, adjusted rate above 1/99.")
    print("Exact rational certificate", cert)
