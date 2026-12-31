"""Independent finite consistency checks. The Lean proof does not use this file."""
from itertools import combinations
from math import comb

def mask(indices):
    return sum(1 << x for x in indices)

def counts(out):
    # A nonempty transitive set has a unique source whose deletion leaves
    # a smaller transitive set. Test all subsets in increasing mask order.
    n = len(out)
    transitive = bytearray(1 << n)
    transitive[0] = 1
    hist = [1] + [0] * n
    for subset in range(1, 1 << n):
        for v in range(n):
            if subset & (1 << v):
                rest = subset ^ (1 << v)
                if (rest & out[v]) == rest and transitive[rest]:
                    transitive[subset] = 1
                    hist[subset.bit_count()] += 1
                    break
    return hist

def check_witness():
    q = {a*a % 19 for a in range(1,19)}
    assert mask(q) == 199410
    assert q.isdisjoint({-a % 19 for a in q}) and len(q) == 9
    out = [mask(j for j in range(15) if (j-i)%19 in q) for i in range(15)]
    h = counts(out)
    assert h[5] and sum(h[6:]) == 0
    print("15-vertex witness, transitive subsets by size 0 through 15:",h)
    assert next((v for v in combinations(range(15),5)
                if sorted((out[i]&mask(v)).bit_count() for i in v)==list(range(5))),None)

def check_incidence():
    # Check the double counts independently on all 1,024 tournaments of order 5.
    E = list(combinations(range(5),2))
    for encoding in range(1<<len(E)):
        out = [0]*5
        for k,(i,j) in enumerate(E):
            if (encoding>>k)&1:
                i,j = j,i
            out[i] |= 1<<j
        inc = [31 ^ (1<<i) ^ out[i] for i in range(5)]
        def moment(rows,m,k):
            tot = 0
            for a in combinations(rows,m):
                common = 31
                for b in a:
                    common &= b
                tot += comb(common.bit_count(),k)
            return tot
        for j in (2,3):
            assert moment(out,3,j)==moment(inc,j,3)
        assert counts(out)[3]==sum(comb(row.bit_count(),2) for row in out)
    assert comb(15,3)-15*comb(7,2)==140
    assert 2*comb(15,2)==210 and (210-140)%4==2
    print("Double counts checked for every orientation at order 5.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization, so assertions are enabled.")
    check_witness()
    check_incidence()
