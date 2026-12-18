"""Exact checks of the residual coupling, including zero and disjoint masses."""
from fractions import Fraction as Q
from itertools import product

def laws(n):
    return [(Q(i,n),Q(j,n),Q(n-i-j,n)) for i in range(n+1) for j in range(n+1-i)]

def verify(p,q):
    same = [min(x,y) for x,y in zip(p,q)]
    d = 1-sum(same)
    ids=range(len(p))
    pair = [[(same[i] if i==j else 0)+
             ((p[i]-same[i])*(q[j]-same[j])/d if d else 0) for j in ids] for i in ids]
    assert all(x>=0 for row in pair for x in row)
    assert tuple(map(sum,pair))==p
    assert tuple(map(sum,zip(*pair)))==q
    assert sum(pair[i][j] for i,j in product(ids,repeat=2) if i!=j)==sum(abs(a-b) for a,b in zip(p,q))/2
    return d

if __name__ == "__main__":
    v=laws(10)
    gaps=[verify(p,q) for p,q in product(v,repeat=2)]
    assert min(gaps)==0 and max(gaps)==1 and gaps.count(Q(0))==len(v)
    print(f"{len(gaps)} exact ordered pairs checked with {gaps.count(Q(0))} equal and {gaps.count(Q(1))} disjoint.")
    p=(Q(1,2),Q(0),Q(0),Q(1,2))
    q=(Q(1,4),)*4
    assert p[0]+p[1]==q[0]+q[1] and p[0]+p[2]==q[0]+q[2]
    assert verify(p,q)==Q(1,2)
    print("Matching both separate bit marginals can still leave joint mismatch 1/2.")


    # Shared row tables for asymmetric channels, including structural zero entries.
    # Check full two-date joint distributions by exact enumeration.
    for a,b in product([Q(0),Q(1,3),Q(1)],repeat=2):
        W=((1-a,a),(1-b,b))
        off=(Q(3,4),Q(1,4))
        for mask in product([False,True],repeat=2):
            for lab in product(range(2),repeat=2):
                for cp in product(range(2),repeat=2):
                    mass={}
                    copied={}
                    for t in product(range(2),repeat=6):
                        u,v=t[:3],t[3:]
                        prob=Q(1)
                        y=[]
                        z=[]
                        for j,r in enumerate((u,v)):
                            prob*=W[0][r[0]]*W[1][r[1]]*off[r[2]]
                            y.append(r[lab[j]] if mask[j] else r[2])
                            z.append(r[cp[j]])
                            if mask[j] and lab[j]==cp[j]:
                                assert y[-1]==z[-1]
                        mass[tuple(y)]=mass.get(tuple(y),Q(0))+prob
                        copied[tuple(z)]=copied.get(tuple(z),Q(0))+prob
                    for i,j in product(range(2),repeat=2):
                        assert mass.get((i,j),0)==(W[lab[0]] if mask[0] else off)[i]*(W[lab[1]] if mask[1] else off)[j]
                        assert copied.get((i,j),0)==W[cp[0]][i]*W[cp[1]][j]
    print("576 two-date table experiments passed, covering all four masks, mismatches and channel zeros.")


    # Check plateau, empty-piece, partially observed, and unmatched-rank cases.
    # For small levels d_l is the exact ceiling, using integer 20th powers.
    def address_test(mask):
        def N(t):
            return sum(mask[:t])
        addr={}
        for l in range(4):
            d=next(k for k in range(1,2**l+1) if k**20>=2**(17*l))
            for k in range((2**l)//d):
                start=2**l+k*d
                stop=start+d
                ranks=[N(j-1) for j in range(start+1,stop+1) if mask[j-1]]
                assert ranks==list(range(N(start),N(stop)))
                for r in ranks:
                    assert r not in addr
                    addr[r]=(l,k,r-N(start))
        def g(r): return addr.get(r,(-1,0,2*r))
        slots=[g(N(j-1)) if j and mask[j-1] else (-1,0,2*j+1) for j in range(17)]
        assert len(set(slots))==len(slots)
        assert len({g(r) for r in range(17)})==17
    for mask in product((0,1),repeat=16):
        address_test(mask)
    print("65536 observation masks checked for disjoint ranks and distinct score and Gaussian indices.")

    # A negative control for the tempting all-block version of Section 15.
    a,b,c,d,y = map(Q, ("2.498","2.499","2.009","2.010","2.005"))
    assert 2 < a < b < Q(5,2) < a*c/y < b*d/y < 3
    assert 2 < c < d == 2+Q(1,100) and 2 < y < d
    print("Early-block counterexample checked on the full open rectangle by rational endpoint bounds.")

    # Offsets are measured from the rounded terminal, never the original one.
    # Exercise signed coordinates and both orders of mesh size.
    tests = 0
    for dt,du,ht,hu in product((Q(i,13) for i in range(-9,10)),
            (Q(i,17) for i in range(-11,12)),(Q(1,2**i) for i in range(5)),
            (Q(1,2**i) for i in range(5))):
        center = (dt//ht)*ht
        earlier = center + ((du-center)//hu)*hu
        assert 0 <= dt-center < ht and 0 <= du-earlier < hu
        assert abs(du-center) <= abs(du-dt)+ht
        tests += 1
    print(tests,"exact signed pairs of mesh roundings checked.")
