"""Independent numerical and exact controls. Python standard library only.

The noisy-bit example uses analytic piecewise-linear integration in z and
composite midpoints in the multiplier. Its floating-point values are diagnostics.
The increasing-energy recurrence is checked with exact rational arithmetic.
"""
from fractions import Fraction as Q
from math import exp, floor, fsum, log, ceil

ell = log(2)

def cell_energies(x):
    # The half-period boundaries satisfy 2*x*exp(2+u) in Z.
    lo = 2*x*exp(2)
    ends = [0.0] + [log(i/lo) for i in range(floor(lo)+1,ceil(2*lo))] + [ell]
    cells = [(v-u, floor(lo*exp((u+v)/2)) % 2) for u,v in zip(ends,ends[1:])]
    # Each class has constant nonzero amplitude on the selected intervals.
    # For an indicator on [0,ell], the box convolution equals cumulative
    # length / ell on the rising half and remaining length / ell on the other.
    def norm(bit, target):
        total = fsum(d for d,label in cells if int(bit==label)==target)
        area = before = 0.0
        for width,label in cells:
            after = before + width*int(int(bit==label)==target)
            for a,b in ((before,after),(total-before,total-after)):
                area += width*(a*a+a*b+b*b)/(3*ell*ell)
            before = after
        return area*(1.5 if target else 0.5)**2
    low,high = (0.5*(norm(0,r)+norm(1,r)) for r in (0,1))
    if not (ell/24-1e-12 <= low <= ell/8+1e-12 and
            3*ell/8-1e-12 <= high <= 9*ell/8+1e-12):
        raise ArithmeticError((x,low,high))
    if abs(high-9*low)>1e-12:
        raise ArithmeticError('bit-flip symmetry')
    return low,high

def midpoints(n):
    values = [cell_energies(1+(i+0.5)/n) for i in range(n)]
    return [fsum(v[i] for v in values)/n for i in (0,1)]

def check_recurrence():
    for k in range(1,1001):
        # U=k on (0,1/k], U'=k+1 on (0,1/(k+1)].
        alive = Q(1,k+1)
        lost = Q(1,k)-alive
        if (alive*k + lost*k*(-k), alive+lost*k*k,
            alive*(k+1)**2-(alive+lost)*k*k) != (0,1,1):
            raise ArithmeticError(k)
    print('1000 exact steps with cross term 0, innovation square 1 and energy increase 1.')

def check_failures():
    # L is twice the indicator of a fair bit. Incoming f uses that same bit.
    bad = sum(Q(1,2)*(x*(2*x))**2 for x in (0,1))
    cap_bound = 2*sum(Q(1,2)*x*x for x in (0,1))
    good = sum(Q(1,4)*(x*(2*y))**2 for x in (0,1) for y in (0,1))
    if (bad,cap_bound,good) != (2,1,1):
        raise ArithmeticError('anticipative control')
    print('Anticipative input gives 2 against bound 1. Independent redraw gives 1.')
    # Same bin weights, opposite readout. The test asks if the log is below log(3/2).
    lower_bin = [(0,0),(1,1)]
    swapped = [(0,1),(1,0)]
    def read(points):
        return (sum(Q(1,2) for i,j in points if j==0),
                sum(Q(1,2) for i,j in points if j==0 and i==0))
    if read(lower_bin) != (Q(1,2),Q(1,2)) or read(swapped) != (Q(1,2),0):
        raise ArithmeticError('bin control')
    print('Equal bin masses 1/2. Joint test changes from 1/2 to 0 after swapping the labels.')

def check_chain():
    # Equal energies do not permit treating overlapping outputs as orthogonal.
    for n in (1,2,3,7,16):
        f = [Q(1,n) for _ in range(n)]
        assert sum(f)**2 == n*sum(v*v for v in f)
    # On a zero-probability report the new mass is zero while the old one is one.
    for p, change, new in [(Q(1,2),Q(1,3),Q(4,3)),(Q(1,2),-Q(1,3),Q(2,3)),(0,0,0)]:
        assert (change == new-1) == bool(p)
    # The test must reproduce the actual likelihood, even in a one-cell profile.
    assert Q(1)-1 != Q(3,2)-1
    for k in (1,20,100):
        assert sum(int(t==k) for t in range(k,k+101))==1
    print('Overlap, zero-bin exceptions, wrong-test and moving-spike controls passed.')

def check_transport():
    from itertools import product
    # One fiber. U, X, X' are independent uniform values on a finite grid.
    # A visible test can see U+X. A forbidden test can compare U+X to X.
    grid = range(5)
    triples = list(product(grid, repeat=3))
    for j in range(10):
        assert sum(u+x<=j for u,x,y in triples)==sum(u+y<=j for u,x,y in triples)
    true = Q(sum(u+x<=x for u,x,y in triples),len(triples))
    restarted = Q(sum(u+y<=x for u,x,y in triples),len(triples))
    assert true == Q(1,5) and restarted==Q(7,25)
    # Uniform continuum version. P(U + X' <= X) = integral_0^1 x^2/2 dx.
    assert Q(1,2) * Q(1,3)==Q(1,6)
    # Every restarted history discards only nonnegative past charges.
    for fees in product((-2,0,1,3),repeat=4):
        for m in range(5):
            for i in range(5-m):
                assert sum(max(0,a) for a in fees[m:m+i]) <= sum(max(0,a) for a in fees[:m+i])
    assert sum((-2,1)[1:]) > sum((-2,1))
    # Joint suffix vs. separate marginals. Equal fair-bit marginals can
    # hide the diagonal coupling. A forbidden prefix can also be singular.
    independent = {(i,j):Q(1,4) for i,j in product(range(2),repeat=2)}
    diagonal = {(i,j):Q(int(i==j),2) for i,j in product(range(2),repeat=2)}
    for axis,a in product(range(2),repeat=2):
        assert all(sum(v for k,v in D.items() if k[axis]==a)==Q(1,2)
                   for D in (independent,diagonal))
    assert independent[(0,1)] != diagonal[(0,1)]
    assert (0,0,1)[1:] == (1,0,1)[1:] and (0,0,1)[0] != (1,0,1)[0]
    print('Restart controls passed, forbidden grid test:',true,'versus',restarted)

def check_physical():
    from itertools import product
    from math import prod
    # Rational arithmetic in multiplicative coordinates. Consecutive resets
    # at dates 2 and 3 give a singleton first block.
    J = {2,3,5}
    for word in product((Q(1,2),Q(3,2)),repeat=6):
        x = (Q(1),)+word
        w = Q(5,7)
        for j in range(2,7):
            hidden = w*prod(x[k] for k in J if k<=j)
            visible = prod(x[k] for k in range(1,j+1) if k not in J)
            fresh = Q(1) if j in J else x[j]
            before = prod(x[k] for k in range(1,j) if k not in J)
            assert hidden*visible==w*prod(x[1:j+1])==hidden*before*fresh
    # If the earlier reset is made visible when restarting, it is counted twice.
    assert w*x[2]*x[3]*x[1]*x[2] != w*prod(x[1:4])
    # Interior formula must retain a raw zero even with a clipped visible path.
    assert hidden*before*0==0 and hidden*before>0
    ref = (Q(1,4),Q(3,4))
    for obs in (False,True):
        q = ref if obs else (Q(1),Q(0))
        for row in ((Q(1),Q(0)),(Q(0),Q(1))):
            L = tuple(p/r for p,r in zip(row,ref)) if obs else (1,1)
            law = tuple(a*l for a,l in zip(q,L))
            assert law==(row if obs else q)
            assert all(a>0 and l>0 for a,l,p in zip(q,L,law) if p>0)
    print('Physical controls passed for 64 words, consecutive resets and zero masses.')

if __name__=='__main__':
    check_physical()
    check_transport()
    check_recurrence()
    check_chain()
    check_failures()
    print('Noisy bit in Section 10. Multiplier subintervals, E||K*T_0||^2, E||K*T_1||^2')
    prev = None
    for n in (128,512,2048,8192):
        v = midpoints(n)
        print(n,*(format(x,'.11f') for x in v))
        if n==8192 and max(abs(a-b) for a,b in zip(prev,v))>1e-6:
            raise ArithmeticError('unresolved quadrature')
        prev = v
    print('All sampled points obey the two analytic intervals. No certified quadrature error is asserted.')
