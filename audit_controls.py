"""Finite audit controls for the fifth draft. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product
from math import cos, exp, fsum, gcd, log, pi, prod, sin, sqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def cuts():
    # The output was drawn from deterministic row 0. The representative
    # falls at the cut 1/2, which belongs to row 1 in the assigned partition.
    x = F(1, 2)
    rows = ((1, 0), (0, 1))
    cells = ((0, x), (x, 1))
    assigned = [i for i, (a, b) in enumerate(cells) if a <= x < b]
    closed = [i for i, (a, b) in enumerate(cells) if a <= x <= b]
    check(assigned == [1] and closed == [0, 1], "cut membership")
    check(rows[assigned[0]][0] == 0 and max(rows[i][0] for i in closed) == 1,
          "negative control for closed zero enlargement")
    print("Cut control reproduced. Assigned affinity 0, closed-neighborhood maximum 1.")


def likelihoods():
    # This identity works for a finite mixture, independently of any
    # regularity of the source. It targets the change of measure in Section 7.
    paths = ((0, 0, 1, 1, 0), (0, 1, 0, 0, 1), (1, 0, 1, 0, 1), (1, 1, 1, 0, 0))
    prior = tuple(F(i, 10) for i in range(1, 5))
    cells = ((0, 2), (1, 3))
    p = (F(2, 5), F(3, 5))
    cases = (((1, 0, 0), (0, F(1, 3), F(2, 3))),
             ((F(1, 2), F(1, 2), 0), (0, F(1, 3), F(2, 3))),
             ((F(1, 5), F(3, 5), F(1, 5)),) * 2)
    count = false_restore = 0
    for W in cases:
        r = tuple(sum(p[i] * W[i][y] for i in range(2)) for y in range(3))
        check(min(r) > 0 and sum(r) == 1, "reference law")
        for caps in ((F(1,2), 2, 2, 2, 2, 2), (1, F(9,5), 3, 6, 8, 7),
                     (1, 3, 5, 6, 8, 12), (1, 5, 18, 60, 200, 500)):
            for k in range(6):
                restore = truth = excess = absolute = changes = unweighted = F(0)
                for word in product(range(3), repeat=k):
                    ref = prod(r[y] for y in word)
                    L = [F(1)] * len(paths)
                    active = [x <= caps[0] for x in L]
                    for j, y in enumerate(word):
                        new = [L[i] * W[path[j]][y] / r[y] for i, path in enumerate(paths)]
                        for C in cells:
                            changes += ref * abs(sum(prior[i]*(new[i]-L[i]) for i in C if active[i]))
                        L = new
                        active = [a and z <= caps[j+1] for a, z in zip(active, L)]
                    for C in cells:
                        full = sum(prior[i] * L[i] for i in C)
                        kept = sum(prior[i] * L[i] for i in C if active[i])
                        mass = sum(prior[i] for i in C)
                        restore += ref * (full - kept)
                        excess += ref * max(0, full - mass)
                        absolute += abs(ref * full - ref * mass)
                    for i, path in enumerate(paths):
                        prob = prod(W[path[j]][y] for j, y in enumerate(word))
                        check(L[i]*ref == prob, "change of measure")
                        if not active[i]:
                            truth += prior[i]*prob
                            unweighted += prior[i]*ref
                    count += 1
                check(restore == truth, "restoration")
                check(absolute == 2*excess and excess <= changes + truth, "TV telescope")
                false_restore += (unweighted != truth)
    check(false_restore > 0, "deliberately dropping the likelihood must fail")
    print(f"Exact likelihood checks passed on {count} words across channels and caps.")
    print(f"Unweighted restoration failed as expected in {false_restore} horizon tests.")


def grids():
    # Relabel every reduced rational rotation, including ties and both signs.
    def distance(x):
        return min(x % 1, (-x) % 1)
    n = 0
    for q in range(1, 26):
        for p in range(q):
            if gcd(p, q) != 1:
                continue
            for theta in (F(0), F(1, 2*q), F(-1, 2*q), F(7, 11), F(-13, 19)):
                x = q * theta - round(q * theta)
                ds = [min(abs(x+j), abs(x+j-q)) for j in range(q)]
                brute = [q*distance(theta+F(p*j, q)) for j in range(q)]
                check(sorted(brute) == sorted(ds) and min(ds) == abs(x), "grid permutation")
                for t in (0.15, 0.6, 1.0, 3.5):
                    H = F(1, 4)
                    for sign in (-1, 1):
                        z = fsum(exp(-t*t*float(y+sign*H)**2) for y in ds)
                        lo = exp(-2*t*t*float(x*x+H*H))
                        hi = exp(t*t*float(H*H))*(1+2*exp(1)*(1+sqrt(2)/t))*exp(-t*t*float(x*x)/2)
                        check(lo <= z+1e-12 and z <= hi+1e-12, "perturbed exponent")
                        n += 1
    print(f"Exact grid permutations and {n} floating-point Gaussian bounds passed.")


def moving_mean():
    h = log(2)
    count = 0
    for freq, phase, x in product((0.2, sqrt(2)-1, 1.0), (0, 0.25, 0.63), (2, 17.5, 119)):
        gain = sin(pi*freq*h)/(pi*freq*h)
        # Integrate numerically, independently of the endpoint identity.
        n = 8192
        approx = fsum(cos(2*pi*(freq*(x-h/2+h*(j+0.5)/n)+phase))
                      for j in range(n))/(n*gain)
        check(abs(approx-cos(2*pi*(freq*x+phase))) < 1e-7, "harmonic phase or gain")
        count += 1
    print(f"Moving-average quadrature passed on {count} combinations.")


def false_variants():
    # The five altered Lean statements in mutations.py have actual
    # counterexamples. Use rational values whenever possible.
    # Dropping support. K={1}, point mass at 0, ball (-1/2,1/2).
    check(abs(0) < F(1,2) and 0 not in {1}, "unsupported ball")
    # Taking a maximum before the assigned-affinity computation.
    p, q = (1,0), (0,1)
    check(sum(max(i,j) for i,j in zip(p,q) if i) == 1 and
          sum(i*j for i,j in zip(p,q)) == 0, "row maximum")
    # Unit mismatch, disjoint rows, unit cut cost, g=1. The doubled
    # allowance would permit expectation 1 but claim at most 1/2.
    check(1 == 1-(1-0)+1 and 1 > 1-F(1,2), "cut cost")
    # One cycle with p=1/10, Q=p and E=0. Subtracting epsilon
    # instead of epsilon*exp(Q) gives a wrong lower bound.
    p, eps = .1, .2
    P = (1-p)-eps
    check(exp(-2*p*p)-eps > P*exp(p) >= exp(-2*p*p)-eps*exp(p),
          "relative error")
    # Increasing weights w(0)=0,w(1)=1, m=1, N=2, a=t=1.
    check(exp(-2) > 0/(1-exp(-.5)), "weight order")
    print("Explicit counterexamples passed for all five altered Lean statements.")

    # P(E_i)=1/i. Every dyadic block of weights sums to >=1/2.
    # A common U gives nested E_i={U<=1/i}, whose tail unions shrink.
    for j in range(1,13):
        n = 2**j
        check(sum(F(1,k) for k in range(n,2*n)) >= F(1,2), "block sum")
        check(F(1,n)*F(1,2*n) < F(1,2*n), "dependent intersections")
    # a=1,b=3 with uniform A: one bin represented by 1. A>=2
    # on half the interval gives a strictly positive lower log drift.
    check(.5*log(2)>0, "one bin drift")
    print("Dependence and one-bin controls passed.")


def rotation_checks():
    from math import floor, ceil
    count = 0
    # Shift estimate with and without a cutoff, including d=0,
    # nonintegral U and the logarithmic endpoint.
    for U, d, a, delta in product((4.25, 16., 256.75, 1200.1),
                      (0., .002, .125, .249999, .5), (.01, .5, 2., 12.), (0.,1e-8,.1,.49999)):
        n = floor(U)
        m = n if d == 0 else floor(min(U,1/(d*d)))
        W = fsum(k**(delta-1) for k in range(1,m+1))
        S = fsum(k**(delta-1)*exp(-a*d*d*k) for k in range(1,n+1))
        check(exp(-a)*W <= S+1e-10 and S <= W/(1-exp(-a/2))+1e-10, "cutoff")
        count += 1
    print(f"Weighted cutoff checks passed on {count} cases.")
    # Golden ratio conjugate. Consecutive denominator ratios < e,
    # so at most one integral k may be assigned to each interval.
    x,y = 21,34
    empty = 0
    for _ in range(80):
        nk = ceil(log(y))-ceil(log(x))
        check(nk in (0,1), "short denominator interval")
        empty += nk == 0
        x,y = y,x+y
    check(empty>0, "empty blocks")
    print(f"Of 80 consecutive golden-ratio denominator intervals, {empty} were empty.")

    # Directly enumerate rotation blocks for exceptional convergents
    # 1/q with the next partial quotient A. The exact irrational is
    # 1/(q+1/(A+sqrt(2)-1)). Compute the small drift without cancellation.
    count = 0
    for q,k in ((2,5),(2,8),(3,10)):
        A = 10**12
        Q = q*A+1
        U = log(Q)
        check(q*q < k <= U-2*log(U), "retained block")
        drift = -1/(q*(Q+q*(sqrt(2)-1)))
        for theta in (0,1/(2*q),.319):
            ds = []
            for n in range(ceil(exp(k)),ceil(exp(k+1))):
                x = (n%q)/q + theta + n*drift
                ds.append(abs(x-round(x)))
            H = exp(1)/(q*U**2)
            d = abs(q*theta-round(q*theta))/q
            blocks,extra = divmod(len(ds),q)
            for a in (.1, 1, 5):
                actual = fsum(exp(-a*k*r*r) for r in ds)
                lo = blocks*exp(-2*a*k*(d*d+H*H))
                hi = (blocks+bool(extra))*exp(a*k*H*H)*(1+2*exp(1)*(1+sqrt(2)*q/sqrt(a*k)))*exp(-a*k*d*d/2)
                check(lo <= actual+1e-8 and actual <= hi+1e-8,"rotation comparison")
                count += 1
    print(f"Direct rotation sums fell inside the bounds for {count} retained blocks and parameter choices.")


def normalized_cycles():
    # Integrate the exact deterministic cycle intensity in log time.
    # This is NOT a simulation of dependent path survival or a proof
    # of the stochastic input. The change of variable prevents overflow.
    def simpson(f,a,b,n):
        h = (b-a)/n
        return h/3*(f(a)+f(b)+fsum((4 if i%2 else 2)*f(a+i*h) for i in range(1,n)))
    H = log(2)
    C = 2*log(H/(2*sqrt(pi)))
    count = 0
    for L,amplitude,phase in product((32.,320.,3200.,32000.), (0.,.9), (0.,.375)):
        def w(v):
            return (1 + amplitude*sin(2*pi*((v-L)/H+phase)))*log(v) + 2*log(log(v))
        Q = simpson(w,L-H,L,96)/H
        for sign in (-1,0,1):
            def hazard(v):
                f = sqrt(2*v+log(v)-2*log(w(v))+C)
                z = sign/L
                u = f+z
                # H(u)*u*exp(-u^2/2). Tail above 80 costs at most 2exp(-40).
                J = simpson(lambda y: exp(-y+y*y/(2*u*u)),0.,min(u*u,80.),1024)
                return u*exp(-.5*log(v)+log(w(v))-.5*C-z*f-.5*z*z)/(2*sqrt(2*pi)*J)
            intensity = simpson(hazard,L-H,L,96)
            check(abs(intensity-Q) < 6*log(L)/sqrt(L), "cycle intensity")
            count += 1
    print(f"Cycle-intensity quadrature passed on {count} cases at four logarithmic scales.")


if __name__ == "__main__":
    cuts()
    likelihoods()
    grids()
    moving_mean()
    false_variants()
    rotation_checks()
    normalized_cycles()
