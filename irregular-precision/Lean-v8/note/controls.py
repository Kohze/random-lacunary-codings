"""Exact finite checks for the supplement, independent of Lean. Python standard library."""
from fractions import Fraction as Q
from itertools import product

def calendar(starts, delta, n):
    assert starts[0] >= 1 and starts == sorted(set(starts)) and starts[-1] == n + 1
    previous, result = [], []
    for a,b in zip(starts, starts[1:]):
        end = b-1
        if b-a < delta*end:
            assert all(t+1-a < delta*t for t in range(a,b))
            continue
        windows = {}
        for t in range(a,b):
            if t+1-a >= delta*t:
                windows.setdefault(t.bit_length()-1, []).append(t)
        assert windows
        for epoch, valid in windows.items():
            T = 2**epoch
            w = int(delta*T)
            assert valid[0]-w+1 >= a
            assert all(k[1] <= valid[0]-w for k in previous)
            result.append((tuple(previous), a, tuple(valid)))
        previous.append((a,end))
    return result

def check_masks():
    # Small exact enumeration includes negative scale values and tied maxima.
    n, checked, agreements = 8, 0, 0
    for geometry in ([1,3,5,9],[1,2,6,9],[1,9],[1,2,3,4,5,6,7,8,9]):
        for previous, start, window in calendar(geometry,Q(1,5),n):
            for mask in product((0,1),repeat=n):
                prefix = [0]
                for j,bit in enumerate(mask,1):
                    prefix.append(prefix[-1]+bit*(3 if j%3 else -2))
                # All quantities are in common units of 1/4.
                scale = [2*j-5*(j%2) for j in range(n+1)]
                options = []
                for a,b in previous:
                    precision = 3*(b+1)
                    options.append([0]+[prefix[t]-prefix[a-1]-max(scale[t]-precision,0)
                                        for t in range(a,b+1)])
                terminal = [prefix[t]-prefix[start-1]-scale[t] for t in window]
                formula = sum(max(v) for v in options)+max(terminal)
                direct = max(sum(choice) for choice in product(*options,terminal))
                assert formula == direct
                checked += 1
                agreements += sum((formula > margin) == (direct > margin) for margin in (-4,0,4))
    assert agreements == 3*checked
    print(f"{checked} exact window/mask comparisons passed, {agreements} strict threshold comparisons.")

def check_example():
    # The two calendars share reset dates, masks and noise coefficients.
    # They differ only in precision. This checks the deterministic scores.
    total = [Q(0),Q(0)]
    rows = []
    for b in range(13):
        s = 2**b
        t = 2*s-1
        times = range(s,t+1)
        eligible = [j for j in times if 8*(j-s+1) >= j]
        terminal = max(Q(3,2)*(j-s+1)-j for j in eligible)
        assert terminal == 1-Q(s,2)
        low, high = [v+terminal for v in total]
        if b >= 1:
            assert low == Q(3,2)-Q(s,2)
        assert high >= Q(s,2)
        assert high >= Q(eligible[0],4)
        if b >= 3:
            assert low <= -Q(eligible[0],8)
        rows.append((s,eligible[0],t,low,high))
        for i,g in enumerate([Q(0),Q(3,4)]):
            gain = max([Q(0)]+[Q(3,2)*(j-s+1)-max(j-g*(t+1),0) for j in times])
            if i:
                assert gain >= s
            total[i] += gain
    print("Full mask, delta=1/8, I=3/2, chi=1")
    print("start,first_eligible,end,score_g0,score_g3j/4")
    for row in rows:
        print(",".join(map(str,row)))
    sparse = calendar(list(range(1,66)),Q(1,8),64)
    assert [a for _,a,_ in sparse] == list(range(1,9))
    print("With a reset at every date, exactly the first eight singleton blocks qualify.")
    print("Alternating discrepancies have bounded prefix sums, but unbounded even-date sums.")
    for n in range(1,101):
        assert abs(sum((-1)**j for j in range(1,2*n+1))) <= 1
        assert sum((-1)**j for j in range(2,2*n+1,2)) == n

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_masks()
    check_example()
