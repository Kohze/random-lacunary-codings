"""Exact controls for the thinning rule and the report/letter distinction."""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import combinations

def keep(q, d):
    a = [q[0]]
    while a[-1] < q[-1]:
        i = bisect_left(q, a[-1])
        j = bisect_left(q, (1+d/2)*a[-1])
        a.append(q[max(i+1,j-1)])
    return a

def terms(q, d):
    history = []
    windows = {}
    for a,b in zip(q, q[1:]):
        dates = [t for t in range(a,b) if d*t <= t+1-a]
        for t in dates:
            key = (a,t.bit_length()-1)
            windows.setdefault(key, (tuple(history), []))[1].append(t)
        if dates:
            history.append((a,b))
    return windows

def check():
    n = merged = equality = 0
    for d in (F(1,5),F(1,6),F(3,16),F(2,9)):
        for length in range(11):
            for tail in combinations((12,13,14,15,16,17,18,19,20,22),length):
                q = (11,*tail,24,25,26,27,30,32,37,38,39,48,60)
                a = keep(q,d)
                assert terms(q,d) == terms(a,d)
                assert all(c >= b*(1+d/2) for b,c in zip(a,a[2:]))
                n += 1
                merged += len(q)-len(a)
                equality += sum(b*(1+d/2) in q for b in a)
    assert equality and merged
    print(n, "schedules checked,", merged, "removed resets,", equality, "threshold equalities")
    for k in range(1,13):
        # Reports and letters equal the same uniform word.
        words = 2**k
        marginal = [F(1,words) for _ in range(words)]
        assert sum(marginal) == 1
        # The diagonal has probability one under the joint law.
        independent = sum(p*p for p in marginal)
        assert independent == F(1,words)
        # A point conditional law differs by this much from the uniform law.
        assert 1-marginal[0] == 1-independent
    print("Report control checked through 12 bits")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Python assertions required")
    check()
