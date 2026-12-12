"""Read-only audit of projected Bellman semantics, no sampling.

Two states, every unordered pair of nonempty transition relations, one old named
label, three anonymous labels in parent. Child keeps one new name and one
anonymous label. Full observer sees all four labels, and can optimize even
using the extra bit, unlike the child observer. Exact finite DP compares
the two information structures for arbitrary (incl non-downward) goal/safety.
"""
from itertools import product, combinations_with_replacement
from fractions import Fraction
from functools import lru_cache
from collections import Counter

sites = ((0,), (1,), (0, 1))
relations = tuple(product(sites,repeat=2))
small = tuple(product(range(2), repeat=3))
large = tuple(product(range(2), repeat=4))
def project(x):
    return x[0], x[2], x[1]

@lru_cache(None)
def moves(r,x):
    return tuple(product(*(r[s] for s in x)))

def bell(a, worlds, last, goal, safe):
    now={}
    for x in worlds:
        if goal(x): v=Fraction(1)
        elif last is None or not safe(x): v=Fraction(0)
        else: v=max(sum(last[y] for y in moves(r,x))/len(moves(r,x)) for r in a)
        now[x]=v
    return now

def run():
    counts=probes=0
    for x,r in product(large,relations):
        hist=Counter(project(y) for y in moves(r,x))
        assert set(hist)==set(moves(r,project(x)))
        assert set(hist.values())=={len(r[x[3]])}
    for a in combinations_with_replacement(relations,2):
        for goalCode, safeCode in product((0,1,51,85,86,109,127,159,222,254,255),
                                         (0,1,15,77,128,195,254,255)):
            def code(x): return x[0]*4+x[1]*2+x[2]
            def goal(x): return (goalCode >> code(x))&1
            def safe(x): return (safeCode >> code(x))&1
            v=w=None
            for _ in range(5):
                v=bell(a,small,v,goal,safe)
                w=bell(a,large,w,lambda x:goal(project(x)),lambda x:safe(project(x)))
                for x in large:
                    assert w[x]==v[project(x)]
                    counts+=1
                    probes+=0<w[x]<1
    print(f"case-by-state exact comparison: {counts}, strictly fractional: {probes}")
    assert counts==45*11*8*5*16
    assert probes>0

if __name__=="__main__":
    if not __debug__: raise SystemExit("assertions disabled")
    run()
