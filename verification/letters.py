#!/usr/bin/env python3
"""Check the simultaneous heavy-coverage/exceptional-token prescription.

All successor counts have exact integer multiplicities, not just a support
bit. The first loop evaluates a large actual population. The second then
checks EVERY legal successor after replacing light capacities by 1, with
arbitrary partial heavy populations up to 2 in this finite regression.
"""
from collections import Counter
from itertools import product
from fractions import Fraction
from math import comb, prod

if not __debug__:
    raise SystemExit("Python assertions are required.")


def successors(n, supp):
    if supp == (0, 1):
        return tuple((k, comb(n, k)) for k in range(n + 1))
    return ((n if supp == (0,) else 0, 1),)


def weights(x, r):
    w = Counter()
    for local in product(*(successors(n, a) for n, a in zip(x, r))):
        z = sum(i for i, _ in local)
        w[(z, sum(x)-z)] += prod(m for _, m in local)
    assert sum(w.values()) == prod(len(a)**n for n, a in zip(x, r))
    return w


def run():
    checks = closed = masses = 0
    minimum = Fraction(1)
    for r in product(((0,), (1,), (0, 1)), repeat=2):
        for B in (1, 2, 3, 5):
            H = 4*B
            for x in product((0, 1, H-1, H, H+1), repeat=2):
                D = {i for i in range(2) if x[i] >= H}
                L = {i for i in range(2) if 0 < x[i] < H}
                moved = set().union(*(r[i] for i in D))
                w = weights(x, r)
                masses += sum(w.values())
                allowed = set()
                for out in product(*((None,) + r[i] for i in sorted(L))):
                    y = tuple(0 if i in moved else out.count(i) for i in range(2))
                    allowed.add(y)
                    need = tuple(B if i in moved else y[i] for i in range(2))
                    mass = sum(c for z, c in w.items() if all(t <= v for t, v in zip(need,z)))
                    prob = Fraction(mass, sum(w.values()))
                    assert prob >= Fraction(1, 2**(len(moved)+len(L)))
                    minimum = min(prob, minimum)
                    checks += 1
                for actual in product(*(range(3 if i in D else 2 if i in L else 1)
                                        for i in range(2))):
                    for z in weights(actual, r):
                        y = tuple(0 if i in moved else z[i] for i in range(2))
                        assert y in allowed
                        closed += 1
    print(f"prescriptions={checks}; off-path closures={closed}; "
          f"raw outcome multiplicities={masses}; smallest anonymous mass={minimum}")


if __name__ == "__main__":
    run()
