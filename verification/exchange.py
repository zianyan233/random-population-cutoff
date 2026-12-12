#!/usr/bin/env python3
"""Exact contact/involution checks; no sampling or floating point.

Test all start configurations and all trajectories, even those having mass
zero, for several small, state- and histogram-dependent kernels. An integer
weight with a fixed denominator encodes each trajectory's exact probability.
The kernels need not be uniform for the exchange estimate.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod, comb

if not __debug__:
    raise SystemExit("Python assertions are required.")


def audit(n, s, horizon):
    labels = range(n)
    states = tuple(product(range(s), repeat=n))
    occupancy = {row: tuple(row.count(a) for a in row) for row in states}

    def weight(path):
        def factor(i, t):
            a, b = path[i][t], path[i + 1][t]
            fav = (i + a + occupancy[path[i]][t]) % s
            if (i + occupancy[path[i]][t]) % 3 == 0:
                return 2*s if b == fav else 0
            return s + 1 if b == fav else 1
        return prod(factor(i, t) for t in labels for i in range(horizon))

    def tau(path, t, B):
        return next((i for i, row in enumerate(path) if occupancy[row][t] >= B), horizon)

    def charge(path, t, u, B):
        i = max(0, tau(path, t, B) - 1)
        return occupancy[path[i]][u] < B

    def swap_after(path, t, u):
        i = next((j for j, row in enumerate(path) if row[t] == row[u]), horizon)
        def swapped(row):
            z = list(row)
            z[t], z[u] = z[u], z[t]
            return tuple(z)
        return path[:i+1] + tuple(map(swapped, path[i+1:]))

    total = defaultdict(int)
    masses = defaultdict(int)
    weights = {p: weight(p) for p in product(states, repeat=horizon+1)}
    checks = charged = for_real = 0
    for p, w in weights.items():
        total[p[0]] += w
        for t, u in product(labels, repeat=2):
            flip = swap_after(p, t, u)
            assert swap_after(flip, t, u) == p and weights[flip] == w
            for B in range(1, n+2):
                checks += 1
                z = tau(p, t, B)
                if not any(row[t] == row[u] for row in p[:z]):
                    continue
                charged += 1
                masses[p[0], t, B] += w
                if not charge(p, t, u, B):
                    for_real += 1
                    assert charge(flip, t, u, B)
    assert set(total.values()) == {(2*s) ** (n*horizon)}
    max_ratio = Fraction(0, 1)
    for (start, t, B), hits in masses.items():
        assert hits <= 2*s*B*total[start]
        max_ratio = max(max_ratio, Fraction(hits, 2*s*B*total[start]))
    print(f"tokens={n}; sites={s}; horizon={horizon}; all paths={len(weights)}; "
          f"checks={checks}; charged={charged}; requiring swap={for_real}; "
          f"largest ratio to 2sB={max_ratio}")


def long_run(n, B):
    """Infinite-time check with two sites, from a lone tagged token.

    Before t reaches size B, its minority site has a=4/5 retention,
    and a bulk token moves in with b=1/n. A fixed other label u starts
    in the bulk. Until contact, a state k counts tokens other than t,u
    currently with t. We stop on hitting B, even on a step that would
    also bring u. All rows are strictly substochastic: absorption has
    a positive one-step probability. Symmetry gives E|met|=1+(n-1)P_0.
    """
    assert n > 4*B
    a, b = Fraction(4, 5), Fraction(1, n)
    indices = range(B-1)
    M = [[Fraction(0)]*B for _ in indices]

    def law(m, p):
        yield from (comb(m, j) * p**j * (1-p)**(m-j) for j in range(m+1))

    for k in indices:
        norm = Fraction(0)
        for same, ps in enumerate(law(k, a)):
            for new, pn in enumerate(law(n-2-k, b)):
                total = same + new
                for t, pt in enumerate(law(1, a)):
                    for u, pu in enumerate(law(1, b)):
                        wt = ps * pn * pt * pu
                        norm += wt
                        j = total if t else n-2-total
                        together = t == u
                        if 1+j+together < B:
                            M[k][-1 if together else j] += wt
        assert norm == 1 and 0 <= sum(M[k]) < 1

    coeff = [[int(i == j)-M[i][j] for j in indices] + [M[i][-1]] for i in indices]
    for i in indices:
        pivot = coeff[i][i]
        assert pivot > 0
        coeff[i] = [x / pivot for x in coeff[i]]
        for j in indices:
            if j != i:
                coeff[j] = [x - coeff[j][i]*y for x, y in zip(coeff[j], coeff[i])]
    P = [r[-1] for r in coeff]
    for i in indices:
        assert 0 <= P[i] <= 1
        assert P[i] == M[i][-1] + sum(M[i][j]*P[j] for j in indices)
    contact = 1 + (n-1)*P[0]
    assert 1 < contact <= 4*B < n
    print(f"Infinite-horizon exact: n={n}, B={B}; "
          f"{int(contact)} < E|met| < {int(contact)+1}; bound={4*B} < n")
    assert int(contact) < contact < int(contact)+1


if __name__ == "__main__":
    for case in [(2, 2, 0), (4, 2, 2), (3, 2, 3), (2, 3, 3), (5, 2, 1)]:
        audit(*case)
    for n, B in [(24, 3), (64, 5), (128, 7)]:
        long_run(n, B)
