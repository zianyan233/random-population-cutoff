#!/usr/bin/env python3
"""Exact support audit of the paper's split/counter family.

Coordinates are integer occupancies of X, L, R, then each pair 0_j,1_j.
Winning tokens no longer influence the dynamics; they are dropped. Any
action with a branch putting a token in the absorbing loss state is removed:
such an action can never have all its successors in a winning arena. This
does not replace stochastic dynamics by worst-case dynamics. We compute
the greatest closed arena in which SOME path to the target exists from
every vertex, allowing stochastic cycles.
"""
from itertools import chain
from collections import defaultdict, deque

if not __debug__:
    raise SystemExit("Python assertions are required.")


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for tail in compositions(n - a, k - 1):
            yield (a,) + tail


def start(n, u):
    # Start maps i to any of L, R or the u zero bits.
    for left, right, *zeros in compositions(n, u + 2):
        yield (0, left, right) + tuple(chain.from_iterable((z, 0) for z in zeros))


def actions(y):
    stock, left, right, *bits = y
    u = len(bits) // 2
    assert not ((left or right) and stock)
    assert not any(a * b for a, b in zip(bits[::2], bits[1::2]))
    # The only winning state has no remaining live tokens.
    if not any(y):
        return
    if not stock:
        for retained in {left, right}:
            yield ((retained, 0, 0, *bits),)
    if not (stock or left or right or any(bits[::2])):
        yield ((0,) * len(y),)
    if left or right:
        return
    # Any incorrect present lower or target bit would lose.
    for j in range(u):
        if bits[2*j + 1] or any(bits[0:2*j:2]):
            continue
        moved = bits.copy()
        for b in range(j + 1):
            moved[2*b], moved[2*b+1] = moved[2*b+1], moved[2*b]
        yield tuple((0, a, stock - a, *moved) for a in range(stock + 1))


def solve(u):
    predicted = 2 ** (2 ** u) + u
    seeds = [set(start(n, u)) for n in range(1, predicted + 2)]
    todo = set.union(*seeds)
    graph = {}
    while todo:
        y = todo.pop()
        graph[y] = tuple(actions(y))
        for act in graph[y]:
            for z in act:
                if z not in graph:
                    todo.add(z)
    target = (0,) * (2*u + 3)
    arena = set(graph)
    rounds = 0
    while True:
        rounds += 1
        rev = defaultdict(set)
        for y in arena:
            for supp in graph[y]:
                if all(z in arena for z in supp):
                    for z in supp:
                        rev[z].add(y)
        reachable, queue = {target}, deque([target])
        while queue:
            z = queue.popleft()
            for y in rev[z] - reachable:
                reachable.add(y)
                queue.append(y)
        assert reachable <= arena
        if reachable == arena:
            break
        arena = reachable
    wins = [s <= arena for s in seeds]
    assert wins == [n < predicted for n in range(1, predicted + 2)]
    # Branch obstruction at the predicted cutoff: one copy of each bit,
    # the remaining tokens split evenly.
    half = (predicted - u) // 2
    y = (0, half, half) + (1, 0) * u
    assert y in seeds[predicted-1] - arena
    print(f"u={u}; states={2*u+6}; populations=1..{len(seeds)}; "
          f"histograms={len(graph)}; rounds={rounds}; first loss={wins.index(False)+1}")


if __name__ == "__main__":
    solve(1)
    solve(2)
