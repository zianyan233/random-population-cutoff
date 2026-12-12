"""Two independent finite checks of the capacity-word bridge.

All nonempty binary transition supports, all free/light/absent masks, all
initial and final supports. Labelled paths are counted, not sampled.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

# Two physical sites and a third, fresh terminal site.
S = (0, 1)
Z = 2
MASKS = tuple(product((0, 1, 2), repeat=2))  # absent, light, unrestricted
MOVES = tuple(product((1, 2, 3), repeat=2))  # nonempty target bitsets


def check_size(counts, shape, h):
    return all(shape[i] == 2 or counts[i] <= shape[i]*h for i in S)


def split(r, m):
    # Number going to site 0 and number of ways to choose their labels.
    if r == 1:
        return [(m, 1)]
    if r == 2:
        return [(0, 1)]
    return [(i, comb(m, i)) for i in range(m+1)]


def counted(start, shape, a, shape2, b, end, h):
    """No matrices: use binomial counts for each possible middle load."""
    if not check_size(start, shape, h):
        return 0
    n = sum(start)
    good = tuple((row & end).bit_count() for row in b)
    total = 0
    for i, p in split(a[0], start[0]):
        for j, q in split(a[1], start[1]):
            k = i+j
            if check_size((k, n-k), shape2, h):
                total += p*q*good[0]**k*good[1]**(n-k)
    return total


def diag(shape):
    return ((shape[0], 0, 0), (0, shape[1], 0), (0, 0, 0))


def motion(a):
    return tuple((2*int(bool(row & 1)), 2*int(bool(row & 2)), 0)
                 for row in a) + ((0, 0, 0),)


def terminal(mask):
    return tuple((0, 0, 2*int(bool(mask & (1 << i)))) for i in S) + ((0, 0, 0),)


@lru_cache(None)
def next_states(labels, matrix, h):
    """Branch on actual ordered token destinations, testing edge loads."""
    choices = [tuple(v for v, cap in enumerate(matrix[u]) if cap) for u in labels]
    out = []
    for y in product(*choices):
        load = Counter(zip(labels, y))
        if all(matrix[u][v] == 2 or c <= h*matrix[u][v] for (u, v), c in load.items()):
            out.append(y)
    return tuple(out)


@lru_cache(None)
def run(labels, word, h):
    if not word:
        return int(all(v == Z for v in labels))
    return sum(run(y, word[1:], h) for y in next_states(labels, word[0], h))


def compare():
    cells = nonempty = compressed = 0
    # Reuse suffixes; at most 4 anonymous labels at a time.
    for b, end in product(MOVES, range(4)):
        run.cache_clear()
        for c, left, a, middle in product(range(4), MASKS, MOVES, MASKS):
            base = tuple((c >> i) & 1 for i in S)
            word = (diag(left), motion(a), diag(middle), motion(b), terminal(end))
            both = []
            for h in (1, 2):
                counts = tuple(h*k for k in base)
                labels = (0,)*counts[0] + (1,)*counts[1]
                actual = run(labels, word, h)
                assert actual == counted(counts, left, a, middle, b, end, h)
                cells += 1
                nonempty += actual > 0
                both.append(actual)
            # Two tokens per origin at light-capacity two compress to
            # one per origin at light-capacity one, on the SAME word.
            if both[1]:
                assert both[0]
                compressed += 1
    assert cells == 2*4*4*9**4
    print(f"matched labelled counts={cells}, positive={nonempty}, compression tests={compressed}")


def rerouting():
    """Two sources, two light layers, one common intermediate site.

    A path is encoded by its first and second light sites. Every pair of
    light choices is possible via the shared intermediate site. Picking
    just one of the two original paths of each source never works.
    """
    first = ((0, 0), (1, 1))
    second = ((0, 1), (1, 0))
    def fits(paths, h):
        return all(max(Counter(col).values()) <= h for col in zip(*paths))
    assert fits(first + second, 2)
    pairs = list(product(first, second))
    assert len(pairs) == 4 and not any(fits(p, 1) for p in pairs)
    # Recombine after the common site. The overall loads are unchanged.
    rerouted = ((0, 0), (1, 1))
    assert all(sorted(x) == sorted(y) for x, y in zip(zip(*second), zip(*rerouted)))
    assert fits((first[0], rerouted[1]), 1)
    print("0/4 direct subchoices work; unit-capacity transfer after rerouting: PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    compare()
    rerouting()

