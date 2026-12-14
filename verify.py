"""Finite consequences of the level and finite-state classification.

Words describe the cycles reached by the large successor transitions.
Input letters represent isomorphism types. The caller supplies their order.
No test below decides a comparison of infinite ultrafilters.
"""
from itertools import product
from math import lcm


def cycle_types(label, large_next, accessible):
    """Letters on the eventual cycles, ignoring their entry points.

    accessible contains all states reachable by arbitrary finite inputs,
    including choices outside the large transition. large_next is total there.
    """
    accessible = set(accessible)
    if not accessible or any(large_next[q] not in accessible for q in accessible):
        raise ValueError("expected a nonempty set closed under large transitions")
    out = set()
    for q in accessible:
        seen = {}
        word = []
        while q not in seen:
            seen[q] = len(word)
            word.append(label[q])
            q = large_next[q]
        out.add(necklace(tuple(word[seen[q]:])))
    return frozenset(out)


def necklace(w):
    """Canonical representative of a periodic tail with ordered letter codes."""
    if not w:
        raise ValueError("cycles are nonempty")
    for n in range(1, len(w) + 1):
        if len(w) % n == 0 and w == w[:n] * (len(w) // n):
            p = w[:n]
            return min(p[i:] + p[:i] for i in range(n))


def below(target, source, le):
    return all(any((v, u) in le for u in source) for v in target)


def embeds(targets, sources, le):
    """Does the product for targets completely embed into that for sources?"""
    if not sources or not targets:
        raise ValueError("empty products are outside the statement")
    return (all(any(below(v, u, le) for u in sources) for v in targets)
            and all(any(below(v, u, le) for v in targets) for u in sources))


def run_automaton(target, source, le):
    """Independent check by reachability of a productive closed walk.

    Every step advances the input. A match can also advance the output.
    Entry phases are free. Transitive closure uses one bitset per vertex.
    """
    m, n = len(source), len(target)
    reach = [1 << i for i in range(m*n)]
    productive = []
    for i, j in product(range(m), range(n)):
        a = i*n+j
        k = ((i+1) % m)*n
        reach[a] |= 1 << (k+j)
        if (target[j], source[i]) in le:
            b = k+(j+1) % n
            reach[a] |= 1 << b
            productive.append((a, b))
    for k in range(m*n):
        for i in range(m*n):
            if reach[i] >> k & 1:
                reach[i] |= reach[k]
    return any(reach[b] >> a & 1 for a, b in productive)


def same_tail(w, v):
    return any(all(w[(k+d) % len(w)] == v[k % len(v)]
                   for k in range(lcm(len(w), len(v)))) for d in range(len(w)))


def partial_orders(n):
    off = [(i, j) for i in range(n) for j in range(n) if i != j]
    for mask in range(1 << len(off)):
        le = {(i, i) for i in range(n)}
        le.update(t for k, t in enumerate(off) if mask >> k & 1)
        if any(i != j and (j, i) in le for i, j in le):
            continue
        if all((i, k) in le for i, j in le for jj, k in le if jj == j):
            yield le


def words(alphabet, max_len):
    return [w for n in range(1, max_len+1) for w in product(alphabet, repeat=n)]


def cover_by_components(targets, sources, le):
    """Try all nonempty sets of target factors per source using bit masks."""
    reached = {0}
    for u in sources:
        allowed = sum(1 << i for i, v in enumerate(targets) if run_automaton(v, u, le))
        next_reached = set()
        m = allowed
        while m:
            next_reached.update(x | m for x in reached)
            m = (m-1) & allowed
        reached = next_reached
    return ((1 << len(targets))-1) in reached


def check():
    if not __debug__:
        raise RuntimeError("use Python without -O")
    alphabet = range(3)
    orders = list(partial_orders(3))
    assert len(orders) == 19
    letter_words = words(alphabet, 3)
    matches = 0
    for le in orders:
        for v, u in product(letter_words, repeat=2):
            assert below(v, u, le) == run_automaton(v, u, le)
            matches += 1
    print("labeled three-element orders:", len(orders))
    print("comparisons with productive cycles:", matches)
    binary_words = words(range(2), 6)
    for v, u in product(binary_words, repeat=2):
        assert (necklace(v) == necklace(u)) == same_tail(v, u)
    print("comparisons with translated periodic tails:", len(binary_words)**2)
    diagonals = {(0, 0), (1, 1)}
    types = sorted({necklace(v) for v in words(range(2), 3)})
    families = [tuple(v for i, v in enumerate(types) if mask >> i & 1)
                for mask in range(1, 1 << len(types))]
    for a, b in product(families, repeat=2):
        assert embeds(a, b, diagonals) == cover_by_components(a, b, diagonals)
    print("product comparisons with exhaustive factor assignments:", len(families)**2)
    ab, aab, a = (0, 1), (0, 0, 1), (0,)
    assert below(ab, aab, diagonals) and below(aab, ab, diagonals)
    assert necklace(ab) != necklace(aab)
    # The singleton state 2 is reached by a possible finite exceptional digit.
    both = cycle_types([0, 1, 0], [1, 0, 2], [0, 1, 2])
    normal = cycle_types([0, 1, 0], [1, 0, 2], [0, 1])
    assert both == {a, ab} and normal == {ab}
    assert not embeds(normal, both, diagonals) and embeds(both, normal, diagonals)
    assert not embeds(both, {a}, diagonals)
    print("negative controls: distinct lags and both missing-component obstructions passed")


if __name__ == "__main__":
    check()
