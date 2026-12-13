"""Independent finite checks and a deterministic strict pigeonhole generator.

With no arguments, replay the four-line DAG and exhaust the two smallest
positive instances. With --dimacs m, write the formula with m holes to stdout.
The proof of the asymptotic lower bound lives entirely in Lean.
"""
import argparse
from itertools import product, permutations


def check(statement, what):
    if not statement:
        raise ValueError(what)


def shared():
    # A row is a forbidden partial assignment. The variable order is x,y,z,t.
    clauses = [(0, a, b, None) for a, b in product(range(2), repeat=2)]
    clauses += [(1, None, b, a) for a, b in product(range(2), repeat=2)]

    def fails(pattern, word):
        return int(all(a is None or a == bit for a, bit in zip(pattern, word)))

    words = list(product(range(2), repeat=4))
    check(all(any(fails(c, w) for c in clauses) for w in words), "model")
    learned = []
    for (scope, modulus, refs) in [
        ((0, None, None, None), 2, (0, 1, 2, 3)),
        ((None, None, None, 0), 3, (8, 4, 5)),
        ((None, None, None, 1), 6, (8, 6, 7)),
        ((None, None, None, None), 2, (9, 10)),
    ]:
        earlier = clauses + learned
        for w in words:
            if not fails(scope, w):
                continue
            check(sum(fails(earlier[j], w) for j in refs) % modulus == 1, (w, refs))
        learned.append(scope)
    print("PASS  8 strict clauses, 16 words, no model")
    print("PASS  shared node 8 used by nodes 9 and 10, root 11 uses both")
    print("PASS  4 learned clauses, branch moduli 3 and 6, total degree 2")


def bits(m):
    return (m + 1) * (2 * m + 1) + 2


def clauses(m):
    # Use the two dedicated pads for all unary/binary clauses. DIMACS
    # variables are numbered from 1. Skip the tautological diagonal tests
    # and the second copy of each symmetric pair.
    stride = 2 * m + 1
    n = bits(m)

    def edge(i, j):
        return i * stride + 1 + j

    def flag(i, h):
        return edge(i, m + 1 + h)

    for i in range(m + 1):
        for p, q in product((n - 1, 1 - n), (n, -n)):
            yield -edge(i, 0), p, q
            yield edge(i, m), p, q
        for h in range(m):
            yield edge(i, h), -edge(i, h + 1), flag(i, h)
            for j in range(i):
                for p in (n - 1, 1 - n):
                    yield -flag(i, h), -flag(j, h), p


def length(m):
    return (m + 1) * (8 + m + m * m)


def test_php(m):
    n = bits(m)
    formula = list(clauses(m))
    check(len(set(formula)) == len(formula) == length(m), "clause count")
    stride = 2 * m + 1

    def owner(v):
        return (v - 1) // stride if v <= n - 2 else 0

    def read(v, assignment):
        if v > n - 2:
            return False
        j = (v - 1) % stride
        h = assignment[owner(v)]
        return h < j if j <= m else h == j - m - 1

    tests = []
    for row in formula:
        check(len(set(map(abs, row))) == 3 and all(1 <= abs(x) <= n for x in row), row)
        support = sorted({owner(abs(x)) for x in row})
        for values in permutations(range(m), len(support)):
            env = dict(zip(support, values))
            check(any(read(abs(x), env) == (x > 0) for x in row), (env, row))
        tests.append((sum(1 << (abs(v) - 1) for v in row),
                      sum(1 << (-v - 1) for v in row if v < 0)))
    check(all(any(w & mask == bad for mask, bad in tests) for w in range(1 << n)), "model")
    print(f"PASS  {m} {'hole' if m == 1 else 'holes'}, {m+1} pigeons, {n} bits, {len(formula)} strict clauses, "
          f"{1 << n} words, no model, all local injections checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimacs", type=int, metavar="M")
    m = parser.parse_args().dimacs
    if m is None:
        shared()
        test_php(1)
        test_php(2)
    elif m < 1:
        parser.error("M must be positive")
    else:
        print("p cnf", bits(m), length(m))
        for row in clauses(m):
            print(*row, 0)
