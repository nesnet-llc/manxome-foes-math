"""Exhaustive illustration of Net.Tests with two bits, one check and one hole."""
import argparse
from itertools import product

NAMES = "z0 z1 e0 e1 a0 b0 a1 b1 p q r s".split()


def circuit():
    # Each a is an empty OR. Each b is the corresponding one-element OR.
    # p,q,r,s carry parities for {}, {0}, {1}, {0,1}, respectively.
    yield ["a0"], lambda a: not a
    yield ["a1"], lambda a: not a
    for i in "01":
        yield ["b"+i, "e"+i, "a"+i], lambda b, e, a: b == (e or a)
        yield ["b"+i, "z"+i], lambda b, z: b == z
    yield ["p"], lambda p: not p
    yield ["q", "z0", "p"], lambda q, z, p: q == (z ^ p)
    yield ["r", "z1", "p"], lambda r, z, p: r == (z ^ p)
    yield ["s", "z0", "r"], lambda s, z, r: s == (z ^ r)
    yield ["s"], lambda s: not s
    yield ["e0", "e1"], lambda a, b: not (a and b)


def compile_tests():
    clauses = set()
    for ports, valid in circuit():
        names = (ports + [v for v in NAMES if v not in ports])[:3]
        for bits in product((0, 1), repeat=3):
            if not valid(*bits[:len(ports)]):
                literals = [(1 - 2*b) * (NAMES.index(v) + 1) for v, b in zip(names, bits)]
                assert len(set(map(abs, literals))) == 3
                clauses.add(tuple(sorted(literals, key=abs)))
    return sorted(clauses)


def audit(clauses):
    models = []
    for word in product((0, 1), repeat=len(NAMES)):
        w = dict(zip(NAMES, word))
        tests = all(rule(*(w[a] for a in ports)) for ports, rule in circuit())
        cnf = all(any(word[abs(lit)-1] == (lit > 0) for lit in c) for c in clauses)
        semantic = (w["b0"] == w["e0"] == w["z0"] and
                    w["b1"] == w["e1"] == w["z1"] and
                    w["a0"] == w["a1"] == w["p"] == w["s"] == 0 and
                    w["q"] == w["z0"] and w["r"] == w["z1"] and
                    w["s"] == (w["z0"] ^ w["z1"]) and not (w["e0"] and w["e1"]))
        assert tests == cnf == semantic
        if cnf:
            models.append(word)
    assert models == [(0,)*len(NAMES)]
    print("Physical order:", *NAMES)
    print(len(NAMES), "variables,", len(clauses), "distinct strict clauses")
    print("Checked", 2**len(NAMES), "assignments against gates and semantics")
    print("Unique model:", "".join(map(str, models[0])))
    print("Shared  Hole label  Edges  Failed tests (zero-based)")
    for z, x in product((0, 1), repeat=2):
        i, j = int(z and x == 0), int(z and x == 1)
        w = dict(zip(NAMES, [z, z, i, j, 0, i, 0, j, 0, z, z, 0]))
        bad = [k for k, (ports, fn) in enumerate(circuit()) if not fn(*(w[a] for a in ports))]
        assert bad == ([] if z == 0 else [3 + 2*(1-x)])
        print(f"{z}{z}      {x}           {i}{j}     {bad}")
    print("The example illustrates the encoding only. It lacks the required expansion.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimacs", action="store_true")
    options = parser.parse_args()
    formula = compile_tests()
    if options.dimacs:
        print("p cnf", len(NAMES), len(formula))
        for clause in formula:
            print(*clause, 0)
    else:
        audit(formula)
