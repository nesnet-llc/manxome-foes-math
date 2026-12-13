"""Check the degree-one identity and obstruction at degree zero on all 16 words."""

EDGES = ((0, 1), (0, 2), (3, 7), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15))
CLAUSES = (
    (2, 3, 4), (1, 3, 4), (-1, -2, 4),
    (2, -3, 4), (-2, -3, 4), (2, 3, -4),
    (-2, 3, -4), (2, -3, -4), (-2, -3, -4),
)


def failed(row, word):
    return int(all(((word >> (abs(lit) - 1)) & 1) == int(lit < 0) for lit in row))


def require(test, message):
    if not test:
        raise ValueError(message)


def main():
    for i, row in enumerate(CLAUSES):
        require(len(set(map(abs, row))) == 3, "Bad scope")
        require(tuple(w for w in range(16) if failed(row, w)) == EDGES[i], "Wrong endpoints")
        require(failed(row, 1) + failed(row, 2) - failed(row, 0) == 0, "Mass does not cancel")
    for w in range(16):
        values = [failed(row, w) for row in CLAUSES]
        require(any(values), "Unexpected model")
        x = w & 1
        require(sum(values) - (1 - x) * values[0] - x * values[4] == 1,
                "Degree-one identity failed")
    print("PASS  9 strict clauses, 16 words, no model")
    print("PASS  degree zero excluded by the signed weights -1, +1, +1 on words 0, 1, 2")
    print("PASS  degree one gives the integer constant 1 on every word")


if __name__ == "__main__":
    main()
