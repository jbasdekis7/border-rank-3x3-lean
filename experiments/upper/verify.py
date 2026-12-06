"""Compare the two published tables and check all Laurent identities over Z."""
from collections import Counter
from copy import deepcopy
from itertools import product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "source"


def table_cell(cell):
    if cell == "0":
        return []
    monomial = re.compile(r"([+-]?)(?:(\d*)x(-?\d+)?|(\d+))")
    result = []
    while cell:
        hit = monomial.match(cell)
        if not hit:
            raise ValueError(cell)
        sign, coefficient, exponent, constant = hit.groups()
        result.append((0 if constant else int(exponent or 1),
                       (-1 if sign == "-" else 1) * int(constant or coefficient or 1)))
        cell = cell[hit.end():]
        if cell and cell[0] not in "+-":
            raise ValueError(cell)
    return sorted(result)


def primary_table():
    result = []
    for line in (SOURCE / "table6.txt").read_text().splitlines():
        groups = [[table_cell(c) for c in part.split()] for part in line.split("|")]
        assert len(groups) == 3 and all(len(g) == 9 for g in groups)
        gamma, alpha, beta = groups
        # Smirnov's output coefficient is gamma_(i,k); the target has s=(k,i).
        gamma_tr = [gamma[3 * i + k] for k in range(3) for i in range(3)]
        result.append((0, [alpha, beta, gamma_tr]))
    assert len(result) == 20
    return result


def tex_coefficient(raw):
    if raw in ("", "+", "-"):
        return [(0, -1 if raw == "-" else 1)]
    outer_sign = 1
    if "(" in raw:
        hit = re.fullmatch(r"([+-]?)\(([^()]*)\)", raw)
        if not hit:
            raise ValueError(raw)
        outer_sign = -1 if hit[1] == "-" else 1
        raw = hit[2]
    raw = re.sub(r"t\^\{(-?\d+)\}", r"x\1", raw).replace("t", "x")
    return sorted((d, outer_sign * c) for d, c in table_cell(raw))


def section10():
    result = []
    for number, line in enumerate((SOURCE / "section10.tex").read_text().splitlines(), 1):
        expr = re.fullmatch(r"\\displaystyle p_\{(\d+)\}\(t\)=t\^\{(-?\d+)\}(.+)", line)
        assert expr and int(expr[1]) == number
        vectors = []
        factors = expr[3].rstrip(".").split(r"\otimes")
        for name, part in zip("xyz", factors, strict=True):
            part = part.strip()
            if part.startswith("(") and part.endswith(")"):
                part = part[1:-1]
            basis = re.compile(name + r"\^\{([1-3])\}_\{([1-3])\}")
            pos = 0
            vector = [[] for _ in range(9)]
            for hit in basis.finditer(part):
                index = 3 * (int(hit[1]) - 1) + int(hit[2]) - 1
                assert not vector[index]
                vector[index] = tex_coefficient(part[pos:hit.start()])
                pos = hit.end()
            assert pos == len(part)
            vectors.append(vector)
        result.append((int(expr[2]), vectors))
    assert len(result) == 20
    return result


def shifted(terms):
    """Normalize each factor's minimum degree to zero and expose the row prefactor."""
    for prefactor, vectors in terms:
        normalized = []
        for cells in vectors:
            low = min(d for cell in cells for d, _ in cell)
            prefactor += low
            normalized.append([sorted((d - low, c) for d, c in cell) for cell in cells])
        yield prefactor, normalized


def expand(terms):
    result = Counter()
    for prefactor, vectors in terms:
        entries = [[(i, d, c) for i, cell in enumerate(v) for d, c in cell] for v in vectors]
        for (p, e, a), (q, f, b), (s, g, c) in product(*entries):
            result[p, q, s, prefactor + e + f + g] += a * b * c
    return result


def target(p, q, s):
    return int(p % 3 == q // 3 and q % 3 == s // 3 and s % 3 == p // 3)


def check(terms, name):
    values = expand(terms)
    low = min(d for *_, d in values)
    high = max(d for *_, d in values)
    failures = []
    for p, q, s in product(range(9), repeat=3):
        for d in range(low, 1):
            expected = target(p, q, s) if d == 0 else 0
            coefficient = values[p, q, s, d]
            if coefficient != expected:
                failures.append((p, q, s, d, coefficient, expected))
    print(f"{name}: coordinates=729 degrees_seen=[{low},{high}] "
          f"checks={729 * (1 - low)} mismatches={len(failures)}")
    print("  mismatches by degree:", sorted(Counter(r[3] for r in failures).items()))
    print("  resulting nonzero coefficients by degree:",
          sorted(Counter(d for (*_, d), c in values.items() if c).items()))
    return failures


def label(flat):
    r, c = divmod(flat, 3)
    return f"({r + 1},{c + 1})"


def repaired_section10(typeset):
    repaired = deepcopy(typeset)
    # Published normalized coefficient, followed by the correction in the same
    # normalization. The two index corrections change both source and target cells.
    changes = [
        (1, "x", 1, 3, [(6, -1)], [(5, -1)]),
        (3, "z", 1, 2, [(2, 1), (6, -1)], [(3, 1), (6, -1)]),
        (6, "y", 1, 2, [(4, 1)], []),
        (6, "y", 1, 3, [], [(4, 1)]),
        (7, "z", 1, 3, [], [(2, 1)]),
        (12, "z", 1, 2, [(2, 1)], [(3, 1)]),
        (16, "y", 3, 2, [(0, 1)], []),
        (16, "y", 3, 1, [], [(0, 1)]),
    ]
    for row, factor, i, j, old, new in changes:
        v = repaired[row - 1][1]["xyz".index(factor)]
        cell = 3 * (i - 1) + j - 1
        assert v[cell] == old
        v[cell] = new
    return repaired


def verify():
    table = primary_table()
    typeset = section10()
    raw_failures = check(typeset, "Landsberg-Ryder section 10, verbatim")
    assert len(raw_failures) == 43 and sum(row[3] < 0 for row in raw_failures) == 29
    if raw_failures:
        p, q, s, d, coeff, expected = raw_failures[0]
        print(f"  first discrepancy at p={label(p)} q={label(q)} s={label(s)} "
              f"degree={d} actual={coeff} expected={expected} (1-based).")
        p, q, s, d, coeff, expected = min(raw_failures, key=lambda r: r[3])
        print(f"  leading-pole witness at p={label(p)} q={label(q)} s={label(s)} "
              f"degree={d} actual={coeff} expected={expected} (1-based).")
    primary_failures = check(table, "Smirnov Table 6, output factor transposed")
    if primary_failures:
        raise AssertionError(primary_failures)
    print("Factor differences after pulling out each vector's minimum power "
          "(entries shown as degree/coefficient pairs).")
    for row, ((d1, v1), (d2, v2)) in enumerate(zip(shifted(typeset), shifted(table), strict=True), 1):
        if d1 != d2:
            print(f"  row {row}: prefactor LR={d1} Table6={d2}")
        for name, a, b in zip("xyz", v1, v2, strict=True):
            for idx, (left, right) in enumerate(zip(a, b, strict=True)):
                if left != right:
                    print(f"  row {row:2} {name}{label(idx)} LR={left} Table6={right}")
    repaired = repaired_section10(typeset)
    assert list(shifted(repaired)) == list(shifted(table))
    assert not check(repaired, "Landsberg-Ryder section 10 after six row repairs")
    assert expand(repaired) == expand(table)
    print("All 20 normalized Laurent triples and their full expansions agree.")


if __name__ == "__main__":
    verify()
