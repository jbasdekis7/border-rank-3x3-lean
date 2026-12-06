"""Exhaustive (210) and (120) rank functions on the fixed locus."""

from fractions import Fraction
from functools import reduce
from math import gcd, lcm

from planes import basis, normalize, planes
from rankmath import Echelon, rank, sym_columns, wedge_columns


def dual_check(plane, free_points, ranks):
    e = basis(plane, free_points)
    f = basis(plane, free_points, dual=True)
    assert rank(e) == 16 and rank(f) == 65
    assert all(sum(x*fcol.get(i,0) for i,x in ecol.items()) == 0
               for ecol in e for fcol in f)
    sage = [rank(sym_columns(f, swap)) for swap in (False, True)]
    assert sage == [n+261 for n in ranks], (sage, ranks)


def pair_ranks(plane, points):
    e = basis(plane, points)
    return [rank(wedge_columns(e, swap)) for swap in (False, True)]


def integer_residual(entries):
    """Clear a common rational scale from both columns together."""
    if not entries:
        return []
    d = lcm(*(Fraction(x).denominator for _,a,b in entries for x in (a,b)))
    ints = [(i,int(d*a),int(d*b)) for i,a,b in entries]
    g = reduce(gcd, (x for _,a,b in ints for x in (a,b)))
    return [(i,a//g,b//g) for i,a,b in ints]


def pencil(plane, swap):
    a = wedge_columns(basis(plane, [(1,0)]), swap)
    b = wedge_columns(basis(plane, [(0,1)]), swap)
    changed = [j for j in range(144) if a[j] != b[j]]
    assert len(changed) == 9
    ec = Echelon(a[j] for j in range(144) if j not in changed)
    occupied = set()
    generic = len(ec)
    drops = {}
    residues = []
    for j in changed:
        va, vb = ec.remainder(a[j]), ec.remainder(b[j])
        rows = sorted(va.keys() | vb.keys())
        assert not occupied.intersection(rows), 'mixed torus weights in quotient'
        occupied.update(rows)
        entries = integer_residual([(i,va.get(i,0),vb.get(i,0)) for i in rows])
        residues.append([j,entries])
        kernels = {normalize(-y,x) for _,x,y in entries}
        if entries:
            generic += 1
        if len(kernels) == 1:
            pt = next(iter(kernels))
            drops[pt] = drops.get(pt,0) + 1
    return {'fixed_rank':len(ec), 'generic_rank':generic,
            'drops':[[list(pt),n] for pt,n in sorted(drops.items())],
            'residuals':residues}, drops


def classify(dual=True):
    catalog = planes()
    records, survivors = [], []
    for i, plane in enumerate(catalog):
        rec = {'profile':i, **plane.data()}
        if not plane.free_count():
            ranks = pair_ranks(plane, [])
            if dual:
                dual_check(plane, [], ranks)
            rec['ranks'] = ranks
            if max(ranks) <= 128:
                survivors.append((i, None, ranks))
        else:
            assert plane.free_count() == 1
            funcs = [pencil(plane, swap) for swap in (False, True)]
            generic = [f['generic_rank'] for f,_ in funcs]
            assert max(generic) > 128, 'positive-dimensional survivor'
            rec['pencils'] = [f for f,_ in funcs]
            rec['exceptional'] = []
            union = set().union(*(drops for _, drops in funcs))
            check = (1,7)
            assert check not in union
            if dual:
                dual_check(plane, [check], generic)
            for pt in sorted(union):
                ranks = [n - drops.get(pt,0) for n,(_,drops) in zip(generic,funcs)]
                assert pair_ranks(plane, [pt]) == ranks
                if dual:
                    dual_check(plane, [pt], ranks)
                rec['exceptional'].append([pt,ranks])
                if max(ranks) <= 128:
                    survivors.append((i, pt, ranks))
        records.append(rec)
    return catalog, records, survivors


if __name__ == '__main__':
    import json
    from pathlib import Path
    catalog, rows, surviving = classify()
    print('profiles',len(catalog),'surviving',surviving)
    target = Path(__file__).parent
    for name, vals in [('pair_certificates',rows), ('survivors',surviving)]:
        raw = json.dumps(vals, separators=(',',':'))+'\n'
        (target/(name+'.json')).write_bytes(raw.encode())
        print(name,len(raw))
