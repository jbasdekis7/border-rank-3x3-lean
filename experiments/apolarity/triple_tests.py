"""Integral spanning-forest certificates for Sage's full (111) matrix."""

import json
from collections import Counter
from itertools import product
from pathlib import Path

from pair_tests import classify
from planes import basis
from rankmath import concat_triple, primitive, rank


GROUND = 729


class Forest:
    def __init__(self, num_vertices):
        self.parent = list(range(num_vertices))

    def find(self, i):
        while self.parent[i] != i:
            self.parent[i] = self.parent[self.parent[i]]
            i = self.parent[i]
        return i

    def join(self, i, j):
        i, j = self.find(i), self.find(j)
        if i == j:
            return False
        lo, hi = sorted((i,j))
        self.parent[hi] = lo
        return True


def edge(v):
    v = primitive(v)
    if len(v) == 1:
        (i,x), = v.items()
        assert x == 1
        return (i, GROUND)
    (i,x),(j,y) = sorted(v.items())
    assert (x,y) == (1,-1)
    return (i,j)


def tensor_edges(pair, slot):
    mats = [[],[],[]]
    mats[slot] = pair
    return {edge(v) for v in concat_triple(*mats)}


def weight(row):
    """Dual ABC weight, encoded by e_negative-e_positive per group (up to sign)."""
    a,r = divmod(row,81)
    b,c = divmod(r,9)
    i,j = divmod(a,3)
    h,k = divmod(b,3)
    m,n = divmod(c,3)
    def difference(x,y):
        return (0,0) if x == y else (x+1,y+1)
    return difference(n,i),difference(j,h),difference(k,m)


def run(check_direct=True):
    catalog, _, survivors = classify(dual=False)
    assert len(survivors) == 8
    table = [basis(catalog[n], [] if pt is None else [pt], dual=True)
             for n,pt,_ in survivors]
    per_slot = [[tensor_edges(pair,slot) for pair in table] for slot in range(3)]
    common = sorted(set.union(*(set.intersection(*tab) for tab in per_slot)))
    # A fixed, deterministic forest verifies the common rank over the integers.
    base = Forest(GROUND+1)
    edges_common = [e for e in common if base.join(*e)]
    reps = sorted({base.find(i) for i in range(GROUND+1)})
    quotient = {rep:n for n,rep in enumerate(reps)}
    q = [quotient[base.find(i)] for i in range(GROUND+1)]
    ground = q[GROUND]
    torus = {}
    for r in range(GROUND):
        if q[r] != ground:
            assert torus.setdefault(q[r],weight(r)) == weight(r)
    def residual(edges):
        return sorted({tuple(sorted((q[i],q[j]))) for i,j in edges if q[i] != q[j]})
    small = [[residual(edges) for edges in sub] for sub in per_slot]
    # Store the union of quotient edges once, shared by all triples.
    dictionary = sorted(set.union(*(set(lst) for slot in small for lst in slot)))
    index = {e:n for n,e in enumerate(dictionary)}
    available = [[[index[e] for e in lst] for lst in slot] for slot in small]
    profile = {'common_rank':len(edges_common), 'representatives':reps,
               'ground_index':ground,'dictionary':dictionary,'available':available}
    records, histogram, all_ranks = [], Counter(), {}
    needed = 714-len(edges_common)
    assert needed >= 0
    for triple in product(range(len(table)), repeat=3):
        a,b,c = triple
        forest = Forest(len(reps))
        choices = sorted(set(available[0][a]) | set(available[1][b]) | set(available[2][c]))
        witness = [h for h in choices if forest.join(*dictionary[h])]
        total = len(edges_common) + len(witness)
        assert total >= 714
        all_ranks[triple] = total
        if check_direct:
            # Direct, exact, unrestricted 729 x 1755 multiplication matrix.
            assert rank(concat_triple(table[a],table[b],table[c])) == total
        if triple == min(triple,(b,c,a),(c,a,b)):
            records.append([triple,total,witness[:needed]])
            histogram[total] += 1
    assert len(records) == 176
    assert all(n == all_ranks[(b,c,a)] for (a,b,c),n in all_ranks.items())
    assert all(i==ground or j==ground or torus[i]==torus[j] for i,j in dictionary)
    profile['weight_sizes'] = sorted(Counter(torus.values()).values(),reverse=True)
    profile['triples'] = records
    print('common rank',len(edges_common),'residual dimension',len(reps)-1,
          'dictionary',len(dictionary),'edges needed/triple',needed)
    print('residual weight block sizes', profile['weight_sizes'])
    print('cyclic orbits',sorted(histogram.items()))
    print('ordered triples', sorted(Counter(all_ranks.values()).items()))
    return profile


if __name__ == '__main__':
    data = run()
    raw = json.dumps(data, separators=(',',':'))+'\n'
    (Path(__file__).parent/'triple_certificates.json').write_bytes(raw.encode())
    print('triple_certificates',len(raw))
