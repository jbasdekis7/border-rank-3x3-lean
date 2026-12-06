"""Both pair codimensions from diagonal projections of three-dimensional spaces.

All minor evaluations reduce to comparisons of two coordinates of a Cartan line.
"""

from itertools import combinations

from planes import hdiag


class LocalSpace:
    def __init__(self, fiber, line, transpose):
        self.f = fiber
        self.h = hdiag(*line) if line is not None else None
        self.transposed = transpose

    def has(self, h, j):
        return self.f.has((j,h) if self.transposed else (h,j))

    def diag_projection_rank(self, indices):
        if not indices:
            return 0
        if self.f.diagonal == 0:
            return 1
        if self.f.diagonal == 2:
            return len(indices)
        # Rows are (1,h_i), so a two-row minor is h_j-h_i.
        return min(2, len({self.h[i] for i in indices}))

    def restricted_diagonal(self, other, t):
        absent = [h for h in range(3) if h != t and not other.has(h,t)]
        rank = self.diag_projection_rank(absent)
        active = self.diag_projection_rank(absent+[t]) > rank
        return 1 + self.f.diagonal - rank, active

    def row_count(self,h):
        return sum(self.has(h,j) for j in range(3) if j!=h)


def same_outer(p):
    n = [p.row_count(h) for h in range(3)]
    return sum(nh*(nh+1)//2 for nh in n) + sum(
        p.restricted_diagonal(p,t)[0] for t in range(3))


def distinct_outer(p, q):
    count = sum(p.row_count(h)*q.row_count(h) for h in range(3))
    for t in range(3):
        dp, vp = p.restricted_diagonal(q,t)
        dq, vq = q.restricted_diagonal(p,t)
        count += dp + dq - (vp or vq)
    return count


def local_pair_ranks(plane, points):
    diag = {}
    params = iter(points)
    for cells, point in plane.lines:
        u = point if point is not None else next(params)
        diag.update((cell, u) for cell in cells)
    assert next(params, None) is None
    ranks = []
    for transposed in (False, True):
        fibers = [LocalSpace(f, diag.get(j), transposed) for j,f in enumerate(plane.grid)]
        dim = 0
        for outer in range(3):
            spaces = ([fibers[3*outer+s] for s in range(3)] if transposed
                      else [fibers[3*i+outer] for i in range(3)])
            dim += sum(same_outer(p) for p in spaces)
            dim += sum(distinct_outer(p,q) for p,q in combinations(spaces,2))
        ranks.append(144-dim)
    return ranks


if __name__ == '__main__':
    from collections import Counter
    from pair_tests import classify
    catalog, records, survivors = classify(dual=False)
    count = Counter()
    for plane, rec in zip(catalog,records):
        if 'ranks' in rec:
            assert local_pair_ranks(plane,[]) == rec['ranks']
            count['discrete'] += 1
        else:
            generic = [x['generic_rank'] for x in rec['pencils']]
            exceptional = dict((tuple(pt),ranks) for pt,ranks in rec['exceptional'])
            for pt in [(1,7), (1,2), (2,1), (1,-1)]:
                assert local_pair_ranks(plane,[pt]) == exceptional.get(pt,generic)
                count['family equality strata'] += 1
    print('3-coordinate formula matched all exact pair rank strata',dict(count))
