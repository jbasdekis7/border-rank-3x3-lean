"""Exact sparse column elimination, multiplication, and wedge maps."""

from fractions import Fraction
from functools import reduce
from math import gcd


def primitive(col):
    if not col:
        return col
    g = reduce(gcd, col.values())
    if col[min(col)] < 0:
        g = -g
    return {r: v//g for r, v in col.items()} if g != 1 else col


def accumulate(col, key, value):
    total = col.get(key, 0) + value
    if total:
        col[key] = total
    elif key in col:
        del col[key]


class Echelon:
    def __init__(self, columns=()):
        self.pivots = {}
        self.anchors = {}
        for j, col in enumerate(columns):
            self.add(col, j)

    def add(self, col, source):
        v = col.copy()
        while v:
            i = min(v)
            if i not in self.pivots:
                self.pivots[i] = primitive(v)
                self.anchors[i] = source
                return True
            u = self.pivots[i]
            a, b = v[i], u[i]
            g = gcd(a, b)
            a, b = a//g, b//g
            if b != 1:
                v = {r:b*x for r,x in v.items()}
            for r, x in u.items():
                accumulate(v, r, -a*x)
        return False

    def remainder(self, col):
        """Linear projection onto the nonpivot rows; arithmetic stays exact."""
        v = col.copy()
        for i in sorted(self.pivots):
            if i in v:
                u = self.pivots[i]
                a = Fraction(v[i], u[i])
                for r, x in u.items():
                    accumulate(v, r, -a*x)
        return v

    def __len__(self):
        return len(self.pivots)


def swap(col):
    return {(i%9)*9+i//9: v for i,v in col.items()}


def wedge_columns(pair_basis, transpose=False):
    """E times A -> wedge^2(A) times B. Transpose swaps A and B."""
    cols = []
    for v in pair_basis:
        if transpose:
            v = swap(v)
        for x in range(9):
            col = {}
            for i, val in v.items():
                p, q = divmod(i, 9)
                if p == x:
                    continue
                lo, hi = sorted((p,x))
                r = (hi*(hi-1)//2 + lo)*9 + q
                col[r] = val if p < x else -val
            cols.append(col)
    return cols


def sym_columns(annihilator, transpose=False):
    """Sage's dual 405 by 585 multiplication matrix."""
    cols = []
    for v in annihilator:
        if transpose:
            v = swap(v)
        for k in range(9):
            col = {}
            for i, val in v.items():
                p,q = divmod(i, 9)
                lo,hi = sorted((p,k))
                col[(hi*(hi+1)//2 + lo)*9+q] = val
            cols.append(col)
    return cols


def rank(cols):
    return len(Echelon(cols))


def concat_triple(fab, fbc, fca):
    """Columns [F_AB times C*, F_BC times A*, F_CA times B*] in ABC order."""
    cols = []
    for slot, pair in enumerate((fab, fbc, fca)):
        for v in pair:
            for k in range(9):
                if slot == 0:
                    cols.append({i*9+k:x for i,x in v.items()})
                elif slot == 1:
                    cols.append({k*81+i:x for i,x in v.items()})
                else:
                    cols.append({(i%9)*81+k*9+i//9:x for i,x in v.items()})
    return cols
