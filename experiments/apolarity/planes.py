"""B-stable seven-planes in U tensor sl(V) tensor W-dual, in the M3.sage basis."""

from dataclasses import dataclass
from functools import reduce
from itertools import product
from math import gcd


ROOTS = tuple((i, j) for i, j in product(range(3), repeat=2) if i != j)
SIMPLE = ((0, 1), (1, 2))
CELLS = tuple(product(range(3), repeat=2))


def normalize(x, y):
    """Primitive pair spanning the given rational projective line."""
    g = gcd(x, y) * (-1 if (x if x else y) < 0 else 1)
    return x // g, y // g


@dataclass(frozen=True)
class Fiber:
    mask: int
    diagonal: int
    fixed: tuple | None

    @property
    def size(self):
        return self.mask.bit_count() + self.diagonal

    def has(self, root):
        return bool(self.mask & (1 << ROOTS.index(root)))


def make_fiber(mask, diagonal):
    """Use commutators of the two simple upper root matrices with each generator."""
    has = lambda i, j: bool(mask & (1 << ROOTS.index((i, j))))
    forced = set()
    for a, b in SIMPLE:
        for i, j in ROOTS:
            if not has(i, j):
                continue
            if (i, j) == (b, a):
                if diagonal == 0:
                    return None
                if diagonal == 1:
                    forced.add((1, 0) if a == 0 else (0, 1))
            else:
                if (b == i and not has(a, j)) or (j == a and not has(i, b)):
                    return None
        if not has(a, b):
            if diagonal == 2:
                return None
            if diagonal == 1:
                forced.add((1, 2) if a == 0 else (2, 1))
    if len(forced) > 1:
        return None
    return Fiber(mask, diagonal, next(iter(forced), None))


FIBERS = tuple(f for mask in range(64) for d in range(3)
               if (f := make_fiber(mask, d)) is not None and f.size <= 7)


def fits(f, parent):
    return (f.mask & ~parent.mask) == 0 and f.diagonal <= parent.diagonal


@dataclass(frozen=True)
class Plane:
    grid: tuple
    # Each component is a tuple of indices linked by containment of lines.
    # The second entry is the only allowed projective point, or None for P^1.
    lines: tuple

    def key(self):
        return tuple((f.mask, f.diagonal) for f in self.grid)

    def free_count(self):
        return sum(point is None for _, point in self.lines)

    def data(self):
        return {'grid': self.key(), 'lines': self.lines}


def make_plane(grid):
    todo = {i for i, f in enumerate(grid) if f.diagonal == 1}
    lines = []
    while todo:
        i = min(todo)
        group = {i}
        todo.remove(i)
        stack = [i]
        while stack:
            i = stack.pop()
            r, s = CELLS[i]
            for r2, s2 in ((r-1,s), (r+1,s), (r,s-1), (r,s+1)):
                j = 3*r2+s2
                if 0 <= r2 < 3 and 0 <= s2 < 3 and j in todo:
                    todo.remove(j)
                    group.add(j)
                    stack.append(j)
        fixed = {grid[j].fixed for j in group if grid[j].fixed is not None}
        if len(fixed) > 1:
            return None
        lines.append((tuple(sorted(group)), next(iter(fixed), None)))
    return Plane(tuple(grid), tuple(lines))


def planes():
    def visit(grid, left):
        if len(grid) == 9:
            if left == 0 and (plane := make_plane(grid)) is not None:
                yield plane
            return
        r, s = CELLS[len(grid)]
        for f in FIBERS:
            if f.size > left:
                continue
            if r and not fits(f, grid[-3]):
                continue
            if s and not fits(f, grid[-1]):
                continue
            yield from visit(grid + (f,), left-f.size)
    return sorted(visit((), 7), key=Plane.key)


def hdiag(a, b):
    return (a, b-a, -b)


def positions(i, k, h, j):
    """AB coordinate for outer indices i,k and middle matrix unit E_hj."""
    return (3*i+j)*9 + (3*h+k)


def basis(plane, free_points, dual=False):
    """Integral bases for the 16-plane containing the slices or its annihilator."""
    points = iter(free_points)
    diag = {}
    for cells, fixed in plane.lines:
        v = fixed if fixed is not None else next(points)
        assert v != (0, 0)
        diag.update((i, hdiag(*v)) for i in cells)
    assert next(points, None) is None
    cols = []
    for n, f in enumerate(plane.grid):
        i, s = CELLS[n]
        k = 2-s
        coords = [positions(i,k,j,j) for j in range(3)]
        diag_basis = []
        if dual:
            if f.diagonal == 0:
                diag_basis = [hdiag(1,0), hdiag(0,1)]
            if f.diagonal == 1:
                x, y, z = diag[n]
                diag_basis = [(z-y, x-z, y-x)]
        else:
            diag_basis = [(1,1,1)]
            if f.diagonal == 1:
                diag_basis.append(diag[n])
            if f.diagonal == 2:
                diag_basis.extend([hdiag(1,0), hdiag(0,1)])
        for v in diag_basis:
            if dual:
                g = reduce(gcd,v)
                v = tuple(x//g for x in v)
            cols.append({c:t for c,t in zip(coords,v) if t})
        for h, j in ROOTS:
            if f.has((h,j)) != dual:
                cols.append({positions(i,k,h,j):1})
    assert len(cols) == (65 if dual else 16)
    return cols


if __name__ == '__main__':
    from collections import Counter
    ps = planes()
    print('fiber flags', len(FIBERS))
    print('weight profiles by free P1 count', Counter(p.free_count() for p in ps))
    print('coupled cells in each free component',
          Counter(len(c) for p in ps for c, f in p.lines if f is None))
