"""Check numeric tensor and representation data against the pinned coordinates."""

import ast
import json
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

from planes import ROOTS, hdiag, positions
from rankmath import accumulate, rank


BASE = Path(__file__).resolve().parent


def sage_values(node):
    if isinstance(node, ast.List):
        return [sage_values(x) for x in node.elts]
    assert isinstance(node, ast.Call) and node.func.id == 'matrix'
    return ast.literal_eval(node.args[-1])


def source_matrices(path):
    sage = path.read_text(encoding='utf-8')
    assigns = ast.parse(sage[sage.index('T = '):sage.index('res = ')]).body
    return [sage_values(stmt.value) for stmt in assigns]


def elt(op, root):
    d, i = divmod(root,2)
    if op == 0:
        return d, {(i,i+1):1}
    if op == 1:
        return d, {(i+1,i):1}
    return d, {(i,i):1, (i+1,i+1):-1}


def factor_rep(factor, op, root):
    group, M = elt(op,root)
    if group == factor:
        return {(3*r+j,3*c+j):v for (r,c),v in M.items() for j in range(3)}
    if group == (factor+1)%3:
        return {(3*i+c,3*i+r):-v for (r,c),v in M.items() for i in range(3)}
    return {}


def weight(i,j,h,k):
    chars = [0]*9
    for slot,index,sign in [(0,i,-1),(1,j,1),(1,h,-1),(2,k,1)]:
        chars[3*slot+index] += sign
    return tuple(chars)


def dual_action(col, operators):
    out = {}
    for row, x in col.items():
        p, q = divmod(row,9)
        for (r,c), y in operators[0].items():
            if r == p:
                accumulate(out, c*9+q, -y*x)
        for (r,c), y in operators[1].items():
            if r == q:
                accumulate(out, p*9+c, -y*x)
    return out


def check_incoming(reps):
    spaces = defaultdict(list)
    for i,k in product(range(3),repeat=2):
        for h,j in ROOTS:
            spaces[weight(i,j,h,k)].append({positions(i,k,h,j):1})
        for v in (hdiag(1,0),hdiag(0,1)):
            spaces[weight(i,0,0,k)].append({positions(i,k,j,j):v[j] for j in range(3) if v[j]})
    assert len(spaces) == 63 and sum(map(len,spaces.values())) == 72
    incoming = defaultdict(list)
    for wt, cols in spaces.items():
        for root in range(6):
            group,t = divmod(root,2)
            raised = list(wt)
            raised[3*group+t] += 1
            raised[3*group+t+1] -= 1
            if tuple(raised) in spaces:
                ops = [reps[f][0][root] for f in (0,1)]
                targets = [dual_action(v,ops) for v in cols]
                assert rank(targets) > 0
                incoming[tuple(raised)].append(targets)
    cok = Counter()
    for wt, edges in incoming.items():
        for n in range(2,len(edges)+1):
            for sub in combinations(edges,n):
                cok[len(spaces[wt])-rank(c for edge in sub for c in edge)] += 1
    assert set(cok) == {0}
    return dict(cok)


def check_star():
    points = [(u,v,(u+v)%4) for u,v in product(range(4),repeat=2)]
    degrees = [(1,1,0),(1,0,1),(0,1,1),
               (2,1,0),(1,2,0),(2,0,1),(1,0,2),(0,2,1),(0,1,2),(1,1,1)]
    for deg in degrees:
        labels = [tuple(tuple([idx]*k) for idx,k in zip(point,deg)) for point in points]
        assert len(set(labels)) == 16
    return len(degrees)


def run(sage_sources=None):
    statement = BASE.parents[1] / 'proof/statements/aist-border-rank-3x3-matrix-multiplication.lean'
    assert sha256(statement.read_bytes()).hexdigest() == '81e3a355daa7e8c995c674025c711d30f3feb6cd3259e43a0137fcd2a49d9850'
    values = json.loads((BASE / 'm3-data.json').read_bytes())

    def sparse(entries):
        return {(r, c): v for r, c, v in entries}

    slices = [sparse(m) for m in values['tensor_slices']]
    reps = [[[sparse(m) for m in op] for op in factor] for factor in values['operators']]
    cartan = values['cartan']
    if sage_sources is not None:
        for name, digest in [
                ('M3.sage', '70ef83b2b608f5bdf4759b36e0559308153a89e843258cde3557407f903c3e32'),
                ('borderapolarity.sage', '69e3daea417b0589d6869602a8b53d702cf2e79c5b8396917e70f1e2792e0811')]:
            assert sha256((sage_sources / name).read_bytes()).hexdigest() == digest, name
        assert source_matrices(sage_sources / 'M3.sage') == [slices, reps, cartan]
        print('Published Sage snapshots and all numeric input entries match.')
    assert len(slices) == 9
    for p,q,s in product(range(9),repeat=3):
        expected = int(p%3 == q//3 and q%3 == s//3 and s%3 == p//3)
        assert slices[p].get((q,s),0) == expected
    for f,op,r in product(range(3),range(3),range(6)):
        assert reps[f][op][r] == factor_rep(f,op,r)
    assert cartan == [[(2 if i==j else -1) if i//2==j//2 else 0
                      for j in range(6)] for i in range(6)]
    print('pinned tensor coordinates 729/729; sparse Lie matrices 54/54; Cartan entries 36/36')
    incoming = check_incoming(reps)
    assert incoming == {0: 206}
    print('Incoming subsets with zero cokernel:', incoming[0])
    print('generic tuple identity minors',check_star())


if __name__ == '__main__':
    run()
