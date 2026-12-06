"""Build or check a 16-byte common (111) certificate for every surviving triple."""

import argparse
from collections import defaultdict
from pathlib import Path

from pair_tests import classify
from planes import basis
from triple_tests import GROUND, tensor_edges, weight


TARGET = Path(__file__).parent/'compact_certificate.bin'


def base_graph():
    catalog, _, survivors = classify(dual=False)
    assert len(survivors) == 8 and all(pt is None for _,pt,_ in survivors)
    planes = [basis(catalog[i], [], dual=True) for i,_,_ in survivors]
    slots = [[tensor_edges(p,s) for p in planes] for s in range(3)]
    common = set.union(*(set.intersection(*s) for s in slots))
    zeros = {i for i,j in common if j == GROUND}
    counts = [len(zeros)]
    for _ in range(3):
        ground = zeros | {GROUND}
        zeros = zeros | {i for i,j in common if j in ground} | {
            j for i,j in common if i in ground and j != GROUND}
        counts.append(len(zeros))
    assert counts == [657,681,684,684]
    cycles = {i for i in range(729) if weight(i) == ((0,0),(0,0),(0,0))}
    free = sorted(set(range(729)) - zeros - cycles)
    assert len(cycles) == 27 and not (cycles & zeros) and len(free) == 18
    assert len(set(map(weight,free))) == 18
    ground = zeros | {GROUND}
    assert all((i in ground and j in ground) or (i in cycles and j in cycles)
               for i,j in common)
    cyc_edges = sorted((i,j) for i,j in common if i in cycles)
    assert len(cyc_edges) == 42
    available = [{(j if i in ground else i) for i,j in edges
                  if (i in ground) != (j in ground)} & set(free) for edges in slots[0]]
    return free, cycles, cyc_edges, available


def component(start, edges):
    adj = defaultdict(list)
    for i,j in edges:
        adj[i].append(j)
        adj[j].append(i)
    seen = {start}
    stack = [start]
    while stack:
        for j in adj[stack.pop()]:
            if j not in seen:
                seen.add(j)
                stack.append(j)
    return seen


def build():
    free, _, cyc_edges, available = base_graph()
    tree = []
    flags = 0
    for h,(i,j) in enumerate(cyc_edges):
        if j not in component(i,tree):
            tree.append((i,j))
            flags |= 1 << h
    groups = [sorted(available[i])[:4] for i in (0,1,2)]
    labels = [next(i for i,g in enumerate(groups) if set(g) <= v) for v in available]
    anchors = sum(free.index(v) << (5*j) for j,v in enumerate(sum(groups,[])))
    choices = sum(i << (2*j) for j,i in enumerate(labels))
    return flags.to_bytes(6,'little') + anchors.to_bytes(8,'little') + choices.to_bytes(2,'little')


def verify(blob):
    assert len(blob) == 16
    free, cycles, cyc_edges, available = base_graph()
    flags = int.from_bytes(blob[:6],'little')
    assert flags >> len(cyc_edges) == 0 and flags.bit_count() == 26
    edges = [e for i,e in enumerate(cyc_edges) if flags & (1<<i)]
    assert component(0,edges) == cycles
    anchors = int.from_bytes(blob[6:14],'little')
    choices = int.from_bytes(blob[14:],'little')
    assert anchors >> 60 == 0
    groups = [[free[(anchors >> (5*(4*g+k))) & 31] for k in range(4)] for g in range(3)]
    for n,allowed in enumerate(available):
        g = (choices >> (2*n)) & 3
        assert len(set(groups[g])) == 4 and set(groups[g]) <= allowed
    print('grounded 657+24+3=684; connected 27-cycle class contributes 26; common rank 710')
    print('first-slot groups',groups,'group per survivor',[(choices>>(2*n)) & 3 for n in range(8)])
    print('universal original (111) rank >= 714; bytes',len(blob),'hex',blob.hex())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='rebuild the compact certificate')
    args = parser.parse_args()
    if args.write:
        value = build()
        verify(value)
        TARGET.write_bytes(value)
    else:
        verify(TARGET.read_bytes())
