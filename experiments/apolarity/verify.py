"""Recompute the fixed-plane classification, all 512 triple ranks and the 16-byte witness."""

import argparse
from collections import Counter
import json
from pathlib import Path
from time import perf_counter

from compact_witness import verify as verify_compact
from local_counts import local_pair_ranks
from pair_tests import classify
from source_check import run as check_source
from triple_tests import run as triple_tests


BASE = Path(__file__).resolve().parent


def identical_json(name, data):
    actual = (json.dumps(data,separators=(',',':'))+'\n').encode()
    assert actual == (BASE/name).read_bytes(), name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sage-sources', type=Path, help='also compare with the two published Sage source files in this directory')
    args = parser.parse_args()
    started = perf_counter()
    check_source(args.sage_sources)
    catalog, records, survivors = classify(dual=True)
    identical_json('pair_certificates.json',records)
    identical_json('survivors.json',survivors)
    counts = Counter()
    for plane, rec in zip(catalog,records):
        if 'ranks' in rec:
            assert local_pair_ranks(plane,[]) == rec['ranks']
            counts['discrete'] += 1
        else:
            generic = [x['generic_rank'] for x in rec['pencils']]
            exceptional = {tuple(pt):r for pt,r in rec['exceptional']}
            for pt in [(1,7),(1,2),(2,1),(1,-1)]:
                assert local_pair_ranks(plane,[pt]) == exceptional.get(pt,generic)
                counts['projective strata'] += 1
            counts['families'] += 1
    assert counts == {'discrete':119,'families':13,'projective strata':52}
    print('132 admissible weight profiles;',dict(counts),'; 8 survivors',survivors)
    identical_json('triple_certificates.json',triple_tests(check_direct=True))
    verify_compact((BASE/'compact_certificate.bin').read_bytes())
    print(f'Passed source, classification, 512 exact direct ranks and compact witness in {perf_counter()-started:.3f}s')


if __name__ == '__main__':
    main()
