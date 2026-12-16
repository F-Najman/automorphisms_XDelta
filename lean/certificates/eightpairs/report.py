"""Link the 210 checked Lean rows to the authors' computation logs.

From lean/, python3 -B certificates/eightpairs/report.py [--check].
The group is reconstructed from its generators, not inferred from the
genus or index. Nothing in Lean depends on this comparison.
"""
import argparse
import csv
from collections import Counter
import io
from math import gcd
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
LEAN = PROJECT / 'companions/gonality/SectionEightPairs.lean'
LOGS = PROJECT.parent / 'logs/xdelta'
OUT = HERE / 'pairs.csv'


def scan(n):
    hits = {}
    for line in (LOGS / f'N{n}.log').read_text().splitlines():
        if not line.startswith(f'DELTA N={n} '):
            continue
        row = re.fullmatch(r'DELTA N=\d+ gens=\[([ ,\d]+)\] idx=(\d+) genus=(\d+) '
                           r'cmproxy=(\d+) C1=(\w+) C3_l=(\d+) C3p_l=(\d+) C2=(\w+) (OK|FAIL)', line)
        if not row:
            raise ValueError(line)
        gens = [int(x) for x in row[1].split(',')]
        group = {1}
        for g in gens:
            assert gcd(g, n) == 1
            prev = list(group)
            a = g % n
            while a not in group:
                group.update(a * x % n for x in prev)
                a = a * g % n
        assert n - 1 in group
        assert len(group) * int(row[2]) == sum(gcd(i, n) == 1 for i in range(n))
        key = (n, sum(1 << x for x in group), len(group))
        assert key not in hits
        hits[key] = (' '.join(map(str, gens)), *row.groups()[1:])
    return hits


def report():
    table = LEAN.read_text().split('def remainingPairs :', 1)[1].split(']', 1)[0]
    keys = [tuple(map(int, row)) for row in re.findall(r'\((\d+), (\d+), (\d+)\)', table)]
    assert len(keys) == len(set(keys)) == 210
    logs = {}
    for n in range(13, 201):
        logs.update(scan(n))
    failed = {k for k, info in logs.items() if info[-1] == 'FAIL'}
    assert len(logs) == 1449 and len(failed) == 87
    assert {(n, int(logs[(n,m,s)][1])) for n,m,s in failed.difference(keys)} == {
        (37,1), (37,3), (63,1), (63,2), (108,1)}
    assert len(failed.intersection(keys)) == 82
    cm_table = (LEAN.parent / 'SectionEightCM.lean').read_text()
    cm_table = cm_table.split('def noCMCertificate :', 1)[1].split(']', 1)[0]
    no_cm = {tuple(map(int, row)) for row in re.findall(r'\((\d+), (\d+), (\d+)\)', cm_table)}
    assert len(no_cm) == 32 and no_cm.issubset(keys)
    jobs = (LEAN.parent / 'SectionEightTraceJobs.lean').read_text()
    primes = jobs.split('def proposedPrimes :', 1)[1].split(']', 1)[0].split('[', 1)[1]
    assert [int(p) for p in primes.split(',')] == [
        int(logs[k][5]) if logs[k][-1] == 'OK' else 0 for k in keys]
    assert {k for k in no_cm if logs[k][-1] == 'OK'} == {
        (144, 11150375922335499103475632973596676910481410, 12)}
    out = io.StringIO()
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow(['N','mask_hex','subgroup_size','generators','index','genus','cmproxy',
                     'C1','C3_l','C3p_l','C2','paper_scan','strict_cm_proved','assignment'])
    for n, m, s in keys:
        entry = logs[(n,m,s)]
        assignment = 'separate argument' if entry[-1] == 'FAIL' else (
            'trace at ' + entry[5] if entry[5] != '0' else 'norm difference at ' + entry[6])
        writer.writerow([n, hex(m), s, *entry, (n,m,s) not in no_cm, assignment])
    print('Matched all', len(keys), 'Lean rows.', Counter(logs[k][-1] for k in keys))
    return out.getvalue()


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--check', action='store_true')
    if args.parse_args().check:
        if report() != OUT.read_text():
            raise SystemExit('The CSV differs from the checked list or logs.')
    else:
        OUT.write_text(report())
