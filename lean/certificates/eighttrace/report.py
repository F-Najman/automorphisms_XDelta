"""Show how each of the 127 trace jobs is proved or reduced.

Run from lean/ after certificates/eightpairs/report.py --check.
Independent of all Lean proofs. All bit mask inclusions and the total
numbers of jobs at each stage are checked again in Lean.
"""
import argparse
import csv
from collections import Counter
import io
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
OUT = HERE / 'trace-jobs.csv'


def trace_report():
    text = (PROJECT / 'companions/gonality/SectionEightTracePlan.lean').read_text()
    table = text.split('def familyPrimes :', 1)[1].split(']', 1)[0]
    solved = {int(n): int(p) for n, p in re.findall(r'\((\d+),\s*(\d+)\)', table)}
    assert len(solved) == 14
    with (HERE.parent / 'eightpairs/pairs.csv').open() as f:
        rows = [r for r in csv.DictReader(f) if r['assignment'].startswith('trace at ')]
    assert len(rows) == 127
    jobs = {(int(r['N']), int(r['mask_hex'], 16), int(r['C3_l'])): r for r in rows}
    assert len(jobs) == len(rows)
    pending = [x for x in jobs if x[0] not in solved]

    def covers(x, y):
        return x[0] == y[0] and x[2] == y[2] and x[1] & y[1] == y[1]

    def lifts(x, y):
        return (y[0] % x[0] == 0 and x[2] == y[2] and
                all(x[1] >> (i % x[0]) & 1 for i in range(y[0]) if y[1] >> i & 1))

    maximal = [y for y in pending if not any(x != y and covers(x, y) for x in pending)]
    basic = [y for y in maximal if not any(x[0] != y[0] and lifts(x, y) for x in maximal)]
    assert (len(pending), len(maximal), len(basic)) == (87, 65, 61)
    assert Counter(p for _, _, p in basic) == {2: 29, 3: 16, 5: 14, 7: 2}

    source = (PROJECT / 'companions/gonality/SectionEightEtaResults.lean').read_text()
    table = source.split('def etaJobs :', 1)[1].split(']', 1)[0]
    eta = {(int(n), int(m), int(p)) for n, m, p in
           re.findall(r'\(\((\d+),(\d+),\d+\),(\d+)\)', table)}
    assert len(eta) == 4 and eta.issubset(basic)
    assert Counter(p for _, _, p in set(basic) - eta) == {2: 28, 3: 13, 5: 14, 7: 2}

    source = (PROJECT / 'companions/gonality/SectionEightEisenReduction.lean').read_text()
    table = source.split('def eisenJobs :', 1)[1].split(']', 1)[0]
    eisen = {(int(n), int(m), int(p)) for n, m, p in
             re.findall(r'\(\((\d+),(\d+),\d+\),(\d+)\)', table)}
    assert len(eisen) == 16 and eisen.issubset(pending) and not eisen & eta
    assert len(eisen.intersection(basic)) == 15
    assert Counter(p for _, _, p in set(basic) - eta - eisen) == {2: 13, 3: 13, 5: 14, 7: 2}

    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(['N', 'mask_hex', 'generators', 'index', 'genus', 'paper_prime',
                'status', 'source_N', 'source_mask_hex', 'source_generators', 'proof_prime'])
    for job, row in jobs.items():
        n, m, p = job
        if n in solved:
            result = ['proved for every subgroup', n, '', '', solved[n]]
        elif job in eta:
            result = ['proved by eta quotients', n, hex(m), row['generators'], p]
        elif job in eisen:
            src = next(x for x in basic if x in eisen and covers(x, job))
            if job != src:
                status = 'proved by inclusion'
            elif n == 37 and m.bit_count() == 18:
                status = 'proved by products and theta'
            else:
                status = 'proved by Eisenstein products'
            result = [status, n, hex(src[1]), jobs[src]['generators'], p]
        else:
            top = next(x for x in maximal if covers(x, job))
            source = next(x for x in basic if lifts(x, top))
            assert lifts(source, job) and source not in eta | eisen
            status = 'prove' if job in basic else (
                'follows by inclusion' if n == source[0] else 'follows by level transfer')
            result = [status, source[0], hex(source[1]), jobs[source]['generators'], source[2]]
        w.writerow([n, hex(m), row['generators'], row['index'], row['genus'], p, *result])
    return out.getvalue()


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--check', action='store_true')
    if args.parse_args().check:
        if trace_report() != OUT.read_text():
            raise SystemExit('The trace job report has changed.')
    else:
        OUT.write_text(trace_report())
