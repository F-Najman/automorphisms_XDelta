"""Label the remaining Section 8 jobs. Use --lean to print a Lean cross-check."""
import argparse
import csv
import io
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
OUT = HERE / 'open-jobs.csv'


def masks():
    source = (PROJECT / 'vendor/normalizer-lean/NormalizerDelta/Table1.lean').read_text()
    table = re.findall(r'^  row (\d+) (\d+) (\d+) (\d+) ', source, re.M)
    assert len(table) == 42
    rows = {}
    for i, data in enumerate(table):
        n, a, b, c = map(int, data)
        group = {1, n - 1}
        for u in (a, b, c):
            group = {x * pow(u, j, n) % n for x in group for j in range(n)}
        rows[n, sum(1 << x for x in group)] = i
    assert len(rows) == 42
    return rows


def numbers(path, label, pattern):
    text = (PROJECT / path).read_text().split(label, 1)[1]
    return [int(i) for i in re.search(pattern, text)[1].split(', ')]


def report():
    table = masks()
    base = 'companions/ogg-port/'
    levels = numbers('Paper60/X0Batch/Section8a.lean', 'def section8aLevels ', r':= \[([\d, ]+)\]')
    ordinary = {levels[i] for i in numbers(base + 'CheckSectionEightOrdinary.lean',
                                           'def fullIndices ', r':=\s*\{([\d, ]+)\}')}
    proved = numbers(base + 'CheckTableOneGeometric.lean', 'def provedRows ', r':= \{([\d, ]+)\}')
    with (HERE.parent / 'eighttrace/trace-jobs.csv').open() as f:
        traces = {(int(r['N']), int(r['mask_hex'], 16)): r for r in csv.DictReader(f)}
    output = io.StringIO()
    w = csv.writer(output, lineterminator='\n')
    w.writerow(['N', 'mask_hex', 'subgroup_size', 'generators', 'genus', 'job',
                'table1_index', 'prime', 'source_N', 'source_mask_hex'])
    orders, pending = [], []
    with (HERE / 'pairs.csv').open() as f:
        for r in csv.DictReader(f):
            n, m, size = int(r['N']), int(r['mask_hex'], 16), int(r['subgroup_size'])
            job, index, prime, source, mask = '', '', '', '', ''
            if (n, m) in traces:
                t = traces[n, m]
                if t['status'].startswith('proved'):
                    continue
                job = 'trace' if t['status'] == 'prove' else t['status']
                prime, source, mask = t['proof_prime'], t['source_N'], t['source_mask_hex']
            elif r['assignment'] == 'norm difference at 5':
                job, prime = 'norm difference', 5
            else:
                assert r['assignment'] == 'separate argument'
                if size == 2:
                    assert n in {13, 16, 18, 20, 21, 22, 24, 30}
                    continue
                if r['index'] == '1':
                    if n in ordinary:
                        continue
                    job = 'ordinary order'
                else:
                    index = table[n, m]
                    if index in proved:
                        continue
                    job = 'Table 1 order'
                orders.append((n, m, size))
            pending.append((n, m, size))
            w.writerow([n, hex(m), size, r['generators'], r['genus'], job, index, prime, source, mask])
    return output.getvalue(), orders, pending


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--lean', action='store_true')
    args = parser.parse_args()
    text, orders, pending = report()
    if args.lean:
        print('import SectionEightEisenReduction\nopen Paper60.OggPort.Scan')
        print('set_option maxHeartbeats 12800000\nset_option maxRecDepth 14000')
        for name, rows in [('remainingOrders', orders), ('afterEisen', pending)]:
            print(f'example : {name} = {rows} := by decide +kernel')
    elif args.check:
        if OUT.read_text() != text:
            raise SystemExit('Regenerate open-jobs.csv')
    else:
        OUT.write_text(text)
