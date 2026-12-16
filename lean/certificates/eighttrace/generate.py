"""Generate and check the 14 new uniform trace certificates in Section 8.

From lean/, python3 -B certificates/eighttrace/generate.py --check
requires SymPy and SageMath. Sage supplies candidates. All the lattice,
linear algebra and Hecke identities are verified again in Lean.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location('inert', ROOT / 'certificates/eightinert/generate.py')
inert = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(inert)

# Level, ramified prime for the quaternion algebra (when used), Hecke prime.
CASES = [(93,3,2), (117,13,2), (125,5,2), (88,11,3), (112,7,3), (160,5,3),
         (200,5,3), (78,13,5), (102,17,5), (114,19,5), (66,11,7), (68,17,7),
         (150,3,7), (90,5,11)]
DEFAULT = inert.theta_data


def theta_data(case):
    n, m, ramified, p = case
    if n not in (125, 200):
        return DEFAULT(case)
    # Reuse the genus search, shell bounds and local isometry certificates.
    source = (inert.BRANDT / 'gen_pizer.sage').read_text()
    if n == 125:
        # Keep a complementary plane to the radical modulo 5.
        source = source.replace('N = p^2', 'N = p^3')
        start = source.index('rad = matrix')
        stop = source.index('G = Ob *')
        source = source[:start] + """
U = matrix(GF(p), Gm).right_kernel().basis_matrix().row_space().complement().basis_matrix()
Ob = (U.change_ring(ZZ).stack(p * identity_matrix(ZZ,4))).row_module(ZZ).basis_matrix()
assert abs(Ob.det()) == p^2
""" + source[stop:]
    else:
        start = source.index('p = int(sys.argv')
        stop = source.index('assert G.det() == N^2')
        source = source[:start] + """
p = int(5); l = int(3); N = int(200); P = p
G = diagonal_matrix(ZZ, [2,2,100,100])
""" + source[stop:]
    source = source.replace('keys = list(pool)', 'keys = sorted(pool)')
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        shutil.copy(inert.BRANDT / 'isocert.sage', folder)
        (folder / 'search.sage').write_text(source)
        subprocess.run(['sage', 'search.sage', str(ramified), str(p)], cwd=folder,
                       check=True, stdout=subprocess.DEVNULL)
        data = json.loads((folder / f'cert_{n}.json').read_text())
    assert (data['M'], data['l']) == (m, p)
    return data


def generate(case):
    n, r, p = case
    code = inert.theta_module((n, n, r, p))
    code = code.replace(f'The common inert prime {p} at level {n}',
                        f'Trace certificate at prime {p} for level {n}')
    if n in (125, 200):
        code = code.replace('come from the Brandt module at 5.',
                            'come from one genus of quaternary forms.')
    if n == 200:
        # Two determinants are normalized completely by simp.
        prefix, suffix = code.split('private def g14 :', 1)
        code = prefix + 'private def g14 :' + suffix.replace('Fin.sum_univ_succ]; rfl)',
                                                            'Fin.sum_univ_succ])')
    return inert.PORT / f'CheckTraceFamily{n}.lean', code


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--check', action='store_true')
    args.add_argument('--jobs', type=int, default=2)
    opts = args.parse_args()
    inert.theta_data = theta_data
    with ThreadPoolExecutor(opts.jobs) as pool:
        for path, code in pool.map(generate, CASES):
            if opts.check:
                if path.read_text() != code:
                    raise SystemExit(f'Certificate changed at {path.name}')
                print('matched', path.name, flush=True)
            else:
                path.write_text(code)
