"""Reproduce the Section 8 common inert-prime certificates.

From lean/, use python3 -B certificates/eightinert/generate.py with SymPy
and SageMath available. With --check, compare without writing any files.
Only the aggregate, Eta and the numbered Brandt modules are generated.
The base checker and the four-dimensional calculation at 121 are handwritten.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from math import lcm
from pathlib import Path
import re
import shutil
import subprocess
import sys
import textwrap
from tempfile import TemporaryDirectory

from sympy import Matrix, divisors, factorint

ROOT = Path(__file__).resolve().parents[2]
BRANDT = ROOT / "scripts" / "brandt"
PORT = ROOT / "companions" / "ogg-port"
sys.dont_write_bytecode = True
sys.path.insert(0, str(BRANDT))
sys.path.insert(0, str(ROOT / "certificates" / "residual"))
from gen_lean import mat, qmat, vec
import generate as residual

# Target level, source level, ramified prime, Hecke prime.
LEVELS = [
    (41, 41, 41, 2),
    (46, 46, 23, 5),
    (51, 51, 17, 2),
    (52, 26, 2, 3),
    (53, 53, 53, 3),
    (58, 58, 29, 3),
    (65, 65, 5, 2),
    (67, 67, 67, 2),
    (71, 71, 71, 7),
    (73, 73, 73, 2),
    (74, 37, 37, 3),
    (76, 76, 19, 3),
    (79, 79, 79, 3),
    (82, 82, 41, 3),
    (85, 85, 5, 2),
    (86, 43, 43, 5),
    (87, 87, 3, 5),
    (89, 89, 89, 2),
    (91, 91, 7, 3),
    (92, 92, 23, 7),
    (97, 97, 97, 2),
    (101, 101, 101, 2),
    (103, 103, 103, 3),
    (107, 107, 107, 2),
    (109, 109, 109, 2),
    (111, 111, 37, 11),
    (113, 113, 113, 2),
    (116, 116, 29, 7),
    (122, 61, 61, 3),
    (126, 63, 7, 5),
    (127, 127, 127, 3),
    (129, 43, 43, 2),
    (131, 131, 131, 2),
    (133, 133, 7, 3),
    (137, 137, 137, 2),
    (139, 139, 139, 2),
    (145, 29, 29, 2),
    (146, 73, 73, 3),
    (147, 147, 3, 5),
    (149, 149, 149, 2),
    (151, 151, 151, 3),
    (153, 51, 3, 2),
    (157, 157, 157, 2),
    (161, 161, 7, 5),
    (162, 162, 2, 5),
    (163, 163, 163, 2),
    (166, 83, 83, 5),
    (167, 167, 167, 5),
    (169, 169, 13, 2),
    (170, 34, 17, 7),
    (171, 57, 3, 2),
    (172, 43, 43, 3),
    (173, 173, 173, 2),
    (178, 89, 89, 3),
    (179, 179, 179, 2),
    (181, 181, 181, 2),
    (183, 61, 61, 5),
    (186, 93, 31, 11),
    (187, 187, 11, 2),
    (189, 189, 7, 5),
    (191, 191, 191, 7),
    (193, 193, 193, 2),
    (194, 97, 97, 3),
    (196, 98, 2, 3),
    (197, 197, 197, 2),
    (199, 199, 199, 3),
]

# At these targets, the same source and prime work with new degeneracy maps.
EXTRAS = {52: [130, 182], 74: [185]}
# The following bounds transfer along divisibility without new forms.
TRANSFERS = [(106, 53), (123, 41), (142, 71), (148, 74), (184, 92)]
ETA = {
    (11, 2): [99], (23, 5): [138], (47, 5): [94, 141],
    (59, 2): [59, 177], (62, 3): [62, 124], (83, 2): [83],
    (87, 5): [174], (134, 3): [134], (158, 3): [158],
}


def theta_data(level):
    """Reuse the Section 7 lattice search at the requested source."""
    n, m, ramified, p = level
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        if n == 169:
            # Three theta differences and their images by T₂ span a stable
            # six-dimensional subspace. This requires twice as many shells.
            script = "gen_pizer.sage"
            shutil.copy(BRANDT / "isocert.sage", folder)
            search = (BRANDT / script).read_text()
            search = search.replace("keys = list(pool)", "keys = sorted(pool)")
            search = search.replace("T0 = l * bound", "T0 = 2 * l * bound")
            search = search.replace("    Mf = matrix", """    f += [[hecke(row, n) for n in range(T // 2 + 1)] for row in f]
    s = len(f)
    Mf = matrix""")
            search = search.replace("Tneed = max(l * bound, max(degrees))", "Tneed = T0")
            (folder / script).write_text(search)
            args = [ramified, p]
        elif ramified == m:
            script = "gen_data.sage"
            shutil.copy(BRANDT / script, folder)
            args = [n, m, p]
        else:
            script = "gen_eich.sage"
            shutil.copy(BRANDT / "isocert.sage", folder)
            # Strictness can require several copies. The target-level
            # certificate below checks it after computing degeneracy maps.
            search = (BRANDT / script).read_text()
            search = search.replace("assert trace > (l + 1)^2 * dA^2", "assert trace > 0")
            (folder / script).write_text(search)
            args = [m, ramified, p]
        subprocess.run(["sage", script, *map(str, args)], cwd=folder, check=True,
                       stdout=subprocess.DEVNULL)
        data = json.loads((folder / f"cert_{n if n == 169 else args[0]}.json").read_text())
    assert (data["M"], data["l"]) == (m, p)
    return data


def raised(n, m, p, s, limit, coefficients, trace, dA):
    """Clear denominators in a left inverse of the coefficient matrix."""
    k = int((p + 1)**2 // trace) + 1
    ds = divisors(n // m)[:k]
    assert len(ds) == k and k * trace > (p + 1)**2
    R = Matrix([[row[b // d] if b % d == 0 else 0 for b in range(limit + 1)]
                for d in ds for row in coefficients])
    cols = R.rref()[1]
    assert len(cols) == k*s, (n, k, s, cols)
    W = R[:, cols].T.inv()
    scale = lcm(*(x.q for x in W))
    W *= scale
    w = vec(vec(vec(W.row(i*s+j)) for j in range(s)) for i in range(k))
    return f"""theorem strictTrace{n} : StrictTraceDelta {n} {p} := by
  intro _ _
  let ds : Fin {k} → ℕ := {vec(ds)}
  let degrees : Fin {s*k} → ℕ := {vec(cols)}
  let leftInverse : Fin {k} → Fin {s} → Fin {s*k} → ℤ :=
    {w}
  exact fixedTrace_of_degeneracy_scaled (N := {n}) (M := {m}) (p := {p}) (B := {limit})
    (by decide) (by decide) family q coeff_family A (d := {dA}) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := {scale})
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace{n}
"""


def theta_module(level):
    n = level[0]
    d = theta_data(level)
    m, p, T, bound = d['M'], d['l'], d['T'], d['bound']
    h = len(d['certs'])
    s = h - 1
    L = 'L' if 'isos' in d else ''
    ctype = 'CountedLevelGram' if L else 'CountedGram'
    cons = 'checkedGram' if L else 'checkedPrimeGram <| checkedGram'
    src = f"""import CheckEightInertBase

/-! # The common inert prime {p} at level {n}

The lattice data at level {m} come from the Brandt module at {d.get('P',m)}.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight{n}

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

"""
    if not L:
        src += f'local instance : Fact (Nat.Prime {m}) := ⟨by decide⟩\n\n'
    for i, c in enumerate(d['certs']):
        src += f"""private def g{i} : {ctype} {m} {T} :=
  {cons}
    {mat(c['G'])}
    {mat(c['H'])}
    {qmat(c['U'])}
    {vec(c['D'])} {vec(c['B'])}
    {c['counts'][:T+1]}
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

"""
    src += f"private def grams : Fin {h} → {ctype} {m} {T} := {vec('g'+str(j) for j in range(h))}\n\n"
    if L:
        for i, iso in enumerate(d['isos']):
            src += f"""private def iso{i} : IsoCert g0.G g{i+1}.G {m} where
"""
            for key, name in [('U','U'),('V','V'),('Y','Y'),('E1','E₁'),('E2','E₂')]:
                src += f"  {name} := {mat(iso[key])}\n"
            src += "  quad := by decide +kernel\n  inv₁ := by decide +kernel\n  inv₂ := by decide +kernel\n\n"
        src += f"private def isos : (i : Fin {s}) → IsoCert (grams 0).G (grams i.succ).G {m}\n"
        for i in range(s):
            src += f"  | ⟨{i}, _⟩ => iso{i}\n"
        src += f"  | ⟨k + {s}, h⟩ => absurd h (by omega)\n\n"
    if n == 169:
        s = 6
        T //= 2
        src += f"""-- Three theta differences together with their T₂ images.
private def index : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]
private def word : Fin 6 → List ℕ := ![[], [], [], [2], [2], [2]]

private noncomputable def family (i : Fin 6) : SH (Gamma0 169) :=
  heckeWord (word i) (thetaDiffL (grams (index i).succ) (grams 0) (isos (index i)))

private def q (i : Fin 6) : ℕ → ℤ :=
  heckeWordCoefficient (word i) (countDiffL (grams (index i).succ) (grams 0))

private theorem coeff_family (i : Fin 6) (n : ℕ) (hn : n ≤ {T}) :
    coeffLin 169 n (family i) = (q i n : ℂ) := by
  have hw : ∀ j, (word j).prod ≤ 2 := by decide
  have hp : ∀ j, ∀ l ∈ word j, Nat.Prime l ∧ Nat.Coprime l 169 := by decide +kernel
  exact coeff_heckeWord (bound := {2*T}) (word i) _ _
    (fun _ h ↦ coeffLin_thetaDiffL _ _ (isos (index i)) h) (hp i) n
    ((Nat.mul_le_mul hn (hw i)).trans (by decide))

"""
    else:
        src += f"""private noncomputable def family (i : Fin {s}) : SH (Gamma0 {m}) :=
  thetaDiff{L} (grams i.succ) (grams 0){' (isos i)' if L else ''}

private def q (i : Fin {s}) : ℕ → ℤ := countDiff{L} (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin {s}) (n : ℕ) (hn : n ≤ {T}) :
    coeffLin {m} n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff{L} _ _ {'_ ' if L else ''}hn

"""
    src += f"""private def A : Matrix (Fin {s}) (Fin {s}) ℤ :=
  {mat(d['A'])}

private theorem sturm : (Gamma0 {m}).index ≤ 6 * {bound} := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin {s}, ∀ n : Fin ({bound} + 1),
    (({d['dA']} : ℕ) : ℤ) * heckeCoefficient {p} (q i) n = ∑ j : Fin {s}, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 {m} {p} (family i) = ∑ j : Fin {s},
      ((A j i : ℂ) / (({d['dA']} : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

"""
    counts = [c["counts"] for c in d["certs"]]
    A = Matrix(d["A"])
    trace = (A*A).trace() / d["dA"]**2
    coefficients = [[a-b for a,b in zip(row, counts[0])] for row in counts[1:]]
    if n == 169:
        coefficients += [residual.hecke_coefficients(2, row) for row in coefficients]
        src = src.replace("Brandt module at 13", "genus of the Pizer order at 13")
    for j in [n] + EXTRAS.get(n, []):
        src += raised(j, m, p, s, T, coefficients, trace, d["dA"]) + "\n"
    return src + f"end Paper60.SectionSeven.Brandt.Eight{n}\n"


def eta_module(folder):
    """Change target levels in the earlier integral action certificates."""
    residual.OUTPUT = folder
    labels = []
    src = '''
/-! # Reuse §7 eta-quotient families at smaller target levels

Only the degeneracy divisors and the independent coefficient columns
change. The Hecke identities are the original ones.
-/

namespace Paper60.SectionSeven.Residual

open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 10000
'''
    for key, ns in ETA.items():
        m, p = key
        name = f"Source{m}T{p}"
        if m == 134:
            # One copy was already enough in the earlier proof at 268.
            body = (ROOT / "Paper60/SectionSeven/ExtraSource134T3.lean").read_text()
            body = body.replace("strictTrace268 : HasStrictTrace 268", "strictTrace134 : HasStrictTrace 134")
            prefix = "Extra"
        else:
            if key in residual.SOURCES:
                exps, weights, _ = residual.SOURCES[key]
                words = None
            elif key in residual.WORD_SOURCES:
                exps, weights = [(2, 2)], None
                words = residual.WORD_SOURCES[key][0]
            else:
                exp, words, _ = residual.COMPOSITE_WORD_SOURCES[key]
                exps, weights = [exp], None
            residual.certificates(m, p, exps, weights, ns, words=words)
            body = (folder / f"Residual{name}.lean").read_text()
            prefix = "Residual"
        file = f"Paper60.SectionSeven.{prefix}{name}"
        labels.append("import " + file)
        proof = body.split("theorem strictTrace", 1)[1].split("end Paper60")[0]
        proof = 'theorem strictTrace' + proof
        proof=re.sub(r'HasStrictTrace (\d+) := by',lambda z:f'StrictTraceDelta {z[1]} {p} := by\n  intro _ _',proof)
        proof = proof.replace('strictTrace_of_degeneracy (M', 'fixedTrace_of_degeneracy_scaled (M')
        proof = proof.replace('coeff_family A action', 'coeff_family A (d := 1) (by decide)\n    (by simpa using action)')
        for n in ns:
            proof = proof.replace('scaled (M',f'scaled (N := {n}) (M',1)
        src += f"""
namespace {name}
open private action family coeff_family q A from {file}

{proof}"""+''.join(f'#print axioms strictTrace{n}\n' for n in ns)+f'\nend {name}\n'
    return "import CheckEightInertBase\n" + "\n".join(labels) + "\n" + src + "\nend Paper60.SectionSeven.Residual\n"


def render(levels):
    witnesses = {}
    for (m, p), ns in ETA.items():
        for n in ns:
            witnesses[n] = (p,f'Residual.Source{m}T{p}.strictTrace{n}')
    witnesses[121] = (2,'Residual.Source121T3.strictTrace121')
    for n, _, _, p in levels:
        for j in [n] + EXTRAS.get(n, []):
            assert j not in witnesses
            witnesses[j] = (p,f'Brandt.Eight{n}.strictTrace{j}')
    for n, m in TRANSFERS:
        assert m in witnesses
        p, t = witnesses[m]
        assert n not in witnesses
        witnesses[n] = (p,f'(strictTraceDelta_of_dvd (by decide : {m} ∣ {n}) (by decide) {t})')
    ns = sorted(witnesses)
    ls = textwrap.fill(str(ns),width=94,initial_indent='  ',subsequent_indent='    ')
    alts = textwrap.fill(' | '.join(['rfl']*len(ns)),width=84,initial_indent='    ',subsequent_indent='    ')
    src = 'import CheckScanAllInert\nimport Paper60.SectionSeven.TraceTransfer\nimport CheckEightInertEta\nimport CheckEightInert121\n'
    src += ''.join(f'import CheckEightInert{n}\n' for n, _, _, _ in levels)
    src += f"""
/-! # Common inert primes at levels 13 through 200

Each witness works for every signed subgroup. The trace lower bound is
proved on an explicit invariant space for Γ₀, and the same prime kills
the CM contribution by `cm_norm_zero_all`. This list certifies successful
levels and makes no assertion about the others.

Generated by `certificates/eightinert/generate.py`.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan
open Paper60.SectionSeven Paper60.CharacterHeckeWork.ResidualTraceAssembly

def eightInert : List ℕ :=
{ls}

theorem eightInert_nodup : eightInert.Nodup := by decide +kernel

theorem eightInert_length : eightInert.length = {len(ns)} := by decide +kernel

theorem eightInert_witness {{N : ℕ}} (hm : N ∈ eightInert) :
    ∃ (ℓ : ℕ) (fs : List (ℕ × ℕ)), ℓ.Prime ∧ ¬ ℓ ∣ N ∧ allInert N ℓ fs ∧ StrictTraceDelta N ℓ := by
  simp only [eightInert, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with
{alts}
"""
    for n in ns:
        p, t = witnesses[n]
        fs = str(sorted(factorint(n).items()))
        src += f'  · exact ⟨{p}, {fs}, by decide, by decide, by decide +kernel,\n      {t}⟩\n'
    src += '''
#print axioms eightInert_nodup
#print axioms eightInert_length
#print axioms eightInert_witness

end Paper60.OggPort.Scan
'''
    return src


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()

    def emit(suffix, text):
        path = PORT / f"CheckEightInert{suffix}.lean"
        if args.check:
            if path.read_text() != text:
                raise ValueError(f"{path.name} differs from regenerated certificate")
        else:
            path.write_text(text)

    def theta(level):
        emit(level[0], theta_module(level))

    with TemporaryDirectory() as tmp:
        emit("Eta", eta_module(Path(tmp)))
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(theta, LEVELS))
    emit("", render(LEVELS))


if __name__ == "__main__":
    main()
