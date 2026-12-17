"""Print Lean smoke tests for the two arithmetic certificates.

With --joint, use the actual joint environment. Otherwise extract just the
arithmetic definitions from the companion files for a lightweight check.
No new assumptions or substitute analytic theorems are introduced.
"""

import argparse
from pathlib import Path
import re

GONALITY = Path(__file__).resolve().parents[3] / "companions" / "gonality"


def definitions(module, *names):
    source = (GONALITY / f"SectionEight{module}.lean").read_text()
    for name in names:
        match = re.search(
            rf"^(?:abbrev|def|structure) {name} .*?(?=\n[^ \n]|\n\n|\Z)",
            source,
            re.MULTILINE | re.DOTALL,
        )
        if not match:
            raise ValueError(f"Cannot extract {module}.{name}")
        print(match[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--joint", action="store_true")
    args = parser.parse_args()
    if args.joint:
        print("import SectionEightEisenReduction\nimport SectionEightEisenCycle")
    for label in "AB":
        for part in ["Boundary", "Operators", "Coefficients"]:
            print(f"import SectionEightEisen63{label}{part}")
    print("import SectionEightEisen63Masks")
    print("""namespace Paper60.OggPort.Scan
set_option maxHeartbeats 0
set_option maxRecDepth 10000""")
    if not args.joint:
        definitions("Pairs", "remainingPairs")
        definitions("TraceJobs", "proposedPrimes", "PairCode", "traceJobs")
        definitions("TracePlan", "familyPrimes", "familyLevels", "pendingJobs")
        definitions("TraceMax", "Job", "covers", "maximalJobs")
        definitions("TraceDivisor", "liftsJob", "basicJobs")
        definitions("EtaResults", "etaJobs", "openJobs")
        definitions("EisenReduction", "eisenJobs", "residualJobs")
    for mask in ("0x4490014002800922", "0x6880800180010116"):
        for jobs in ("traceJobs", "residualJobs"):
            print(f"example : ((63,{mask},12),2) ∈ {jobs} := by decide +kernel")
    print("namespace Eisen")
    if not args.joint:
        print("variable {N s : ℕ} [NeZero N]")
        definitions("Eisenstein", "beta", "delta", "fourier")
        definitions("EisenUnit", "Pair", "dilate")
        definitions("EisenForms", "productCoeff", "jet")
        definitions("EisenCycle", "times")
        print("namespace UnitRow")
        definitions("EisenUnit", "offset", "poly", "conv", "Boundary")
        print("end UnitRow")
    print("""example : (jet (N := 63) (s := 144)) = Arithmetic63.jet := rfl
example : (dilate (N := 63) (s := 144)) = Arithmetic63.dilate := rfl""")
    for label, generator in [("A", 11), ("B", 2)]:
        print(f"""namespace Level63{label}
example : ∀ t, e (Arithmetic63.forward t) = times (e t) {generator} ∨
    e (Arithmetic63.forward t) = times (e t) (-{generator}) := rotates
example (i : Fin 12) : UnitRow.Boundary e (w i) :=
  ⟨units, atInfinity i, atZero i⟩
example (i : Fin 12) (n : Fin 97) :
    jet e (w i) n = q i n := expanded i n
example (i : Fin 12) (n : Fin 49) :
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 32) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n := heckeChecked i n
example (i : Fin 12) (n : Fin 49) :
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n := diamondChecked i n
end Level63{label}""")
    print("end Eisen\nend Paper60.OggPort.Scan")
    print("#print axioms Paper60.OggPort.Scan.Eisen.Arithmetic63.cycle")
    for label in "AB":
        for theorem in (
            "valid", "size", "sturm", "degree_bound", "pivots", "traceChecked",
            "generates", "rotates", "weights", "units", "atInfinity", "atZero",
            "heckeChecked", "diamondChecked", "expanded",
        ):
            print(f"#print axioms Paper60.OggPort.Scan.Eisen.Level63{label}.{theorem}")


if __name__ == "__main__":
    main()
