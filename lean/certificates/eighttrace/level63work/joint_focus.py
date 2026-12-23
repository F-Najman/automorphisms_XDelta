"""Write the private source excerpts used for the focused joint replay.

Run alongside focused.py in an isolated source tree. The normal joint
build needs neither script. Do not mix their objects with full builds.
"""

import argparse
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[3]


def port(name):
    return (ROOT / "companions/ogg-port" / f"{name}.lean").read_text()


def excerpt(text, start, stop):
    return text[text.index(start):text.index(stop, text.index(start))]


def jobs():
    # Keep the actual job lists, trace test, primes and both realizations.
    parts = [
        "import CheckScanCriterion",
        "import Paper60.IndependentWork.GenusEnumeration.Result",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 12800000",
        "set_option maxRecDepth 14000",
        "namespace Paper60.OggPort.Scan",
        "open IndependentWork.GenusEnumeration AlgebraicCurve ModularCurve",
        'local notation "ℚbar" => AlgebraicClosure ℚ',
    ]

    def include(module, names):
        source = (ROOT / "companions/gonality" / f"Section{module}.lean").read_text()
        for name in names.split():
            match = re.search(
                rf"^(?:abbrev|def|theorem) {name} .*?(?=\n[^ \n]|\n\n|\Z)",
                source, re.MULTILINE | re.DOTALL,
            )
            if not match:
                raise ValueError(f"Missing declaration {module}.{name}")
            parts.append(match[0])

    include("ScanModularity", "both")
    include("EightPairs", "remainingPairs")
    include("EightCM", "noCMCertificate withCM")
    include("EightTraceJobs", "proposedPrimes PairCode traceJobs tracePairs traceJobs_spec")
    include("EightTracePlan", "familyPrimes familyLevels pendingJobs")
    include("EightTraceMax", "Job covers maximalJobs")
    include("EightTraceDivisor", "liftsJob basicJobs")
    include("EightEtaResults", "etaJobs openJobs")
    include("EightEisenReduction", "eisenJobs residualJobs")
    parts.extend(["variable {n : ℕ} [NeZero n] {m s p : ℕ}", "omit [NeZero n] in"])
    include("EightTraceJobs", "trace_input TraceTest")
    return "\n".join(parts) + "\nend Paper60.OggPort.Scan\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="private source directory")
    args = parser.parse_args()

    def save(name, text):
        path = args.out / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("x") as f:
            f.write(text)

    # Avoid loading the numerical results for large levels and the
    # classification of exceptional automorphisms into the two local tests.
    cm = (ROOT / "Paper60/SectionSeven/CM.lean").read_text()
    save("Paper60.SectionSeven.CM",
         "import Paper60.CMBridgeWork.DimensionBridge.Result\n"
         "import Paper60.FullScanWork.Genus69\n"
         + excerpt(cm, "import Paper60.IndependentWork.HeckeInclusion", "/-- At squarefree")
         + excerpt(cm, "noncomputable abbrev deltaCharacters", "/-- The numerical deduction")
         + "end Paper60.SectionSeven\n")
    for name in ("CheckRibetRay", "CheckRibetExactLevel", "CheckRibetComplete"):
        text = port(name).replace("import Paper60.SectionSeven.Ribet",
                                  "import Paper60.SectionSeven.CM\n"
                                  "import Paper60.CMBridgeWork.RibetModulus")
        text = re.sub(r"^theorem (?:Reciprocity\.)?sectionSeven .*?\n\n", "",
                      text, flags=re.MULTILINE | re.DOTALL)
        save(name, re.sub(r"^#print axioms .*sectionSeven\n", "", text, flags=re.MULTILINE))

    tests = port("CheckLargeLevelTests")
    tests = tests[:tests.index("/-- The trace branch")]
    tests = tests.replace("import Paper60.SectionSeven.Brandt.Coverage", "import Paper60.Levels")
    tests = tests.replace("open Paper60.CharacterHeckeWork.ResidualTraceAssembly", "")
    save("CheckLargeLevelTests", tests + "\nend\nend Paper60.OggPort\n")
    fourier = port("CheckFourierClassification")
    fourier = fourier[:fourier.index("\n\n", fourier.index("theorem fourier_all_modular_iff"))]
    fourier = re.sub(r"^import Paper60\.(?:Level63|Exceptional|NextCounts).*?\n", "",
                     fourier, flags=re.MULTILINE)
    save("CheckFourierClassification", fourier + "\nend\nend Paper60.OggPort\n")
    save("CheckScanPerDelta", port("CheckScanPerDelta").replace(
        "import CheckScanSmall",
        "import Paper60.FullScanWork.Small69\nimport Paper60.FullScanWork.ScoreSound\n"
        "import Paper60.CharacterHeckeWork.EpsLocalId.Result"))
    table = (ROOT / "Paper60/SectionEight/PointCount.lean").read_text()
    save("Paper60.SectionEight.PointCount",
         "import Paper60.SectionSeven.SmallLevels\n"
         "import Paper60.IndependentWork.GenusEnumeration.Result\n"
         "namespace Paper60.SectionEight\n" + excerpt(table, "def passingTable", "def passingOK")
         + "end Paper60.SectionEight\n")
    save("CheckIntersectionApplications", port("CheckIntersectionApplications").replace(
        "import CheckIntersectionLevels", "import CheckIntersectionComplete\nimport CheckLargeLevelTests"))
    for name, stop in (("CheckDeltaWeight", "theorem perDelta_of_weight"),
                       ("CheckDeltaAdjusted", "theorem cm_of_weight")):
        text = port(name)
        save(name, text[:text.index(stop)] + ("end\n" if name == "CheckDeltaWeight" else "")
             + "end Paper60.OggPort.Scan\n")
    save("CheckEightScan", port("CheckEightScan").replace("import CheckEightUniform\n", ""))
    save("SectionEightEisenReduction", jobs())


if __name__ == "__main__":
    main()
