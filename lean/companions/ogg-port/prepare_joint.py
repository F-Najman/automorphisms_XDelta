#!/usr/bin/env python3
"""Stage a separate FLT source tree for importing the Paper 63 gonality theorem.

Run from the prepared FLT pin. Only the import closure used by Paper 60
is staged. The original sources and object files are read-only. Each --patch
is applied to the staged copies of the sources it changes, before the renames.
"""

import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from build_slice import import_graph, module_path


# Each name is introduced in the indicated FLT module. TauCeti exports the
# other declaration of the same name through Paper63AnalyticGonality.
# Only the trace of Frobenius used by the point-count certificates
# imports this FLT module. Smaller replays do not need it.
OPTIONAL_RENAMES = {
    "Definitions.Def_AlgebraicGeometry_SchemeFrobenius": [
        "AlgebraicGeometry.Scheme.frobenius",
        "AlgebraicGeometry.Scheme.frobenius_base",
        "AlgebraicGeometry.Scheme.frobenius_apply",
        "AlgebraicGeometry.Scheme.frobenius_preimage",
        "AlgebraicGeometry.Scheme.frobenius_appTop_apply",
    ],
}

RENAMES = {
    "Definitions.Def_AlgebraicGeometry_ModulesPullbackLocalSection": [
        "AlgebraicGeometry.Scheme.Modules.pullback_hom_ext",
    ],
    "Definitions.Def_AlgebraicGeometry_ModulesSectionsTensor": [
        "AlgebraicGeometry.Scheme.Modules.map_tensorPowSection",
        "AlgebraicGeometry.Scheme.Modules.tensorPowSection",
        "AlgebraicGeometry.Scheme.Modules.tensorPowSection_succ",
        "AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero",
    ],
    "Definitions.Def_EllipticCurve_FunctionFieldPullback": [
        "WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal",
        "WeierstrassCurve.Affine.genericPoint",
        "WeierstrassCurve.Affine.genericX",
        "WeierstrassCurve.Affine.genericY",
        "WeierstrassCurve.Affine.infinite_point",
    ],
    "Definitions.Def_PeriodPair_Uniformization": [
        "PeriodPair.equation_weierstrassP",
        "PeriodPair.weierstrassCurve",
        "PeriodPair.weierstrassCurve_a₁",
        "PeriodPair.weierstrassCurve_a₂",
        "PeriodPair.weierstrassCurve_a₃",
        "PeriodPair.weierstrassCurve_a₄",
        "PeriodPair.weierstrassCurve_a₆",
        "PeriodPair.weierstrassCurve_Δ",
    ],
    "Definitions.Def_WeierstrassCurve_EDSEngine": [
        "WeierstrassCurve.Coeff",
        "WeierstrassCurve.addXYZ_smulEval",
        "WeierstrassCurve.cusp",
        "WeierstrassCurve.dblXYZ_smulEval",
        "WeierstrassCurve.invar",
        "WeierstrassCurve.map_invar",
        "WeierstrassCurve.map_specialize",
        "WeierstrassCurve.map_ψc",
        "WeierstrassCurve.preΨ₄_add_Ψ₂Sq_sq",
        "WeierstrassCurve.preΨ₄_add_ψ₂_pow_four",
        "WeierstrassCurve.smulEval",
        "WeierstrassCurve.specialize",
        "WeierstrassCurve.φ_mul_ψ",
        "WeierstrassCurve.ψc",
        "WeierstrassCurve.ψc_neg",
        "normEDS_mul_complEDS_div",
    ],
    "Definitions.Def_WeierstrassCurve_GenusOnePic0": [
        "WeierstrassCurve.Affine.divisorSum",
    ],
    "Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_mul": [
        "AlgebraicGeometry.Scheme.IdealSheafData.comap_mul",
    ],
    "Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_ideal_comap_of_le": [
        "AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le",
    ],
    "Theorems.Thm_AlgebraicGeometry_Scheme_Modules_tensorPowSection_smul": [
        "AlgebraicGeometry.Scheme.Modules.tensorPowSection_smul",
    ],
    "Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_descendsAlong_surjective_inf_flat_inf_quasiCompact": [
        "AlgebraicGeometry.SmoothOfRelativeDimension.descendsAlong_surjective_inf_flat_inf_quasiCompact",
    ],
    "Theorems.Thm_PresheafOfModules_isMonoidal_inverseImage_W_toPresheaf": [
        "PresheafOfModules.isMonoidal_inverseImage_W_toPresheaf",
    ],
    "Theorems.Thm_WeierstrassCurve_Affine_CoordinateRing_XYIdeal_ne_bot": [
        "WeierstrassCurve.Affine.CoordinateRing.XYIdeal_ne_bot",
    ],
}


def name_pattern(names):
    alternatives = "|".join(map(re.escape, sorted(names, key=len, reverse=True)))
    return re.compile(r"(?<![\w'])(" + alternatives + r")(?![\w'])")


def rewrite(module, original, names):
    if not names:
        return original
    full = name_pattern(names)
    short = name_pattern({n.rsplit(".", 1)[-1] for n in names})
    eds = module == "Definitions.Def_WeierstrassCurve_EDSEngine"

    def rename_line(line):
        if line.startswith("import "):
            return line
        if line.startswith("attribute "):
            return full.sub(r"\1FLT", line)

        def rename(match):
            word = match[0]
            # FLT's generated p2m_open / p2m_export strings also name declarations.
            # Leave unrelated sections, local identifiers and tactics alone.
            if word in {"cusp", "specialize", "Coeff"} and not eds and "p2m_" not in line:
                return word
            if (word == "genericPoint" and not module.endswith("_FunctionFieldPullback")
                    and "p2m_" not in line):
                return word
            if word == "invar" and "lemma invar (s m n" in line:
                return word
            if (word == "descendsAlong_surjective_inf_flat_inf_quasiCompact"
                    and line[:match.start()].endswith("Smooth.")):
                return word
            if word == "comap_mul" and "IdealSheafData" not in line:
                return word
            return word + "FLT"

        return short.sub(rename, line)

    result = "".join(map(rename_line, original.splitlines(keepends=True)))
    if eds:
        # Keep the generated instance name stable in downstream attribute lists.
        result = result.replace(
            "instance : AddGroup (curve⟮Univ.Field⟯)",
            "instance instAddGroupPointFieldBaseChangeMvPolynomialCoeffIntCurve "
            ": AddGroup (curve⟮Univ.Field⟯)",
        )
    return result


def patched_sources(patches):
    """The text of each FLT source changed by the patches, with the patches applied."""
    changed = {}
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(tmp.parent))
        for patch in patches:
            for name in re.findall(r"^\+\+\+ b/(\S+)$", patch.read_text(), re.M):
                if name not in changed:
                    changed[name] = tmp / name
                    changed[name].parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(name, changed[name])
            subprocess.run(["git", "apply", str(patch.resolve())], cwd=tmp, env=env, check=True)
        return {name: path.read_text() for name, path in changed.items()}


def stage(destination, cache, modules, patches=()):
    work = destination.resolve()
    src = work / "src"
    objects = work / "lib" / "lean"
    if src == Path.cwd() or cache.resolve() == objects:
        raise ValueError("Choose a separate directory for the joint build")
    graph = import_graph(modules)
    if missing := RENAMES.keys() - graph.keys():
        raise ValueError(f"Unexpected FLT import closure, missing {sorted(missing)}")
    patched = patched_sources(patches)
    if missing := patched.keys() - {module_path(m, ".lean").as_posix() for m in graph}:
        raise ValueError(f"Patched sources outside the FLT import closure: {sorted(missing)}")
    src.mkdir(parents=True, exist_ok=True)
    shutil.copy2("lean-toolchain", src)
    inherited = defaultdict(set)
    changed = 0
    for module in TopologicalSorter(graph).static_order():
        names = inherited[module]
        names.update(RENAMES.get(module, []))
        names.update(OPTIONAL_RENAMES.get(module, []))
        for dep in graph[module]:
            names.update(inherited[dep])
        path = module_path(module, ".lean")
        original = path.read_text()
        text = rewrite(module, patched.get(path.as_posix(), original), names)
        output = src / path
        output.parent.mkdir(parents=True, exist_ok=True)
        changed += text != original
        if not output.exists() or output.read_text() != text:
            if output.exists() or text != original:
                output.write_text(text)
            else:
                shutil.copy2(path, output)
        # Reuse only modules outside the dependency closure of renamed
        # declarations. build_slice also checks source and dependency times.
        if not names and path.as_posix() not in patched:
            obj = module_path(module, ".olean")
            target = objects / obj
            if not target.exists() and (cache / obj).is_file():
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(cache / obj, target)
    print(f"Staged {len(graph)} modules, with name changes or patches in {changed} sources.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("cache", type=Path)
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--patch", type=Path, action="append", default=[],
                        help="FLT compatibility patch for the staged sources (repeatable)")
    args = parser.parse_args()
    stage(args.destination, args.cache, args.modules, args.patch)
