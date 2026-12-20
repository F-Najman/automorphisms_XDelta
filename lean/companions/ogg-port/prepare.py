#!/usr/bin/env python3
"""Configure a separate FLT checkout to reuse a built Paper 60 Mathlib pin."""

import argparse
import json
from pathlib import Path
import subprocess


FLT_REV = "6e837e75355538c7f80bab5b956861e86c4eacc2"
FLT_MATHLIB_REV = "db584cd6d46c92f209a44c0f1c829460d327499d"
PAPER60_MATHLIB_REV = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"


def git_output(checkout, *args):
    return subprocess.check_output(["git", "-C", str(checkout), *args], text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("flt_checkout", type=Path)
    parser.add_argument("paper60_build", type=Path)
    args = parser.parse_args()
    flt = args.flt_checkout.resolve()
    paper60 = args.paper60_build.resolve()
    if git_output(flt, "rev-parse", "HEAD").strip() != FLT_REV:
        parser.error(f"the separate FLT checkout must be at {FLT_REV}")

    manifest = json.loads((paper60 / "lake-manifest.json").read_text())
    dependencies = [
        entry for entry in manifest["packages"]
        if entry["name"] not in {"TauCeti", "NormalizerLean"}
    ]
    mathlib = next(entry for entry in dependencies if entry["name"] == "mathlib")
    if mathlib["rev"] != PAPER60_MATHLIB_REV:
        parser.error(f"the Paper 60 Mathlib cache must use {PAPER60_MATHLIB_REV}")
    mathlib.update(inputRev=PAPER60_MATHLIB_REV, inherited=False)
    manifest.update(name="flt_e2e", packages=dependencies)

    packages = flt / manifest["packagesDir"]
    for entry in dependencies:
        name = entry["name"]
        source = (paper60 / manifest["packagesDir"] / name).resolve(strict=True)
        if name == "mathlib" and git_output(source, "rev-parse", "HEAD").strip() != PAPER60_MATHLIB_REV:
            parser.error(f"Mathlib checkout {source} does not match the manifest")
        link = packages / name
        if link.is_symlink() and link.resolve() == source:
            continue
        link.parent.mkdir(parents=True, exist_ok=True)
        link.symlink_to(source, target_is_directory=True)

    (flt / "lean-toolchain").write_bytes((paper60 / "lean-toolchain").read_bytes())
    config = git_output(flt, "show", "HEAD:lakefile.lean")
    config = config.replace(FLT_MATHLIB_REV, PAPER60_MATHLIB_REV)
    config = config.replace("mathlib4.git", "mathlib4")
    (flt / "lakefile.lean").write_text(config)
    (flt / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")

    base_patch = Path(__file__).with_name("flt-lean-4.37.patch")
    newform_patch = Path(__file__).with_name("flt-newform-lean-4.37.patch")
    intermediate_hecke_patch = Path(__file__).with_name("flt-intermediate-hecke-lean-4.37.patch")

    arithmetic_oldforms_patch = Path(__file__).with_name("flt-arithmetic-oldforms-lean-4.37.patch")

    inertia_patch = Path(__file__).with_name("flt-inertia-lean-4.37.patch")

    ordinary_patch = Path(__file__).with_name("flt-ordinary-lean-4.37.patch")
    ribet_patch = Path(__file__).with_name("flt-ribet-lean-4.37.patch")

    specialization_patch = Path(__file__).with_name("flt-specialization-lean-4.37.patch")
    nebentypus_patch = Path(__file__).with_name("flt-nebentypus-lean-4.37.patch")
    special_tate_patch = Path(__file__).with_name("flt-special-tate-lean-4.37.patch")

    x84_patch = Path(__file__).with_name("flt-x84-lean-4.37.patch")

    def applied(patch):
        return subprocess.run(
            ["git", "-C", str(flt), "apply", "--reverse", "--check", str(patch)],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        ).returncode == 0

    # The newform patch updates a utility hunk from the first patch. Check the
    # last patch first so replaying preparation accepts an already updated tree.
    if not applied(newform_patch):
        if not applied(base_patch):
            subprocess.run(["git", "-C", str(flt), "apply", str(base_patch)], check=True)
        subprocess.run(["git", "-C", str(flt), "apply", str(newform_patch)], check=True)
    if not applied(intermediate_hecke_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(intermediate_hecke_patch)], check=True)
    if not applied(arithmetic_oldforms_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(arithmetic_oldforms_patch)], check=True)
    if not applied(inertia_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(inertia_patch)], check=True)
    if not applied(ordinary_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(ordinary_patch)], check=True)
    if not applied(ribet_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(ribet_patch)], check=True)
    if not applied(specialization_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(specialization_patch)], check=True)
    if not applied(special_tate_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(special_tate_patch)], check=True)
    if not applied(nebentypus_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(nebentypus_patch)], check=True)
    if not applied(x84_patch):
        subprocess.run(["git", "-C", str(flt), "apply", str(x84_patch)], check=True)


if __name__ == "__main__":
    main()
