"""Reproduce the two integer matrices in Check69Hecke.lean from the X69 data.

Pass the directory containing Data.lean and RankData.lean as an optional
argument. The file Check69Hecke.lean independently checks the actions, traces
and polynomial identities in the Lean kernel.
"""
import argparse
import ast
from pathlib import Path
import re


def recover_matrices(directory: Path):
    data = (directory / "Data.lean").read_text()
    rank = (directory / "RankData.lean").read_text()
    packed = {
        int(i): (int(width), int(value, 16))
        for i, width, value in re.findall(
            r"def jy(\d+) : ℕ → ℤ := \(decode (\d+) (0x[0-9a-f]+)\)", data
        )
    }

    def coeff(i, n):
        width, value = packed[i]
        return (value >> (n * width)) % (1 << width) - (1 << (width - 1))

    def array(name):
        line = re.search(rf"def {name} .*?:= (.+)\n", rank)
        return ast.literal_eval(line[1].replace("!", ""))

    samples = array("ySample")
    inverse = array("yInv")
    for p in (17, 41):
        rows = []
        for j in range(7):
            row = []
            for i in range(7):
                # yInv is four times the inverse sample matrix.
                entry = sum(coeff(i, p * n) * inverse[k][j] for k, n in enumerate(samples))
                quotient, remainder = divmod(entry, 4)
                if remainder:
                    raise ValueError(f"T{p} has nonintegral entry at ({j}, {i})")
                row.append(quotient)
            rows.append(", ".join(map(str, row)))
        yield f"private def M{p} : Mat ℤ := !![\n  " + ";\n  ".join(rows) + "]"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory",
        type=Path,
        nargs="?",
        default=Path(__file__).resolve().parents[3] / "Paper60/OpusBases/X69",
    )
    fragment = "\n\n".join(recover_matrices(parser.parse_args().directory))
    print(fragment)
    proof = Path(__file__).resolve().parents[3] / "companions/ogg-port/Check69Hecke.lean"
    if fragment not in proof.read_text():
        raise SystemExit("Generated matrices differ from Check69Hecke.lean")
