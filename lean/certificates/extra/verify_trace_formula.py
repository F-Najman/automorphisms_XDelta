"""Cross-check the arithmetic trace rows against two Hecke matrix computations.

Run with sage -python certificates/extra/verify_trace_formula.py from lean/.
Use PARI cusp forms and Sage's plus cuspidal modular symbols at Gamma_0(N).
The Lean arithmetic check independently evaluates the scaled Popa expression.
"""

import ast
from pathlib import Path
import re

from sage.all import ModularSymbols, pari, prime_range


section = Path(__file__).resolve().parents[2] / "Paper60" / "SectionSeven"


def read_list(module, declaration, result_type):
    """Read an explicit finite list, failing if the declaration's shape changes."""
    source = (section / f"{module}.lean").read_text()
    pattern = rf"def {declaration} : List {re.escape(result_type)} :=\s*(\[[^]]+\])"
    match = re.search(pattern, source)
    if match is None:
        raise ValueError(f"No finite list for {module}.{declaration}")
    return ast.literal_eval(match.group(1))


def main():
    rows = read_list("ResidualTraceFormula", "traceRows", "(ℕ × ℤ × ℤ)")
    # Reconstruct the successive exclusions in the Lean coverage modules.
    outstanding = read_list("SmallLevels", "smallLevelExceptionsIndexOne", "ℕ")
    medium = set(read_list("Reduction", "mediumTraceLevels", "ℕ"))
    medium.update(read_list("ExtraTrace", "extraTraceLevels", "ℕ"))
    residual = set(read_list("ResidualTrace", "residualTraceLevels", "ℕ"))
    wide = set(read_list("ExtraCoverage", "wideTraceLevels", "ℕ"))
    expected = [n for n in outstanding if n not in medium | residual | wide and n % 222]
    assert [level for level, _, _ in rows] == expected
    assert len(rows) == 40

    for level, dimension, square_trace in rows:
        prime = next(p for p in prime_range(2, 6) if level % p != 0)
        cusp_space = pari.mfinit([level, 2], 1)
        hecke = pari.mfheckemat(cusp_space, prime)
        assert int(pari.mfdim(cusp_space)) == dimension, (level, dimension)
        assert int((hecke * hecke).trace()) == square_trace, (level, prime, square_trace)
        symbols = ModularSymbols(level, weight=2, sign=1).cuspidal_subspace()
        symbol_hecke = symbols.hecke_matrix(prime)
        assert symbols.dimension() == dimension, (level, dimension)
        assert (symbol_hecke * symbol_hecke).trace() == square_trace, (level, prime, square_trace)
        assert square_trace > (prime + 1) ** 2, (level, prime)

    print(f"Checked {len(rows)} residual levels against cusp forms and modular symbols.")


if __name__ == "__main__":
    main()
