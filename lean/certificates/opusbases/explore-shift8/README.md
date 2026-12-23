# Exploration material of the 16–17 December 2026 Opus shift (Sage only, not used by Lean)

Copied from the session scratchpad so that it survives. None of these files is read by Lean;
the proved cases have their own generators in `certificates/opusbases/{x38,x44,x45,x54,x81,t1r6,t1r7}`.
See `lean/notes/opus-shift8.md` (section "Open") for the summary. Scripts may refer to their
original scratch paths for intermediate `.sobj` files that were not copied.

* `planequartics/` (Fable 5.2 subagent): canonical models and bound certificates for X₀(34),
  X₀(43), X₀(45) (plane quartics; homology centres via ideal-membership certificates in
  `certs/N{34,43,45}_perm012_chart*.txt`) and X₀(57) (net of quadrics, `n57b.sage`,
  `certs/blocks.txt`); eta-quotient searches (`eta.sage`, `eta_combos.txt`). Bounds
  `#Aut ≤ 4, 2, 36, 4`.
* `genus4-irrational/` (Opus subagent): X₀(38), X₀(44), X₀(61) on quadrics with rulings over
  ℚ(√−3), ℚ(√−2), ℚ(i): split coordinates, `(3, 3)` models (`F_*.txt`), rational branch
  polynomials and Möbius counts modulo primes (`models_data.txt`, `stabmodp*.sage`,
  `splitsearch/split.c`).
* `table1-genus4/` (Opus subagent): Table 1 rows 3–7 (levels 25, 26, 28): models, stabilizers and
  the weight-one Eisenstein routes (`final3.sage`, `final45.sage`, `final67.sage`, `combos.sage`).
