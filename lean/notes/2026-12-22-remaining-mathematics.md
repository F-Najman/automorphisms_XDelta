# Table 2, Lemma 10.3, the §§7–8 and §10 counts and Remarks 8.1, 8.3 and 9.3 (22 December 2026)

This revision adds 48 modules to [companions/moduli](../companions/moduli) on the branch
`claude/paper60-integrate-w4`. It builds on the frozen release `f993d2f` of `claude/paper60-integrate-w3`
([record](2026-12-22-moduli-integration.md)) and changes nothing that the release proves.

## Source

The modules come from the package `~/paper60-work/remaining-math` (FINAL.md sha256 `fafdd2c2640a7c33…`).
The session "Formalizaztion 2" (Claude Opus 5.5) coordinated three Claude Opus 5.5 workers on 22 December,
17:33–20:40. The queue was Codex's release review (`Paper60-Release-Review/README.md` in
`~/Documents/Codex/2026-12-19/3-2/outputs`). The workers checked the statements against the manuscript
`~/overleaf_automorphisms_X1/main.tex` at `fd7834f`. The package was built against Codex's prepared libraries,
not against the joint objects of this repository.

`/data/fnajman/paper60-w3/integrate-rm.sh` checked the package's `SHA256SUMS` (49 sources) and copied the
modules of `integrated/MODULES` into `companions/moduli`. It made three changes:

* It omits `RMSec7PD4608`. That module reads two private constants of Codex's `PDLevel4608` through
  `mkConst` of their internal names. The kernel accepts this, but it breaks whenever `PDLevel4608` changes.
  Only `RMAll` imported it. The omitted result is `Paper60.RMSec7.fails_4608_iff`: the two genus-1409
  subgroups at N = 4608 are exactly the failures of Proposition 6.10 at that level (main.tex l. 533).
  The two subgroups and their genus remain (`subgroup_4608_a`, `subgroup_4608_b`). Making the two
  declarations of `PDLevel4608` public would allow the module back.
* `RMAll` drops that import and its `#print axioms` line, and its docstring says so.
* `Paper60Moduli` imports `RMAll`.

[RMEndpoints](../companions/moduli/audit/RMEndpoints.lean) collects the 106 distinct `#print axioms` lines
of the 48 modules, with fully qualified names taken from the build logs.

`replay-joint.sh` now also passes the `NormalizerDelta` and `NormalizerLean` imports of the companions to
`lake build`. The new modules import ten such modules directly. The Paper60 library imports them too,
but a cold build of its default target need not build all of them.

## Results

The line numbers refer to `fd7834f`.

| Item | Declarations | Status |
|---|---|---|
| Table 2, all 28 rows (ll. 682–684, 750, 839–860) | `Paper60.RMTable2.table2`, `table2_marked`, `isTable2Curve_iff`, `card_table2Curves`, `index_mul_sDelta_all`, `hDeltaCount_sum` | Proved. Every column: −1 ∈ Δ, genus ≥ 2, level not in {37, 63, 108}, not exceptional, i_Δ, i_Δ·s_Δ, the order of the automorphism group, all automorphisms modular, Nor ⊄ Nor₀. Also on every marked rational model. Exhaustive: for N ≤ 200 these are exactly the 28 curves. 58 curves have h_Δ ≠ h(N). Printed rows 18/19 (N = 175) and 23/24 (N = 200) are swapped in Lean (`printedIndex`). |
| Lemma 10.3 (ll. 733–745) | `Paper60.RMLemma103.lemma_10_3` | Proved for arbitrary h, with both prime-power congruences. Mathlib only. |
| The count 4397 (l. 796) | `Paper60.RMCount400.result_400` | Proved: ∑_{N ≤ 400} of the number of Δ ∋ −1 with genus ≥ 2 is 4397 (0 for N ≤ 12, 1449 for 13–200, 2948 for 201–400 from 200 kernel certificates). The other claims of that sentence follow from the general normalizer theorems. |
| Scan statistics (ll. 574–585) | `Paper60.RMScan.count_1449`, `count_1362`, `levels_37_63_108`, `not_prop41_of_exceptional`, `printed_no_gonality` | 1449 curves of genus ≥ 2; at least 1362 satisfy Proposition 4.1; the printed 87 are 37 + 8 + 42; the five exceptional curves satisfy it at no prime. |
| §7 numbers | `Paper60.RMSec7.*` | Proposition 6.9 list, Proposition 7.1 a)–c) for every Δ, the lists of 22 and 113 levels, Lemma 7.2 with its 105 values, 2743, the remark (6 exceptions, 19 levels), g(X₀(6912)) = 1081, the two index-2 subgroups of genus 1409 at 4608. |
| Remark 8.3 | `Paper60.RMRemark83.remark83_level128` | Centralizers of orders 128 and 32, as printed. |
| Remark 9.3 | `Paper60.RMRemark93.remark93_reduction`, `Paper60.RMRemark93Fricke.remark93_marked_cusps` | Order 21 modulo every prime ℓ ≠ 37; on the marked curve through the Fricke map. |
| Remark 8.1 | `Paper60.RMRemark81.conj_49`, `conj_50`, `aut_49_50` | The conjugations to ±Γ(7) and ±(Γ(5) ∩ Γ₀(2)); genus 3 with 168 and genus 4 with 120 automorphisms, all modular. |
| Smaller claims | `Paper60.RMMisc.*` | Remarks 9.2 and 10.7 on the marked curves; introduction ll. 110, 112, 128; §10 l. 686. |

## Not proved

1. The paper's bounded search failed on the printed 87 curves. Lean certifies this only for the gonality
   branch c). The trace branches a) and b) rest on the Magma logs; they would need certified bases of
   S₂(N, χ). Proposition 4.1 is proved impossible only for the five exceptional curves. Theorem 1.1 does
   not depend on this: the §8 classification treats the 87 curves.
2. The CM bounds 236 (X₀(6912)), 392 and 428 (the two subgroups at 4608) are Magma computations. Lean
   proves g_cm(X₀(6912)) ≤ 508, which the package reports as sufficient.
3. The trace example at N = 25 (l. 517) is checked only in Sage.
4. Remark 9.3 on the marked curve is proved in Pic⁰ of the function field under the twisted Galois action,
   not for Pic⁰ of the scheme.
5. Remark 8.1 does not identify the curves as the Klein quartic and Bring's curve.
6. Without `RMSec7PD4608`: the identification of the two subgroups at 4608 with the Proposition 6.10
   failures (see above).

## Checks

All runs used the private copies in `/data/fnajman/paper60-w3` (`run-w3.sh N`), alongside the cold replay
of `f993d2f`.

* `run-w3.sh 6` (23:01–23:23): lake built 15 further library modules that the new imports need (nine in
  `NearHurwitzWork`, two in `FullLevel`, four others). The companion stage built the 48 modules and
  `Paper60Moduli` (49 built, 1,176 up to date, 0 failed). Each module's log has as many reports as the
  module has `#print axioms` lines (194 in all). All 6,687 axiom reports use only `propext`,
  `Classical.choice` and `Quot.sound`.
* `run-w3.sh 7` (23:23–23:25) with `audit/RMEndpoints.lean`: 106 reports verified there; 6,793 in all,
  all standard.
* `leanchecker -v` (23:27–23:41, four at a time, `/data/fnajman/paper60-w3/logs/leanchecker-rm/`) passed
  on the 48 modules and `Paper60Moduli`. The longest took 603 s (`RMCount400*`). `RMEndpoints` has no
  object to replay: `verify-full.py` runs the audit files without keeping one.
* `run-w3.sh 8` (23:42–23:45) rebuilt `RMAll` after a docstring change, and `Paper60Moduli`
  (2 built, 1,223 up to date): 6,793 reports, all standard. `leanchecker -v` passed on both again
  (`logs/leanchecker-rm2/`).
* The 48 sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
  `unsafe` or `ofReduceBool`.

## Manuscript revision

The release documents cite the manuscript at `71261d1`. Between `71261d1` and `fd7834f`, `main.tex`
changed in two lines: an attribution sentence before Lemma 3.1, and the proof of Lemma 5.4 a), which now
uses that the CM locus is countable rather than finite. No statement, label or line number moved, so the
references hold at `fd7834f`.

## Remaining

* The cold replay of this revision.
* `RMSec7PD4608`, if the two constants of `PDLevel4608` become public.
* The gaps listed above.
