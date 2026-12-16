# Paper 60 · ordinary curves after levels 42 and 56 (Opus shift)

16 December 2026 · branch `claude/paper60-x0-42` · Claude Code (Claude Opus 5.5) · Lean
`v4.37.0-rc1` · handoff `lean/.lake/opus-after56/HANDOFF.md`

All new Lean files are in [`Paper60/OpusBases/After56/`](../Paper60/OpusBases/After56/), namespace
`Paper60.OpusBases.After56`, with the umbrella [`After56/All.lean`](../Paper60/OpusBases/After56/All.lean).
Generators and Sage scripts are in [`certificates/opusbases/after56/`](../certificates/opusbases/after56/README.md).
No existing module, import, audit, manifest, companion or the manuscript was changed.

## Results

| Theorem | Statement | Method |
|---|---|---|
| `W26.X0_26_full_aut` ([W26Full](../Paper60/OpusBases/After56/W26Full.lean)) | `X0Batch.Full 26 2 4` | `x = A/B`, `y = A·U/B²` with weight-four eta quotients; weight-24 identity by the Sturm bound 85; `S26.full_of_relation` |
| `W50.X0_50_full_aut` ([W50Full](../Paper60/OpusBases/After56/W50Full.lean)) | `X0Batch.Full 50 2 4` | the same at level 50, Sturm bound 181; `S50.full_of_relation` |
| `W39.X0_39_full_aut` ([W39Full](../Paper60/OpusBases/After56/W39Full.lean)) | `X0Batch.Full 39 3 4` | new octic model `y² = P(x)` from weight-six eta quotients, weight-48 identity by the Sturm bound 225; `P` splits mod 43 with Möbius stabilizer count 2; `Hyper.full_of_model` |
| `table1_row4_of_frobenius_realization` ([Row4](../Paper60/OpusBases/After56/Row4.lean)) | Table 1 row 4 (genus 4, order 8, all modular) from the Frobenius realization and the two Hecke tests at 11 alone | `OpusFour.Row4.row4_of_frobenius_realization` with `hbase := W26.X0_26_full_aut.2.2` |
| `table1_row5_of_normal` ([Row5](../Paper60/OpusBases/After56/Row5.lean)) | Table 1 row 5 (`X_Δ(26)`, order 12, all modular) from normality of the deck group of the unramified triple cover alone | `OpusFour.UnramifiedDecks.row5_of_normal` with `hbase := W26.X0_26_full_aut.2.2` |
| `table1_row29_of_full60` ([Row29](../Paper60/OpusBases/After56/Row29.lean)) | Table 1 row 29 (genus 15, order 16, all modular) from `Full 60 7 24` and centrality of `⟨13⟩` | `OpusFour.Row29.row29_of_commute` |
| `full60_of_lt`, `full60_of_field_lt`, `fullN_of_field_lt` (N = 34, 39, 43, 45, 57) ([Reduce](../Paper60/OpusBases/After56/Reduce.lean)) | `Full N g m` from a bound below `2m` on the analytic or the function-field group | `X0Batch.full_of_le` with the checked genus and modular count |

Every endpoint has only `propext`, `Classical.choice` and `Quot.sound` (`#print axioms` in each
module and in `All.lean`).

## The method at elliptic levels

At 26 and 50 (elliptic points of order two) and at 39 (order three) every weight-two form
vanishes at the elliptic points, so no weight-two eta quotient exists. This is why the earlier
searches for eta bases at 26, 29, 31 and 50 failed. The degree-two function is still an eta
quotient of weight zero: `(η₂η₁₃/(η₁η₂₆))²`, `η₂η₂₅/(η₁η₅₀)`, `η₃η₁₃/(η₁η₃₉)`. Hence `x = A/B`
with cusp eta quotients of weight four (or six), and `y` equals `A·U/B²` (or `A²·U/B³`) for a
combination `U` of two eta quotients. Lean needs no weight-two form at all. The details are in the
[certificate README](../certificates/opusbases/after56/README.md).

## Consumable by Codex

* §8(a): levels 26, 39 and 50, for the Fourier-field transfer in `CheckX0Bases`, e.g.
  `to_fourier 26 2 4 ι (by decide) OpusBases.After56.W26.X0_26_full_aut` (likewise
  `39 3 4 … W39.X0_39_full_aut` and `50 2 4 … W50.X0_50_full_aut`), and the zero-based indices
  2, 12 and 19 of `section8aLevels` in `fullIndices` of `CheckSectionEightOrdinary` (from 17 to
  20 of 37 after the integration of 42 and 56). Import `Paper60.OpusBases.After56.All`. I have not
  written or replayed these companion lines.
* Table 1 index 4: in `CheckOpusFourRemaining`, `row4_of_cusp_tests` now takes
  `hbase := OpusBases.After56.W26.X0_26_full_aut.2.2`; only `CuspTests 26 Ramified26.Da Row4.u11 11
  ((X - 6) * (X + 2)) X` remains.
* Table 1 index 5: `table1_row5_of_normal` leaves only normality of the order-3 deck group.
* Table 1 index 29: `table1_row29_of_full60 h60 table1_row29_central` once level 60 is done.

## Open

* **Level 60 (A02–A08).** Sage only ([x60_vertex.sage](../certificates/opusbases/after56/x60_vertex.sage),
  [x60_branch.sage](../certificates/opusbases/after56/x60_branch.sage)). X₀(60) is bielliptic
  (`w₁₅`); the vertex `v` of the cone over E = X₀(60)/w₁₅ is the unique point where at least six
  canonical quadrics are singular, so `w₁₅` is central and the canonical action is block-diagonal
  with kernel `{1, w₁₅}`. Automorphisms permute the twelve branch points in the `w₁₅`-fixed
  hyperplane `H ≅ P⁵` (coordinates in ℚ(√−3, √5)). Of the 72 permutations preserving their
  hyperplane 6-subsets exactly 12 are projective, so `#Aut ≤ 24` numerically. A Lean proof needs
  the Gröbner vertex certificate, the twelve points over ℚ(√−3, √5) and the finite permutation
  checks (see the README). Not formalized.
* **29, 31 (G29, G31).** Prime level: a degree-two function cannot be an eta quotient
  (`(η₁/η_N)^r` has degree `5r/4`). Needs Hecke translates or weight-one Eisenstein products.
* **57 (B01–B04).** S₂(Γ₀(57)) has three quadrics (a net, not trigonal), but no weight-two or
  weight-four eta quotient exists (two elliptic points of order three). The canonical coordinates
  need a pole divisor of degree eight; with a weight-six denominator this needs new bookkeeping at
  the elliptic points.
* **Rows 7 and 4 (R7, R4).** The bases are done (28: `L28.X0_28_full_aut`; 26: above). The
  minus spaces have no weight-two eta basis; weight-one Eisenstein products (as in `L21Eis`) are
  the natural source.
* **34, 43, 45 (E34, E43, E45).** Non-hyperelliptic genus three. X₀(45) is a plane quartic with
  modular group S₄; a bound below 48 needs a stabilizer argument like `NextCountsWork.L24Stab`.
* **Genus four (38, 44, 54, 61, 81).** The canonical quadric has rank 4 at 38, 44, 54, 61 and
  rank 3 at 81 (Sage). At 81 the vertex of the cone is intrinsic, so the trigonal map is unique and
  every automorphism descends to the conic. **Concrete plan for 81:** in the Sage basis
  `Q = x₀x₂ − x₁² − 2x₂x₃`, vertex `(2, 0, 0, 1)`; on the ruling over `t = x₁/(x₀ − 2x₃)` the
  cubic is a cubic in `w = x₃` whose discriminant is `−2187 (t⁶ + t³/3 + 1/27)²`. So the trigonal
  cover is cyclic, totally ramified over the six points `s = 3t` with `s⁶ + s³ + 1 = 0` (the
  primitive ninth roots of unity). The Möbius maps permuting them number 6 (count modulo 19, 37,
  73, 109, 127), so `#Aut ≤ 3 · 6 = 18`, the modular count. Lean needs the cyclic-cubic analogue
  of `Hyper` (genus of `y³ = f(x)`, generation) and the uniqueness of the degree-three rational
  subfield (from the rank of the canonical quadric).
* **Eta bases at the remaining ordinary levels** (Sage, weight-two cusp eta quotients with small
  exponents, rank against the genus): 80: 7/7, 100: 7/7, 98: 6/7, 54: 4/4, 81: 3/4, 44: 3/4,
  38: 2/4, 61: 0/4. So the canonical coordinates at 54, 80 and 100 can be built as at 42 and 56;
  the open part there is the projective bound for ten (genus 7) or one (genus 4) quadrics.

## What was checked

* `lake build` of each module and of `Paper60.OpusBases.After56.All`; the umbrella `#check`s the
  imported types (`X0Batch.Full 26 2 4`, `Full 50 2 4`, `Full 39 3 4`, …) and prints the axioms.
  Compile times: `W26Data` 4 min, `W50Data` 36 min (39 GB), `W39Data` 54 min (70 GB); the other
  modules take seconds.
* `lake env leanchecker -v` exits 0 on `Reduce`, `Row4`, `Row5`, `Row29`, `W26Data`, `W26Full`,
  `W50Data`, `W50Full`, `W39Full`, `All`. For `W39Data` the independent replay, started at 21:06,
  was still running at handback; its `lake build` passed the kernel check.
* The generators reproduce all six generated files byte for byte; `w4search.sage` re-derives the
  pairs, the combinations `U` and the relations; `x60_vertex.sage` and `x60_branch.sage` rerun.
* No `sorry`, `native_decide`, `axiom` or `unsafe` in `After56/`; `git diff --check` clean; all
  changed files lie in the three owned paths.

## Replay

From `lean/`:

```bash
export PATH="$HOME/.elan/bin:$PATH"; ulimit -s 262144; export LEAN_NUM_THREADS=3
python3 -B certificates/opusbases/after56/w4model.py 26
python3 -B certificates/opusbases/after56/w4model.py 50
python3 -B certificates/opusbases/after56/w6octic.py 39
git diff --exit-code -- Paper60/OpusBases/After56     # generators reproduce the files
lake build Paper60.OpusBases.After56.All
for m in Reduce Row29 Row4 Row5 W26Data W26Full W50Data W50Full W39Data W39Full All; do
  lake env leanchecker -v Paper60.OpusBases.After56.$m
done
sage certificates/opusbases/after56/w4search.sage 26   # also 50, 39
sage certificates/opusbases/after56/x60_vertex.sage
```
