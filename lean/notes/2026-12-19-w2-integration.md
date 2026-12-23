# Integration of W2, X₀(29), X₀(31), X₀(60), X₀(61), Table 1 rows 4, 5, 29 and X₀(96)

19 December 2026 · branch `claude/paper60-integrate-w2` · Claude Code (Claude Opus 5.5).

## What was merged

* **Base.** Codex's `codex/paper60-five` at `7193100`. It contains every Codex branch through
  18 December: `paper60-three`, `paper60-mixed-traces`, `paper60-eisen63` and
  `paper60-intersection-conductor`.
* **Opus.** `claude/paper60-x81` at `440420b`, merged with no conflicts. It brings:
  * X₀(60) and Table 1 index 29 (`opus-x60-results.md`);
  * the W2 weight-two canonical coordinates, X₀(29), X₀(31), X₀(61) and Table 1 rows 4 and 5
    (`opus-w2-results.md`).
* **Codex's local level-96 work.** This was uncommitted in the Codex worktree `paper60-rank-two`,
  with files dated 19 December, 07:37–08:08. It was copied without changes; the worktree itself
  was not touched. It consists of:
  * `Paper60/X0Aut/Grid96/`;
  * `Paper60/X0Aut/CoreInvolution96.lean`;
  * `certificates/grid96/`;
  * `companions/ogg-port/Grid96Orders.lean`.

  It proves `X0Aut.X0_96_full_aut` (genus 9, order 64, all modular) and, in the companion,
  Table 1 index 37 (order 128) on both realizations. See `certificates/grid96/README.md`.

Between `5482953` and `7193100`, Codex's branch changes only companions, certificates and notes.
The main library on this branch is therefore the one of `4547cdc` plus the new modules.

## Main library

* `Paper60.lean` imports the following modules:
  * `OpusBases.X60.All`
  * `OpusBases.W2.All`
  * `OpusBases.W29.Full`
  * `OpusBases.W31.Full`
  * `OpusBases.X61.Classification`
  * `OpusBases.T1R4.Classification`
  * `OpusBases.T1R5.Classification`
  * `X0Aut.CoreInvolution96`
  * `X0Aut.Grid96.Result`
* `Audit.lean` has 19 new `#print axioms` lines.

## Companions

* `CheckX0Bases` adds `X0_29_fourier_full_aut`, `X0_31_fourier_full_aut`, `X0_60_fourier_full_aut`
  and `X0_61_fourier_full_aut`. These are the orders 2, 2, 24 and 2 on the Fourier field, all
  modular.
* `Grid96Orders` is Codex's companion, unchanged: `X0_96_fourier_full_aut`,
  `table1_row37_genus_full_aut` and `table1_row37_fourier_full_aut`. As Codex intended, it is not
  registered in `replay-joint.sh`.

### Not applied: the shared lists

I did not apply the updates to `fullIndices`, `provedRows`, the Table 1 bound lists and the
coverage count. They are in [`2026-12-19-w2-integration-lists.patch`](2026-12-19-w2-integration-lists.patch),
which compiles; all its axiom reports are standard. The patch makes these changes:

* **§8(a):** indices 4, 6, 23, 24 and 31 (levels 29, 31, 60, 61, 96), giving 30/37. The remaining
  levels are 34, 43, 57, 80, 84, 98, 100.
* **Table 1:** rows 4, 5, 29 and 37, giving 35/42.
* **The three lists:** 73 of 87.

**Reason.** The gonality companion `SectionEightOrders.order_partition` decides the lengths 59, 23
and 107 from these lists, and the counts downstream in `SectionEightEisenReduction` follow from
them. The gonality objects of `paper60-five` were built on another machine and are not available
here. Extending the lists alone would break that replay.

**Next step for the integrator.** Apply the patch together with the recount, in the gonality
environment.

## Checks

All objects were built against Codex's replay tree `/tmp/p60-merge-ed49285`, read only. That tree
was built at `4547cdc`, which has the same main-library sources as this branch. The setup:

* a symlink tree, with Codex's objects first and this worktree's objects only for modules Codex
  lacks;
* new objects written only to a scratch directory;
* companions built with Codex's joint objects from the same replay, plus `/tmp/grid96.jWnf/comp`
  for `CheckRow96`.

Results:

* `Paper60.lean` compiles.
* `Audit.lean` gives **2,337** axiom reports (previously 2,318), all standard; this was checked
  with the Python check from `verify.sh`.
* The Grid96 modules and `CoreInvolution96` compile. `leanchecker -v` exits 0.
* `CheckX0Bases` and `Grid96Orders` compile; their 27 + 4 reports are standard, and
  `leanchecker -v` exits 0.
* The patched list companions also compiled; I checked this before reverting them.
* Afterwards, a fresh full `lake build Paper60` ran in this worktree (31,992 jobs, about 45 minutes with
  `LEAN_NUM_THREADS=3` under a 200 GB cap; 6 threads exceeded the cap on the `FullScanWork.Data69` scans).
  `lake env lean Audit.lean` then gave the same 2,337 reports, all standard, with no external objects.
* Not run: `replay.sh`, `replay-joint.sh` and `verify-full.py` (they need the FLT and Paper 63 checkouts).

## Addendum: X₀(43) (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.X43.full43 : X0Batch.Full 43 3 2`, standard axioms. It is imported in
`Paper60.lean`; `Audit.lean` now gives 2,339 reports, all standard, after a local `lake build Paper60`.

* **Data.** Brandt theta differences (counts certified to `q²⁹`) and W2 coordinates.
* **Model.** The plane quartic `F43`, even in the `w₄₃`-anti-invariant coordinate.
* **Bound.**
  * Every automorphism acts by `A` with `F∘A = λF`.
  * An ideal-membership certificate shows that `diag(1, 1, −1)` is the only involutive homology
    preserving `F43` (the ideal of centres has only the components `(p₀, p₁)` and the irrelevant
    one).
  * So `A = diag(a, a, c)`: a second certificate (`block`) forces the binary block to be scalar.
  * Hence `#Aut ≤ 2`.
* **Checks.** Generators `certificates/opusbases/x43/{forms.py, quartic_certs.sage}` reproduce
  the files; leanchecker exits 0 on all 8 modules.
* **Not done.** The companion transfer `X0_43_fourier_full_aut` and §8(a) index 15 still need to
  be added: one more `to_fourier 43 3 2 … OpusBases.X43.full43` line in `CheckX0Bases`, and index
  15 in the list patch.

## Addendum: X₀(34) (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.X34.full34 : X0Batch.Full 34 3 4`, standard axioms. It is imported in
`Paper60.lean`; `Audit.lean` now gives 2,341 reports, all standard.

* **Forms.** Theta series of an Eichler order of level 2 in the quaternion algebra ramified at 17
  and ∞, through the repository's composite-level framework (`CountedLevelGram`, `IsoCert`,
  `thetaDiffL`). Counts are certified to `q³⁶`; the coordinates are W2 coordinates.
* **Model.** `F34 = −y₀⁴ − 6y₀²y₁² + 8y₁⁴ − 8y₀²y₂² + 6y₁²y₂² + y₂⁴`, even in each variable.
* **Bound.**
  * Every column of `A` is the centre of an involutive homology preserving `F`. One ideal
    certificate gives the centres `e₀, e₁, e₂`, so `A` is monomial.
  * A case split with small certificates excludes the five non-identity permutations, so `A` is
    diagonal with entries `±1` up to a scalar.
  * Hence `#Aut ≤ 4 < 8`.
* **Checks.** Generators `certificates/opusbases/x34/{forms.py, quartic_certs.sage}` reproduce
  the files; leanchecker exits 0 on all 8 modules.
* **Not done.** The companion transfer `to_fourier 34 3 4 … OpusBases.X34.full34` and §8(a)
  index 8 still need to be added to the list patch.

## Addendum: X₀(57) (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.X57.full57 : X0Batch.Full 57 5 4`, standard axioms. It is imported in
`Paper60.lean`; `Audit.lean` now gives 2,343 reports, all standard.

* **Forms.** Six theta series of an Eichler order of level 3 in the quaternion algebra ramified
  at 19 (`CountedLevelGram 57 26`). The coordinates are the Atkin–Lehner eigenforms (57a, 57b, 57c
  and `19a(τ) ± 3·19a(3τ)`), with W2 coordinates (`deg D = 8`).
* **Model.** A net of three quadrics, by the Sturm bound.
* **Bound.**
  * Every automorphism transports the net (`Aᵀ net(t) A = net(Bt)`).
  * A commutant certificate shows that the isometries of the net are `diag(a,a,a,d,d)` with
    `a² = d² = 1`. A trace argument then makes `A` block diagonal.
  * The rank-one member (the node) of the residual net is fixed. Four evaluations of
    `det net = 24·c₂·c₃` force the binary block to be diagonal.
  * So `A` is one of the four modular sign matrices, and `#Aut ≤ 4 < 8`.
* **Checks.** Generators `certificates/opusbases/x57/{forms.py, commutant.py}` reproduce the
  files; leanchecker exits 0 on all 10 modules.
* **Not done.** The companion transfer `to_fourier 57 5 4 … OpusBases.X57.full57` and §8(a)
  index 22 still need to be added to the list patch.

## Addendum: Table 1 row 3 (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.T1R3.table1_row3_full_aut`: X_Δ(25), `Δ = {1, 7, 18, 24}`, genus 4, exactly
10 automorphisms, all modular; standard axioms. It is imported in `Paper60.lean`; `Audit.lean` now
gives 2,345 reports, all standard.

* **Forms.** Products of Tau Ceti weight-one series `E₁^{1,ψʲ}·E₁^{εᵃ,ε²}` (`ψ` of order 20 modulo
  25, `ε` of order 4 modulo 5); cuspidality from the constant terms at the cusps. The model is a
  rational quadric and cubic, with Sturm lengths 51 and 76.
* **Split model.** Over `ℤ[(1+√5)/2]`.
* **Bound.**
  * New no-swap lemma `T1R3.NoSwap.card_le_noswap`. If no Möbius map carries the branch set of one
    ruling into that of the other, then every automorphism preserves the rulings, and
    `#Aut ≤ #(Möbius permutations of the branch set)`.
  * The finite checks are made modulo 21851, for both reductions of the golden ratio: 0 Möbius
    maps between the two branch sets, and a stabiliser of 10.
* **Reusable.** `NoSwap`, and in `LiftG` the lemmas `exists_lift_two`, `isoCountF` and
  `iso_reduction`.
* **Checks.** Generators `certificates/opusbases/t1r3/{forms.py, split.py}` reproduce the files;
  leanchecker exits 0 on all 13 modules.
* **Not done.** The companion transfer and Table 1 index 3 still need to be added to the list
  patch.

## Addendum: X₀(100) (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.X100.full100 : X0Batch.Full 100 7 12`, standard axioms. It is imported in
`Paper60.lean`; `Audit.lean` now gives 2,348 reports, all standard.

* **Exploration.** `certificates/opusbases/explore-g7/` (Sage/Magma, 80, 84, 98, 100): for 80, 98
  and 100, nine of the ten canonical quadrics cut out a sextic del Pezzo surface `S`.
* **Forms.** The seven toric coordinates of `S` are single eta quotients (centre `η₂η₁₀²η₅₀`);
  W2 coordinates `rᵢ = zᵢ/z₀`. The 9 binomials and the curve quadric `C` follow from the
  weight-four Sturm bound.
* **Bound.**
  * Step 1: a quadric of `Q` singular at a point of the curve lies in `Q_S`. On the torus, a
    two-variable certificate with the weight fields `D₁`, `D₂`; on the boundary, vertex by vertex.
  * So every automorphism preserves `Q_S` and normalizes its Lie algebra `⟨1, D₁, D₂⟩` (171
    integer Lie equations), hence is monomial with one of the 12 hexagon symmetries
    (`DP6.classify`).
  * The diagonal part is scalar (`kernel100`), so `#Aut ≤ 12`.
* **Reusable.** `Paper60/OpusBases/DP6/` has no level-100 imports. For X₀(80) the level-specific
  parts are the forms, the boundary part of Step 1 and an order-4 torus kernel.
* **Checks.** Subagent: leanchecker exit 0 on all 14 modules; the generators in
  `certificates/opusbases/x100/` reproduce the four generated files (MD5). Mine: the grep for
  forbidden keywords, `lake build Paper60` and the audit.

## Addendum: X₀(80) (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.X80.full80 : X0Batch.Full 80 7 48`, standard axioms. It is imported in
`Paper60.lean`; `Audit.lean` now gives 2,350 reports, all standard.

* **Forms.** The seven toric coordinates are again single eta quotients (centre `η₄²η₂₀²`); the
  curve quadric is diagonal, `C = 2z₀² − z₁² + z₂² + z₃² − z₄² + z₅² + z₆²`. Weight-four Sturm bound
  (index 144, length 49).
* **Bound.** `DP6/` unchanged.
  * Step 1: `C = g₁ = g₂ = 0` has no nonzero solution on `S` (torus certificate with cofactors of
    degree ≤ 3; boundary by explicit `linear_combination`s).
  * `hspan` from three rational boundary points of the curve.
  * The torus kernel is `{(±1, ±1)}` (`kernel80`), so `#Aut ≤ 12 · 4 = 48`.
* **Checks.** Subagent: leanchecker exit 0 on all 8 modules; `forms.py` and `curve.sage` in
  `certificates/opusbases/x80/` reproduce the three generated files (MD5). Mine: the grep for
  forbidden keywords, `lake build Paper60` and the audit.

## Addendum: X₀(98) (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.X98.full98 : X0Batch.Full 98 7 4`, standard axioms. It is imported in
`Paper60.lean`; `Audit.lean` now gives 2,352 reports, all standard.

* **Forms.** Six level-98 eta quotients and `f = 49a`:
  * `588 f = −E₁² + 8E₁E₇ − 7E₇² − 392·A₁₄A₂₅` (Eisenstein series of weight one with characters
    mod 7, using the `ℤ[ω]` tables of `Paper60.L21`).
  * Cuspidality from `f² = f·(linear in eᵢ) + Σ eᵢeⱼ` below the Sturm length.
  * W2 coordinates `rᵢ = yᵢ/y₆`.
* **Bound.**
  * The quadrics of the singular sextic del Pezzo `S` are preserved: a syzygy certificate (`Syz`).
  * The Lie algebra of `S` is 5-dimensional, and its nilradical gives a canonical coordinate flag,
    so `A` is block triangular.
  * The 4 points of the flag's `ℙ²` on the curve are permuted. Their stabilizer is trivial (`Swap`
    over `ℤ[√5]`, then `Kern`), so `#Aut ≤ 4`.
  * The explorer's tangent cross-ratio idea fails (the tangent directions coincide in pairs).
* **Checks.** Subagent: leanchecker exit 0 on all 21 modules (3 min, 39 GB peak); `forms.py` and
  `alg.sage` in `certificates/opusbases/x98/` reproduce the seven generated files (MD5). Mine: the
  grep for forbidden keywords, `lake build Paper60` and the audit.

## §8(a) status after 80, 98, 100

With the list patch extended by 34, 43, 57, 80, 98 and 100, 36 of the 37 levels are proved; only
X₀(84) (genus 11) is left. The companion `to_fourier` lines and list indices for 34, 43, 57, 80, 98,
100 and Table 1 row 3 are still to be added to the patch.

## Addendum: Table 1 row 12 (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.T1R12.table1_row12_full_aut`: X_Δ(36), `Δ = ⟨−1, 17, 19⟩`, genus 7, exactly
36 automorphisms, all modular; standard axioms. It is imported in `Paper60.lean`; `Audit.lean` now
gives 2,354 reports, all standard.

* **Exploration.** `certificates/opusbases/explore-t1/` covers rows 9, 12, 19, 27, 32 and 38.
* **Forms.** Products of five weight-one Eisenstein series with characters of order dividing 6
  mod 36 (values in `ℤ[ω]`). The toric coordinates are character-pure.
* **Bound.** `DP6/` unchanged, as for X₀(100), but over `ℚ(√−3)`. The curve quadric cannot be made
  rational: a torus invariant equals `ω²`. The torus kernel is `{1, a, a²}` with `a³ = 1`, so
  `#Aut ≤ 12 · 3 = 36`.
* **Checks.** Subagent: leanchecker exit 0 on all 9 modules; `certificates/opusbases/t1r12/forms.py`
  reproduces the three generated files (MD5). Mine: the grep for forbidden keywords,
  `lake build Paper60` and the audit.

## Addendum: Table 1 row 27 (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.T1R27.table1_row27_full_aut`: X_Δ(54), `Δ = ⟨−1, 35⟩`, genus 10, exactly
108 automorphisms, all modular; standard axioms. It is imported in `Paper60.lean`; `Audit.lean` now
gives 2,357 reports, all standard.

* **Input.** `NearHurwitzWork` leaves the orders 108, 216, 324 and 432.
* **Argument.** It is enough to show that the deck `D ≅ C₃` is normal; then
  `TripleCovers.row27_of_normal` and `X54.full54` finish.
  * The modular group `M` maps onto Aut X₀(54) with kernel `D`. The preimage `P` of the 3-torus `T`
    has order 27, is normal in `M`, and is nonabelian (by explicit matrices), so `Z(P) = D`.
  * **Orders 216 and 324.** The core of `M` contains `P`.
  * **Order 432.** `n₃ ∈ {1, 4}`. If `n₃ = 4`, the subgroup `O = core(N(P)) ∩ P` has order 9 and is
    normal. Its image is a line in `T`, which fixes `w/t` or `tw`. The fixed field has genus 2
    with at most 12 automorphisms (Möbius count on `x⁶ − 20x³ + 64` mod 31 and `x⁶ + 34x³ + 1`
    mod 79), and `Restrict` gives `#Aut ≤ 9 · 12`.
* **Reusable.** `T1R27.Restrict`: for a finite normal `O ≤ Aut_ℂ(K)`,
  `#Aut_ℂ(K) ≤ #O · #Aut_ℂ(K^O)`.
* **Checks.** Subagent: leanchecker exit 0 on all 8 modules; `certificates/opusbases/t1r27/sextics.py`
  reproduces `SexticData.lean` (MD5). Mine: the grep for forbidden keywords, `lake build Paper60`
  and the audit.

## Addendum: Table 1 row 9 (19 December 2026, Opus 5.5 subagent)

`Paper60.OpusBases.T1R9.table1_row9_full_aut`: X_Δ(31), `Δ = ⟨26⟩ = {1, 5, 6, 25, 26, 30}`,
genus 6, exactly 10 automorphisms, all modular; standard axioms. It is imported in `Paper60.lean`;
`Audit.lean` now gives 2,359 reports, all standard. The full argument is in
`certificates/opusbases/t1r9/README.md`.

* **Surface.** Five of the six quadrics cut out a smooth quintic del Pezzo surface `S`. They are
  the `4 × 4` Pfaffians of a skew `5 × 5` matrix `Ω(x)` of linear forms. The Lie algebra is
  trivial here, so the DP6 route does not apply.
* **Argument.**
  * An evaluation certificate shows that the rows of `Ω` span the linear syzygies and that the
    residual quadric `q_C` occurs in none of them. So `A` preserves the quadrics of `S` (the X₀(98)
    syzygy trick), and the unique skew structure gives `Ω(Ax) = c P Ω(x) Pᵀ`.
  * The decomposable forms in the annihilator of `{Ω(x)}` are exactly five points, over the
    quintic subfield of `ℚ(ζ₃₁)`. So `A` induces `π ∈ S₅`.
  * Ten lines, fifteen points. The invariant `Σv²/(Σv)²` of `q_C` on the three points of a line
    is `19/49` on the five edges of a pentagon and `19/25` on the diagonals, so `π` preserves the
    pentagon.
  * `σ ↦ (π0, π1)` is injective into the ten ordered edges, so `#Aut ≤ 10`.
* **Forms.** `g = θ(x² + xy + 8y²) − θ(2x² + xy + 4y²)`, a weight-one cusp form with nebentypus
  `(·/31)`. Its products with `g`, `θ₁` and four weight-one Eisenstein series span `S₂`; the
  quadrics hold by the weight-four Sturm bound 54.
* **Superseded, untouched:** the alternative `UnramifiedDecks.row9_of_normal`.
* **Checks.** Subagent: leanchecker exit 0 on all 21 modules; `certificates/opusbases/t1r9/run_all.sh`
  reproduces the five generated files (MD5 in the README). Mine: the grep for forbidden
  keywords, `lake build Paper60` and the audit.

## Addendum: Table 1 row 19 (20 December 2026, Opus 5.5 subagent)

`Paper60.OpusFour.table1_row19_full_aut` (companion `companions/ogg-port/CheckTable1Row19.lean`):
X_Δ(44), `Δ = ⟨−1, 7⟩`, genus 8, exactly 8 automorphisms, all modular; standard axioms. The
row was already reduced to two Hecke tests by `row19_of_cusp_tests`, with the base X₀(44) supplied
by `OpusBases.X44.full44`. The Paper60 side, `Paper60.OpusBases.T1R19.cusp_tests`, is imported in
`Paper60.lean`; `Audit.lean` now gives 2,360 reports, all standard.

* **Hecke tests** (on the native `diamondH ⟨3⟩` and `heckeH 3`):
  * Tau Ceti's Γ₁ formula: `aₙ(T₃f) = a₃ₙ(f) + 3·[3 ∣ n]·a_{n/3}(⟨3⟩f)`.
  * Plus space: the X44 basis of S₂(Γ₀(44)), on which `T₃ = diag(−1, −1, −1, 1)`.
  * Minus space: four eta quotients with character `(44/·)`, on which `T₃² = −3`.
  * `dim S₂(Γ_Δ(44)) ≤ 8` from `W2.canonical_coordinates` and Clifford, so the two families of
    four span the two eigenspaces.
  * Cross-check, not a Lean premise: Sage and Magma charpolys `(x − 1)(x + 1)³` and `(x² + 3)²`
    (`certificates/opusbases/t1r19/check.sage`).
* **Checks.**
  * Subagent:
    * leanchecker exit 0 on the five Paper60 modules;
    * `certificates/opusbases/t1r19/generate.py` reproduces `MinusData` and `Samples` (MD5);
    * the companion chain, compiled against the cold replay's FLT slice (read only);
    * leanchecker exit 0 on `CheckTable1Row19`.
  * Mine:
    * the grep for forbidden keywords;
    * `lake build Paper60` and the audit;
    * a recompile of `CheckTable1Row19` on that path, with both endpoints standard.
* **Not yet run:** the full companion `audit.py`, which will include the new `Check` file. That
  is for the next replay of this branch.

## Addendum: X₀(84) (20 December 2026, Codex)

Codex's local commit `0743433` (branch `codex/paper60-x84` in its work directory), based on
`6a75e41`, is fast-forwarded into this branch. Its note is [2026-12-20-x84.md](2026-12-20-x84.md).

* **Endpoints.** In the FLT companion `companions/ogg-port/Check84.lean`:
  * `Paper60.X84.full84 : X0Batch.Full 84 11 24`;
  * `Paper60.X0Aut.X0_84_fourier_full_aut`, for every embedding;
  * `Paper60.X0Batch.section8a_full_order_84`, the §8(a) statement at zero-based index 30.
* **Argument.** Reduction at 107.
  * Frobenius trace 96 from T₁₀₇, which has eigenvalues 12, 4, 18 and −6, gives 12 rational places.
  * No ratio of Frobenius eigenvalues is a root of unity, so the automorphisms commute with
    Frobenius.
  * Orbit–stabilizer gives `#G ∣ 12 · 106`, and the only candidate order dividing 1272 is 24.
* **Shared files.** `prepare.py` applies an eleventh FLT patch (`flt-x84-lean-4.37.patch`), and
  `replay.sh` also builds `Paper60.X84Hecke.Result`. I additionally import
  `Paper60.X84Hecke.Result` in `Paper60.lean` and audit `trace_T`, `ann_T` and `poly_T`. `Audit.lean`
  now gives 2,363 reports, all standard.
* **Checks.**
  * Mine:
    * the grep for forbidden keywords, including the FLT patch;
    * `lake build Paper60` and the audit;
    * `sage -python certificates/x84hecke/generate.py` reproduces the Hecke certificates exactly
      (no git diff).
  * Codex's, not rerun by me:
    * the companion audit of the eight `Check84*` modules (13 reports, all standard);
    * a kernel replay of the 22 new modules.

  The companion part needs an FLT checkout with the new patch. The current cold replay
  (`4342963`) predates it, so it is for the final replay of this branch.
* **§8(a) is now 37/37** with the pending list patch. That patch must also add index 30 (84) to
  `fullIndices`, and the downstream counts must be recomputed.

## Addendum: Table 1 row 32, partial (20 December 2026, two Opus 5.5 subagents)

**Row 32 is now conditional only on X₀(69).** The companion file
`companions/ogg-port/CheckTable1Row32.lean` proves:
* `Paper60.OpusFour.table1_row32_hecke_tests`, the `CuspTests` at 11;
* `table1_row32_full_aut_of_base (hbase : ∀ a : Aut X₀(69), IsModular a)`: genus 13, exactly 8
  automorphisms, all modular.

Both use only the standard axioms. `Paper60.lean` imports `Paper60.OpusBases.T1R32.Hecke`, and
`Audit.lean` now gives 2,367 reports, all standard.

* **X₀(69) forms** (`Paper60/OpusBases/X69/`, generator `certificates/opusbases/x69/forms.py`):
  * `X69.base`, a basis of S₂(Γ₀(69)), with integer coefficients to q³⁰⁰ (`coeff_base`). Six
    forms are products of η(τ)η(23τ)-type cusp forms with weight-one Eisenstein series for
    `(·/23)`; the seventh is a Brandt theta difference (69a).
  * Independence (`base_independent`); `y` gives the eigen/echelon coordinates. The dimension
    7 itself is not proved.
* **Hecke tests at 11** (`Paper60/OpusBases/T1R32/`, generator `certificates/opusbases/t1r32/generate.py`):
  * Plus part: T₁₁ is an integer 7 × 7 matrix on `X69.y`, with minimal polynomial
    `(x − 4)(x² + 6x + 4)`.
  * Minus part: six χ₆₉ forms, the four products `W₁F₁`, `W₁F₂₃`, `W₃F₁`, `W₃F₂₃` (`F` = θ_{A₂}
    at τ and 23τ) and two U₃ images; T₁₁ = 0 on them.
  * `dim ≤ 13` by W2 and Clifford.
  * Sage and Magma agree on the charpolys.
* **Checks.**
  * Subagents: leanchecker exit 0 on all new modules and on `CheckTable1Row32`; both generators
    reproduce their files (MD5 in the READMEs).
  * Mine:
    * the grep for forbidden keywords;
    * `lake build Paper60` and the audit;
    * a recompile of `CheckTable1Row32` against the replay's FLT slice, with both endpoints
      standard.
* **Open: `hbase`, i.e. every automorphism of X₀(69) is modular** (`X0Batch.Full 69 7 4`).
  * The X₀(69) worker stopped at its go/no-go check. Its route (the cone over the elliptic
    sextic E ≅ 69a, then σ central, then `#Aut(E, B) ≤ 2` with B the twelve branch points in two
    sextic orbits) is estimated at 1.0–1.5M tokens; the plan is in `certificates/opusbases/x69/README.md`.
  * The X₀(84) reduction at a prime does not suffice alone. `certificates/opusbases/x69/frobenius_counts.sage`
    shows that at every tame prime 19 ≤ p ≤ 61, `#X₀(69)(𝔽_p) · (p − 1)` is divisible by 16. So
    the candidates 4, 8 and 16 always survive, and order 8 (and 16) would need a further argument.

## Addendum: X₀(69) and Table 1 row 32 complete (20 December 2026, Codex)

Codex's local commit `0bc289f` (branch `codex/paper60-x69`, on `9672146`) is fast-forwarded into
this branch. Its note is [2026-12-20-x69.md](2026-12-20-x69.md).

* **Endpoints** (`companions/ogg-port/Check69.lean`), all with standard axioms by Codex's audit:
  * `Paper60.OpusBases.X69.full69 : X0Batch.Full 69 7 4`;
  * `Paper60.X0Aut.X0_69_fourier_full_aut`;
  * `Paper60.OpusFour.table1_row32_full_aut`: X_Δ(69) has genus 13 and exactly 8 automorphisms,
    all modular, with no hypotheses;
  * `table1_row32_fourier_full_aut`.

  For the Table 1 list, use `table1_row32_full_aut.2.1` and `.2.2`.
* **Argument.**
  * Reductions at 41 (40 places, order divides 1600) and at 17 (12 places, order divides 192)
    give an order dividing 64, so the group is a 2-group.
  * The degree-four quotient map `t` on X₀(69) has deck group `W`. If `W` were proper, its
    normalizer modulo `W` would contain an involution. That would be a nonidentity Möbius
    involution preserving a quartic and a sextic, and five evaluations force a determinant to
    vanish.
  * So the group is `W`, and the existing Hecke tests at 11 finish row 32.
* **Checks.**
  * Mine:
    * the fast-forward changes nothing under `Paper60/`, `Paper60.lean` or `Audit.lean`, so the
      `lake build Paper60` and the audit (2,367) stand;
    * the grep for forbidden keywords over the `Check69*` modules;
    * `certificates/opusbases/x69/hecke_bounds.py` and `sage -python …/verify_bound.py` both
      exit 0 (the latter checks its identities by `assert`).
  * Codex's, not rerun by me: the companion audit (54 reports, all standard) and a kernel replay
    of the 103-module closure.

  `Check69` imports `Check84Count`/`Check84Stab`, which need the X₀(84) FLT patch. Its companion
  check is therefore for the final replay of this branch.
* **Table 1: 41/42** with the list patch (index 32 added). Only index 38 (base X₀(120)) remains.
