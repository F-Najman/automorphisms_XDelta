# Paper 60 · canonical coordinates from any weight-two cusp form (W2)

17 December 2026 · branch `claude/paper60-x81`, commit `a0787e0` · Claude Code (Claude Opus 5.5),
Lean, no Fable.

## Why

The canonical-coordinate proofs of §8(a) (`X54`, `X60`, `X45`, …) divide by a weight-two eta
quotient. Such a quotient has no zeros on `ℍ`, so its divisor is read off at the cusps alone.
Levels 29, 31, 34, 43, 57 and 61, and Table 1 rows 3–5, have no usable weight-two eta quotient,
and most of them have elliptic points. W2 removes the eta-quotient denominator altogether.

## Result

`Paper60.OpusBases.W2.canonical_coordinates` ([All](../Paper60/OpusBases/W2/All.lean)): let
`H ≤ SL(2, ℤ)` have finite index and let `g ≠ 0` be any weight-two cusp form on `H`. Then there is
an effective divisor `D` on `X(H)` of degree `2 · Analytic.genus H − 2` such that:

* `f/g ∈ L(D)` for every weight-two cusp form `f`;
* `f ↦ f/g` is linear and injective;
* `f/g` takes the value `f(τ)/g(τ)` wherever `g(τ) ≠ 0`.

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.

## How

`D = D_g = div(g dτ)` is constructed without differentials. With `Δ = η²⁴` (Mathlib's
discriminant), `6 D_g = div(g⁶/Δ) + C`. The correction `C` is `6/e − 6` at an orbit with
stabilizer of order `e`, and `w − 6` at a cusp of width `w`. The pieces:

* **Interior** ([Orders](../Paper60/OpusBases/W2/Orders.lean),
  [Elliptic](../Paper60/OpusBases/W2/Elliptic.lean)).
  * `e · ord_x(f⁶/Δ) = 6 ord_z f`.
  * `e ∣ ord_z f + 1`: the elliptic congruence for weight two. It is proved from Tau Ceti's
    elliptic automorphy sheaf: the weight-two frame `dw/dτ` has exponent `m − 1`. The four Tau Ceti
    files it needs are vendored in `W2/Vendor/` (Tau Ceti `0f7badd6`, `module`/`public` keywords
    removed), because they are not built in the Tau Ceti replay checkout and must not be built
    there.
* **Cusps** ([Cusp](../Paper60/OpusBases/W2/Cusp.lean)).
  * For a cusp datum with scaling `s⁻¹`, `s ∈ SL(2, ℤ)`, the width `w` equals the local
    multiplicity of `X(H) → X(1)` (compare with the level-one datum `cuspDatumInfty.conj s`).
  * `f∣s` is `w`-periodic, because the generator lifts to `±sTʷs⁻¹ ∈ H` and the weight is even.
  * In `q_w`, `Δ = q_w^w + …` (`analyticOrderAt_comp_pow_zero`).
  * So `ord_C(f⁶/Δ) = 6n − w` with `n ≥ 1`.
* **Divisor** ([Canonical](../Paper60/OpusBases/W2/Canonical.lean)).
  * `ord_x(f⁶/Δ) + C(x) = 6 d_f(x)` with `d_f ≥ 0` (`order_sixth`), so `D_g = (div(g⁶/Δ) + C)/6`
    is integral and effective.
  * `deg C = 12g − 12`. This uses `12g + 3ε₂ + 4ε₃ + 6ε∞ = 12 + μ` and `∑ w = μ` (Tau Ceti
    `twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add`,
    `finsum_localMultiplicity_compactifiedQuotientMap_map_sl2zToPSL2R_ofCusp`).
  * `(f/g)⁶ · (g⁶/Δ) = f⁶/Δ` gives `ord(f/g) = d_f − d_g ≥ −d_g`.
* **Evaluation** ([Eval](../Paper60/OpusBases/W2/Eval.lean)).
  * The zeros of `g` are nowhere dense (identity theorem), hence `ext_of_ne_zero`.
  * `HasValOn g F v` with ring closure and `HasValOn.eq_zero`: identities of functions on `ℍ` give
    identities in the function field.
  * `lift_independence_on`, `rho_notMem_range` (non-constancy).
  * `ratioK`: `a/b` for weak forms of weight `k` with `nk = 12`, e.g. `y = W/g³` for genus two.

## Checks

* `lake build Paper60.OpusBases.W2.All` succeeds.
* `lake env leanchecker -v` exits 0 on all ten modules (`Vendor.{Linearizing, TwistedDescent,
  AutomorphyExtension, EllipticAutomorphy}`, `Elliptic`, `Orders`, `Cusp`, `Canonical`, `Eval`,
  `All`); summary in `.lake/opus-w2/leanchecker_summary.txt`.
* There is no `sorry`, `axiom`, `native_decide` or `unsafe` in the W2 files.
* Pitfall found on the way: a `local notation` used inside a `variable` binder elaborated
  silently to `sorry`, with no error, only a "declaration uses sorry" warning. The `variable`
  lines now spell the group out. Always run `#print axioms`.
* Remaining linter warnings (unused section variables, two unused simp arguments) are cosmetic.

## Using it at a level

Replace `ratio`, `poles` and `ratio_mem` of the `X54`/`X60` pattern as follows:

* `r i := rho g (y i)`;
* `D := canDiv g hg`, with `canDiv_nonneg` and `degree_canDiv`, and the genus from
  `X0Batch.genusN`;
* `r_mem := rho_mem hg`;
* relations via `HasValOn … .eq_zero hg`;
* independence via `lift_independence_on`.

The forms themselves still have to be constructed at each level:

* prime levels: Brandt theta differences, `SectionSeven/Brandt`;
* elsewhere: weight-one Eisenstein products, as for `X44` and `T1R6`.

## Status of the target levels (at the time of writing)

* **29, 31: proved** (commit `0da2ea9`, Opus 5.5 subagent).
  * Endpoints: `Paper60.OpusBases.W29.X0_29_full_aut : X0Batch.Full 29 2 2` and
    `W31.X0_31_full_aut : Full 31 2 2`, with standard axioms only.
  * Forms: `f`, `g` are differences of the three Brandt theta series (`CountedGram` counts to
    `q³⁰`/`q³²`), and `W = f·∂g − g·∂f` comes from Mathlib's `serreDerivativeMF`.
  * Relation: `W² = Σ Fᵢ gⁱ f⁶⁻ⁱ` by the Sturm bound (31, 33).
  * On the curve: `x = W2.rho g f`, `y = W2.ratioK 2 _ W g³`, then
    `S29/S31.full_of_relation`.
  * Checks: generator `certificates/opusbases/w29/brandt_sextic.py {29,31}` reproduces the four
    files (MD5 checked); leanchecker exit 0 on all four modules; `lake build` of both `Full`
    modules.
  * Not yet imported from `Paper60.lean`/`Audit.lean`.
* **43, 34.** Plane quartics. The X45 centre argument does not transfer directly: 43 has one
  homology centre followed by a Möbius count on the quotient, and 34 has three centres followed
  by a centraliser step (exploration certificates in
  `certificates/opusbases/explore-shift8/planequartics/`). New algebra is needed.
* **57.** A net of quadrics; the algebra is exploration only (`n57b.sage`).
* **61: proved** (commit `a471749`, Opus 5.5 subagent).
  * Endpoint: `Paper60.OpusBases.X61.full61 : X0Batch.Full 61 4 2`, with standard axioms only.
  * Forms: five Brandt theta series, with differences spanning S₂ (counts to `q³¹`).
  * Canonical coordinates: `rᵢ = W2.rho y₃ yᵢ` in `L(W2.canDiv)`; quadric and cubic by the
    Sturm bound.
  * Bound: split over `ℚ(i)`, then `X38.Bidegree.card_le`, with exactly one Möbius map on the 12
    branch roots modulo 3112295429, so `#Aut ≤ 2`.
  * Checks: generators `certificates/opusbases/x61/{forms,split}.py` reproduce the files;
    leanchecker exit 0 on all nine modules.
* **Table 1 rows 4 and 5: proved** (commit after `93ba461`, Opus 5.5 subagent).
  * Endpoints, with standard axioms only and in the form of `table1_row6_full_aut`:
    * `Paper60.OpusBases.T1R4.table1_row4_full_aut`: order 8, all modular;
    * `T1R5.table1_row5_full_aut`: order 12, all modular.
  * Forms: products of Tau Ceti weight-one Eisenstein series, plus `E₂(τ) − 2E₂(2τ)`.
    * Row 4 uses the quartic character mod 13, row 5 the character of order 12.
    * `correctedE2` and `E2/Bounds` are vendored in `T1R4/Vendor/` from Tau Ceti `0f7badd6`,
      because they are unbuilt in the replay checkout.
    * Cuspidality: row 4 via squares equal to eta combinations; row 5 via an ideal-membership
      argument on the slashes.
  * Coordinates: W2 canonical coordinates.
  * Bound: split over `ℚ` (row 4) and `ℚ(√−3)` (row 5), then `X38.Bidegree.card_le`.
    * Row 4: degree-8 branch polynomial, 4 Möbius maps modulo 43.
    * Row 5: degree-12 branch polynomial, 6 Möbius maps modulo 109.
  * Checks: I rebuilt both endpoints and checked their axioms. The subagent ran leanchecker
    (exit 0 on all new modules; row 5 `Data`: 150 s, 15 GB) and the byte-for-byte generator
    check, which I did not rerun.
  * Superseded, but left untouched: `UnramifiedDecks.row5_of_normal` and
    `Row4Assembly.row4_of_frobenius_realization`.
* **Table 1 row 3.** Needs a no-swap argument; data over `ℤ[ζ₂₀]`.

## Wrap-up (17 December 2026)

* **Proved in this task:**
  * W2 (`a0787e0`);
  * X₀(29) and X₀(31) (`0da2ea9`);
  * X₀(61) (`a471749`);
  * Table 1 rows 4 and 5.
* **Not done:**
  * none of these is imported from `Paper60.lean` or `Audit.lean`, and no companion lines are
    written: this is integration work for Codex or a later session;
  * the linter warnings in W2 are cosmetic, and I left them.
* **Still open:**
  * 34 and 43, plane quartics: homology centres, then a Möbius or centraliser step; the
    certificates are in `explore-shift8/planequartics/`;
  * 57, a net of quadrics;
  * Table 1 row 3, which needs a no-swap argument.

  All of these need new algebra. The W2 data side would now be routine.
