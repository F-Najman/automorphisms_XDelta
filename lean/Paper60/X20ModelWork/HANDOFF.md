# Handoff: the automorphism bound for X₁(20) (§8.1) — DONE (2026-12-12)

**Status: all three targets are proved.** Sections 1–4 below are the first worker's handoff
(Claude Fable 5.1, 2026-12-12, branch `claude/paper60-x20` on top of Codex's 3ad0551) and are
kept as the record of the route; section 0 is the state after the second worker (Claude
Fable 5.2, same day) finished. `CyclicCover.lean`, this file and the draft are committed; the
four new Lean files of section 0 are **not committed**.

## 0. Final state

| File (under `lean/Paper60/X20ModelWork/`) | Content | Status |
|---|---|---|
| `CyclicCover.lean` | Kummer model, places, genus 3 (unchanged) | committed, built |
| `Canonical.lean` | `hyperflex_relations`; `Model.H`, `dim_H = 3`, `exists_eq_of_mem_H`; Lemma A `Model.eq_ramified_of_three_le_dim` | new, built |
| `FieldAutomorphisms.lean` | `affine_eq_id`; `Model.four_zeroPlace_sub_principal`, `dim_four_zeroPlace`, `smul_eq_polePlace_or`, `line_at_zeroPlace`, `apply_s_of_smul_polePlace`, `mem_fixingSubgroup_of_apply_eq`, `finite_algEquiv`, **`Model.card_algEquiv_le`** (`Nat.card (F ≃ₐ[ℂ] F) ≤ 16`) | new, built |
| `AutomorphismBound.lean` | `exists_cyclicCover_model`, `finite_fieldAut`, `card_fieldAut_le`, `finite_aut`, **`card_aut_le`**, **`all_modular`**, `card_aut` (= 16), all in namespace `Paper60.X20ModelWork` | new, built |
| `Classification.lean` | `invariants_for_level` (genus 3, 16 automorphisms, all modular), **`result_for_level`**, namespace `Paper60.X20ModelWork` | new, built |
| `drafts/Canonical_draft.lean.txt` | superseded by `Canonical.lean`; can be deleted | obsolete |

Checks (Lean v4.37.0-rc1, 2026-12-12): `lake build Paper60.X20ModelWork.Classification` succeeds;
`scratch/x20/Axioms.lean` restates the three targets with `#check (… : …)` and gives
`propext, Classical.choice, Quot.sound` for `finite_aut`, `card_aut_le`, `all_modular`,
`card_aut`, `invariants_for_level`, `result_for_level`, `CyclicCover.Model.card_algEquiv_le`,
`exists_cyclicCover_model`; `lake env leanchecker -v` replays the four new modules. No `sorry`,
no `native_decide`, no new axiom. Each new file elaborates in 2–3 s with 4–5 GB peak RSS (almost
all of it imports).

Deviations from the planned route of section 3:
* **Step 5 (stabilizer).** The case split over the six permutations with the √5 certificates
  was replaced by `affine_eq_id`: if `x ↦ a₀ + a₁ x` sends three roots `d₁, d₂, d₃` of
  `q = 8x³ - 8x² + 1` to three distinct roots, then the quadratic `q(a₀ + a₁ x) - a₁³ q(x)` has
  three distinct roots, so its coefficients vanish, which gives `a₁ = 1 - 3a₀` and
  `a₀ (3a₀ - 2) = 0`; the case `a₀ = 2/3, a₁ = -1` contradicts the constant coefficient
  (`8a₀³ - 8a₀² + 1 - a₁³ = 22/27 ≠ 0`). This needs no bijection bookkeeping and no
  `r`; the permutation data in `certs.sage` are no longer used.
* **Step 3.** `smul_H` is not stated separately; `smul_eq_polePlace_or` (for any `Q` with
  `ℓ(4Q) = 3`, `σ • Q` is `polePlace` or some `zeroPlace hc`) uses `smul_comm` and
  `WeilDivisor.smul_ofPoint` directly. The line lemma is stated with `Vanish`.
* **Step 5, last part.** `σ s = s → σ ∈ ℂ⟮s⟯.fixingSubgroup` uses the equalizer of `σ` and `id`
  as an intermediate field (`AlgHom.equalizer … |>.toIntermediateField`).
* **Step 7.** Nonconstancy of `u`: if `u` and hence `z` were constants, then `⊤ = ℂ⟮u, z⟯ = ⊥`,
  so the eta coordinate `f` would be constant, contradicting `x_order_infty`.

Not done here (outside `X20ModelWork/`, so not this worker's to edit): `STATUS.md` still lists
X₁(20) as in progress, and no top-level file imports `Paper60.X20ModelWork.Classification` yet.

Target (unchanged, frozen in meaning):
```lean
namespace Paper60.X20ModelWork
theorem card_aut_le : Nat.card (Analytic.Aut (Gamma1 20)) ≤ 16   -- with finiteness
theorem all_modular : ∀ u : Analytic.Aut (Gamma1 20), Analytic.IsModular u
theorem result_for_level (Δ : Subgroup (ZMod 20)ˣ) (hneg : (-1 : (ZMod 20)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 20 Δ)) :
    (∃ u : Analytic.Aut (gammaDelta 20 Δ), ¬ Analytic.IsModular u) ↔ IsExceptionalLevel 20 Δ
```

## 1. Route chosen and infrastructure assessment

### Route: a valuation-theoretic version of B (canonical linear system), on the Kummer model `w⁴ = q(s)`

The field is `F := F20curve = MeromorphicFunction X20`. From Codex's
`CyclicQuartic.exists_cyclic_quartic_generators` we get `u z` with `z⁴ = u⁴ - 8u² + 8u`,
`ℂ⟮u, z⟯ = ⊤`. Set **`s := u⁻¹`, `w := z/u`**; then
```
w⁴ = qPoly s := 8 s³ - 8 s² + 1 = 8 (s - 1/2)(s - (1+√5)/4)(s - (1-√5)/4),   ℂ⟮s, w⟯ = ⊤.
```
Why this chart: the line at infinity of the (u,b,z) model is replaced by the tangent line at the
hyperflex `P₁ = (u = 0)`, so **`s` has a single pole `P₁` of order 4** (`w` has a pole of
order 3 there) and the "points at infinity" never need a separate local computation. The
geometry:

* `P₁` = unique pole of `s`; `P₂, P₃, P₄` = unique places over the three roots `c` of `q`
  (there `s - c` has order 4 and `w` a simple zero). These are the four hyperflexes of the
  plane quartic (the Hessian's repeated line `z = 0` of Codex's plan is exactly `w = 0 ∪ P₁`).
* `[F : ℂ(s)] = 4`, genus 3 (Hurwitz over `ℂ(s)`: `2g - 2 = 4·(-2) + 12`, the different has
  exponent 3 at each `Pᵢ` and 0 elsewhere).
* `H := 4·P₁` is a canonical divisor (degree `4 = 2g - 2` and `ℓ(H) ≥ 3` because `1, s, w ∈ L(H)`
  are independent, having orders `0, -4, -3` at `P₁`), hence `L(H) = ⟨1, s, w⟩` exactly.
* **Lemma A (hyperflex classification).** For every place `Q`: `ℓ(4Q) ≥ 3 ⇒ Q ∈ {P₁, …, P₄}`.
  Proof: Riemann–Roch gives `ℓ(4Q) = 2 + ℓ(H - 4Q)`, so some `h = α + βs + γw ≠ 0` has
  `ord_Q h ≥ 4`. If `w(Q) = 0` then `Q = Pᵢ`. Otherwise `Q` is unramified over `ℂ(s)`
  (`TauCeti.Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord`), `t = s - s₀` is a
  uniformizer, and the Taylor expansion of `w⁴ = q(s₀ + t)` to order 3 forces
  `3q₁² = 8q₀q₂` and `q₁q₂ = 6q₀q₃` (`q₀ = q(s₀)`, `q₁ = q'(s₀)`, `q₂ = q''(s₀)/2`, `q₃ = 8`);
  a Bézout certificate (below) shows these two polynomials in `s₀` are coprime. No Hessian
  covariance and no projective-linearity statement is needed.
* **Normalization of ⟨σ⟩ / preservation of ℂ(s)** is then automatic: for `φ ∈ Aut(F/ℂ)`,
  `ℓ(4·φP₁) = ℓ(φ·H) = ℓ(H) = 3`, so `φP₁ ∈ {Pᵢ}`; likewise `φPⱼ ∈ {Pᵢ}` since `4Pⱼ ~ 4P₁`
  (`div(s - cⱼ) = 4Pⱼ - 4P₁`). Then `φ(s) ∈ L(φ·H) = L(4P_{π1})`, which is explicitly
  `(s - c_{π1})⁻¹⟨1, s, w⟩` (or `⟨1,s,w⟩` if `π1 = 1`), and the fact that `φ(s - cⱼ)` vanishes to
  order 4 at the hyperflex `P_{πj}` kills the `w`-coefficient (at `Pₖ`, `ord w = 1` while
  `ord (s - cₖ) = 4`, so a line vanishing to order ≥ 2 there has no `w` term). Hence
  `φ(s) ∈ ℂ(s)`.
* **Counting.** `G := F ≃ₐ[ℂ] F` is finite (`TauCeti.finite_algEquiv_of_two_le_genus`).
  Orbit–stabilizer at `P₁`: the orbit lies in `{P₁,…,P₄}` (≤ 4), and the stabilizer fixes `s`
  (see §3, the √5 case analysis), so it lies in `ℂ⟮s⟯.fixingSubgroup ≃ (F ≃ₐ[ℂ⟮s⟯] F)`, of
  order ≤ `[F : ℂ⟮s⟯] = 4` (`AlgEquiv.card_le`). So `|G| ≤ 16`. Transfer to `Aut (Gamma1 20)` by
  the injection `MeromorphicFunction.comapAlgEquiv` exactly as in
  `X18ModelWork/Automorphisms.lean` (`comap_injective`, `card_aut_le`, `isModular`), and
  `Classification.lean` is a copy of `X18ModelWork/Classification.lean` with `pm20`,
  `projectiveGroup_pm20`, `subgroup_eq_pm20`, `genus_pm20`, `card_modularAut_pm20`.

Route A (Codex's Hessian plan) was dropped: it needs "every automorphism acts projectively
linearly on the plane model", which is route B anyway, plus a Hessian-covariance computation.
Route C (passport) is hopeless numerically (genus-3 curves with 48 and 96 automorphisms exist).

### Infrastructure (all in the vendored Tau Ceti, `lean/.lake/packages/TauCeti`, which is a
**symlink into `~/Documents/Codex/.../replay/.lake/packages/TauCeti`**)

Only modules whose `.olean` already exists there can be used without writing into the Codex
directory. Checked **built** and used: `FieldTheory/FunctionField/{Different/Hurwitz,
Different/Radical, Consequences/GenusZero, Divisor/ProductFormula, Place/Extension/Galois,
RiemannRoch/Automorphism, Differential/CanonicalDivisor, Automorphism/HigherGenus, Place/*}`.
**Not built** (do not import): `PlaneCurve/*` (smooth plane curve genus/canonical class — would
have been the shortest route: `riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous`),
`Radical/Genus`, `Radical/Basic`, `FunctionField/Kummer`, `Different/Dedekind`.

Key lemmas (statements verified with `#check`, see `scratch/x20/Probe*.lean`):

| need | lemma |
|---|---|
| Riemann–Roch | `TauCeti.Divisor.IsRiemannRochDivisor` (`∀ D, ℓ(D) = deg D + 1 - g + ℓ(W - D)`), produced by `isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF hex`; `IsRiemannRochDivisor.dim_eq` |
| canonical class test | `divisorClass_eq_canonicalClass_iff hF hex D : … ↔ deg D = 2g - 2 ∧ g ≤ ℓ(D)` |
| genus | `hurwitz_genus_formula_geometricDegree`, `geometricDegree_eq_finrank`, `genus_adjoin_simple_eq_zero` |
| different of `y^n = u` | `Place.differentExponent_add_one_eq_of_pow_eq_of_gcd_ord_eq_one`, `Place.differentExponent_eq_zero_of_pow_eq_of_dvd_ord`, `Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord`, `Place.ord_algebraMap_restrict` (`ord_{P'} f = e · ord_P f`), `Divisor.coeff_different` |
| zeros/poles | `Place.sum_ord_mul_degree_le_finrank`, `Divisor.degree_zeros/poles` (`= [F : k(x)]`), `Divisor.coeff_zeros`, `WeilDivisor.exists_pos_coeff_of_ne_zero` |
| places are rational | `Place.degree_eq_one_of_isAlgClosed_of_isFunctionField`, `Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one` (values), `Place.isIntegrallyClosedIn_of_degree_eq_one` (exact constants for free) |
| RR spaces & automorphisms | `riemannRochSpace`, `mem_riemannRochSpace_iff_neg_le_ord`, `one_mem_riemannRochSpace_iff`, `Divisor.dim_smul`, `mem_riemannRochSpace_smul_iff`, `Divisor.dim_sub_principal`, `Place.ord_smul_apply`, `WeilDivisor.coeff_smul/smul_ofPoint` (action of `F ≃ₐ[ℂ] F` on `Place ℂ F` and `Divisor ℂ F` is in `Place/Extension/Galois.lean` with base field `ℂ`) |
| finiteness | `finite_algEquiv_of_two_le_genus hF hex (fun _ ↦ Nat.cast_injective.injOn) hg` |
| lin. indep. from orders | `Place.linearIndependent_of_injective_ord` |
| group counting | `MulAction.index_stabilizer`, `Subgroup.index_mul_card`, `Subgroup.card_le_of_le`, `IntermediateField.fixingSubgroupEquiv`, `AlgEquiv.card_le` |
| Codex | `X13ModelWork.SexticExtension.transcendental_of_notMem_range`, `X18ModelWork/Automorphisms.lean` (`comap_injective`, final assembly), `X20ModelWork/ModularCount.lean` (`projectiveGroup_pm20`, `card_modularAut_gamma1 = 16`, `subgroup_eq_pm20`) |

Gotchas found: `Place.ord 0 = 0` (junk) — hence the `Vanish` predicate below; `ring` needs
`[CharZero K]` to simplify `2⁻¹` etc.; `IntermediateField.finrank_top : finrank ⊤ L = 1`
vs `finrank_top' : finrank K ⊤ = finrank K L`; `Finsupp.finsetSum_apply` (not
`finset_sum_apply`); `IsAlgClosed.algebraMap_surjective_of_isAlgebraic` does not exist (use
`transcendental_of_notMem_range`); `map_ne_zero` must be written `_root_.map_ne_zero` with
`Polynomial` open; `set … with h` does not rewrite later-introduced hypotheses.

## 2. State of the files

### `lean/Paper60/X20ModelWork/CyclicCover.lean` — **compiles, 0 errors** (built: `lake build Paper60.X20ModelWork.CyclicCover`, 8 s; `#print axioms` of everything = `propext, Classical.choice, Quot.sound`; no sorry).
Imports: `Paper60.X13ModelWork.SexticExtension.Result` and the Tau Ceti modules above. It is
generic over `{F : Type*} [Field F] [Algebra ℂ F]`.

* `qPoly s := 8 s³ - 8 s² + 1`; `map_qPoly`; `qPoly_factor (hr : r² = 5)`; `qPoly_deriv_ne_zero`
  (Bézout: `(-48/5 c + 1) q + (16/5 c² - 7/5 c - 3/5) q' = 1`); `qPoly_half`.
* `section Vanish` (generic `Place k F`): `Vanish Q n x := x = 0 ∨ n ≤ Q.ord x` with
  `mono/mul/mul_zero_right/zero_mul_left/add/neg/sub/pow/pow_zero`, `vanish_zero_iff`,
  `vanish_zero_algebraMap/natCast/ofNat/one`, `ord_ofNat`, `eq_zero_of_vanish_algebraMap`,
  `ord_algebraMap_add_of_vanish` (`ord (c + x) = 0` for `c ≠ 0`, `Vanish 1 x`),
  `eq_zero_of_vanish_algebraMap_add`, `Vanish.of_mul_left` (cancel a uniformizer),
  `coeffs_eq_zero_of_vanish_three` (`c₁ + c₂ t + c₃ t²` vanishing to order 3 ⇒ all zero).
* `structure Model (s w : F) : Prop` = `transcendental s ∧ w⁴ = qPoly s ∧ ℂ⟮s,w⟯ = ⊤`; then in
  `namespace Model` with `(m : Model s w)`:
  `gen : ℂ⟮s⟯`, `algebraMap_gen`, `algebraMap_qPoly_gen`, `s_ne_zero`, `qPoly_ne_zero`,
  `w_ne_zero`, `pow_eq_algebraMap`, `adjoin_w_eq_top : ℂ⟮s⟯⟮w⟯ = ⊤`, `isIntegral_w`,
  `finiteDimensional : FiniteDimensional ℂ⟮s⟯ F`, `finrank_le : … ≤ 4`, `hF : IsFunctionField ℂ F`,
  `degree_eq_one`, `hex : IsIntegrallyClosedIn ℂ F`, `exists_value` (a value `c` with
  `Vanish Q 1 (f - c)`), `unique_zero` (counting lemma), `adjoin_sub_eq`, `adjoin_inv_eq`,
  `transcendental_sub`, `transcendental_inv`.
* Ramified places: `ord_sub_root`, `exists_zeroPlace`, **`finrank_eq_four`**, `ord_qPoly_of_neg`,
  `exists_polePlace`; `polePlace` with `ord_s_polePlace = -4`, `ord_w_polePlace = -3`,
  `eq_polePlace_of_ord_neg`, `ord_s_nonneg`, `ord_w_nonneg`, `ord_sub_polePlace = -4`;
  `zeroPlace hc` with `ord_sub_zeroPlace = 4`, `ord_w_zeroPlace = 1`, `eq_zeroPlace_of_ord_pos`,
  `zeroPlace_ne_polePlace`, `ord_sub_zeroPlace_of_ne`, `zeroPlace_ne_zeroPlace`, `ord_sub_of_ne`,
  **`ord_w_eq_zero_of_ne`** (away from the four places `w` is a unit).
* `section Base`: `adjoin_gen_sub_eq_top`, `adjoin_gen_inv_eq_top`, `hF_base`, `hex_base`,
  `base_ord_eq_one` (a place of `ℂ(s)` has order ≤ 1 on a generator); with
  `[FiniteDimensional ℂ⟮s⟯ F]`: `restrict_ord_qPoly_eq_zero`, **`ramificationIdx_eq_one`**,
  `differentExponent_eq_zero`, `algebraMap_gen_sub`, **`ord_sub_eq_one`** (`s - c` is a
  uniformizer where `w` is a unit), `differentExponent_zeroPlace`/`polePlace` (`d + 1 = 4`).
* `section Roots` (`hr : r² = 5`): `qPoly_root₃/₄`, `eq_root_of_qPoly_eq_zero`, `root_ne₂₃/₂₄/₃₄`,
  `ramified hr : Fin 4 → Place ℂ F := ![polePlace, zeroPlace (1/2), zeroPlace ((1+r)/4), zeroPlace ((1-r)/4)]`,
  `ramified_injective`, `zeroPlace_mem_ramified`, `ord_w_eq_zero_of_forall_ne`,
  `differentExponent_ramified = 3`, `coeff_ofPoint_eq_ite`, `different_eq`
  (`Diff = 3 • ∑ ofPoint (ramified i)`), `degree_different = 12`, **`genus_eq_three`**.

### `scratch/x20/Canonical_draft.lean` — historical; superseded by `Canonical.lean` (see section 0)
Contains two parts to be re-inserted:
1. `hyperflex_relations` (goes in `section Vanish`): everything compiled except the last two
   `linear_combination`s (lines "constructor / ·linear_combination …"); from
   `h1 : -4 w₀³ β - q₁ = 0`, `h2 : 6 w₀² β² - q₂ = 0`, `h3 : -4 w₀ β³ - q₃ = 0`, `hq₀ : w₀⁴ = q₀`
   derive `3 q₁² = 8 q₀ q₂` and `q₁ q₂ = 6 q₀ q₃`. Verified certificates (Sage ideal lift):
   first: `linear_combination (12 * w₀ ^ 3 * β - 3 * q₁) * h1 + 8 * w₀ ^ 4 * h2 + 8 * q₂ * hq₀`
   (this one already compiled); second:
   `linear_combination (-q₂) * h1 + 4 * w₀ ^ 3 * β * h2 + 6 * w₀ ^ 4 * h3 + 6 * q₃ * hq₀`
   (the draft file has been corrected to this; it was the only error in part 1).
2. `section Canonical` (goes in `namespace Model` after `section Roots`): `genus_eq_three'`,
   `H := 4 • ofPoint polePlace`, `coeff_H`, `H_nonneg`, `degree_H`, `one/s/w_mem_H`,
   `basis := ![1, s, w]`, `basis_linearIndependent`, `span_basis_le`, `three_le_dim_H`,
   `H_canonical`, `H_isRiemannRochDivisor`, `dim_H = 3`, `span_basis_eq`, `exists_eq_of_mem_H`,
   `dim_four_ofPoint` (RR at `4Q`), `four_ofPoint_nonneg`, `qPoly_add` (Taylor), and the main
   **`eq_ramified_of_three_le_dim`** (Lemma A), fully written. Errors reported by Lean at
   handoff, all mechanical:
   * `basis` was declared `def basis : Fin 3 → F := ![1, s, w]` without `m`, so `m.basis` is
     invalid: either `omit m in def basis …` and write `basis (s := s) (w := w)`, or make it
     `def basis (_m : Model s w) …`.
   * `D.dim` on `(4 : ℤ) • ofPoint Q` is elaborated as `Finsupp` — write
     `Divisor.dim ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q)` (type ascription
     `(… : Divisor ℂ F)`) throughout, including in the statement of Lemma A.
   * `rw [hw0, …] at hw₀` fails because `w₀'` is a `set` variable: use
     `simp only [hw₀', hw0, map_zero, sub_zero] at hw₀` or avoid `set`.
   * `if_neg` deprecated → `ite_eq_right`/`if_neg` still works (warning only).
   * `omit m in` for `four_ofPoint_nonneg`, `qPoly_add`.
   The Bézout certificate at the end (`(3/20 s₀² - 3/110 s₀ + 13/220)·C₁ + (-3/20 s₀³ + 17/220 s₀² - 13/110 s₀ + 51/880)·C₂ = 1`
   with `C₁ = 3q₁² - 8q₀q₂`, `C₂ = q₁q₂ - 6q₀q₃`) is verified in `scratch/x20/certs.sage`.

No other files were created under `X20ModelWork/`. `AutomorphismBound.lean` and
`Classification.lean` do not exist yet.

## 3. Next steps as planned at the first handoff (all done; see section 0 for the deviations)

1. Re-insert and fix the two parts of `Canonical_draft.lean` (≈ 30 min).
2. **Linear equivalence** `(4 : ℤ) • ofPoint (zeroPlace hc) - Divisor.principal m.hF (Units.mk0 (s - c) _) = m.H`
   by `WeilDivisor.ext` with `Divisor.coeff_principal = ord`, using `ord_sub_zeroPlace = 4`,
   `ord_sub_polePlace = -4`, `ord_sub_of_ne = 0`. Hence `dim (4 • ofPoint (zeroPlace hc)) = 3`
   (`Divisor.dim_sub_principal`).
3. **Action.** `smul_H (σ) : σ • m.H = 4 • ofPoint (σ • polePlace)` (ext, `coeff_smul`,
   `coeff_zsmul`, `coeff_ofPoint_eq_ite`, `inv_smul_eq_iff`); with `Divisor.dim_smul` and
   Lemma A: `∃ i, σ • polePlace = ramified hr i`, and `∃ i, σ • zeroPlace hc = ramified hr i`.
4. **Line lemma at a hyperflex** (`Vanish`-style, uses `ord_w_zeroPlace = 1`,
   `ord_sub_zeroPlace = 4`, `ord_add_eq_min_of_ord_ne`):
   `2 ≤ (zeroPlace hc).ord (α' + β' s + γ' w) → γ = 0 ∧ α + β c = 0`.
5. **Stabilizer** `σ • polePlace = polePlace → σ s = s`:
   `s ∈ L(H)` ⇒ `σ s ∈ L(σ•H) = L(H)` ⇒ `σ s = a₀ + a₁ s + a₂ w` (`exists_eq_of_mem_H`).
   For `k = 1,2,3` (places `Zₖ = ramified hr k`, roots `cₖ`): `σ • Zₖ = ramified hr (πk)` with
   `πk ≠ 0` (else `σ•Zₖ = σ•P₁` ⇒ `Zₖ = P₁`), `π` injective (`smul_left_cancel_iff`,
   `ramified_injective`); `(σ • Zₖ).ord (σ (s - cₖ)) = Zₖ.ord (s - cₖ) = 4` (`Place.ord_smul_apply`)
   and `σ (s - cₖ) = (a₀ - cₖ)' + a₁' s + a₂' w`, so the line lemma gives `a₂ = 0` and
   `Eₖ : a₀ - cₖ + a₁ c_{πk} = 0`. Case split on the 6 bijections `π` of `{1,2,3}`
   (`c₁ = 1/2, c₂ = (1+r)/4, c₃ = (1-r)/4`): identity ⇒ `a₁ = 1, a₀ = 0`; the five others are
   contradictory. **√5 data** (Sage, `scratch/x20/certs.sage`, permutation (π1,π2,π3)):
   `N := (c₂-c₁)(c_{π1}-c_{π3}) - (c₃-c₁)(c_{π1}-c_{π2}) = (c_{π1}-c_{π3})(E₁-E₂) - (c_{π1}-c_{π2})(E₁-E₃)`
   equals `κ (r² - 5) + (u + v r)` with
   (1,3,2): u=0, v=1/4, κ=0; (2,1,3): u=7/8, v=-1/8, κ=3/16; (2,3,1): u=1, v=0, κ=3/16;
   (3,1,2): u=-1, v=0, κ=-3/16; (3,2,1): u=-7/8, v=-1/8, κ=-3/16.
   So `linear_combination (c_{π1}-c_{π3}) * E₁ - (c_{π1}-c_{π3}) * E₂ - (c_{π1}-c_{π2}) * E₁ + (c_{π1}-c_{π2}) * E₃ - κ * hr`
   proves `u + v r = 0`, and a helper `aux (hr) (u v : ℚ) (h : u + v r = 0) (huv : u² - 5v² ≠ 0) : False`
   (multiply by `u - v r`) finishes.
   Then `stabilizer G P₁ ≤ ℂ⟮s⟯.fixingSubgroup` (`IntermediateField.mem_fixingSubgroup_iff`;
   to pass from `σ s = s` to `∀ x ∈ ℂ⟮s⟯, σ x = x` use `IntermediateField.fixedField (zpowers σ)`
   and `adjoin_simple_le_iff`, or the `ratFuncEmb` trick of `X18ModelWork/Automorphisms.lean`
   `mem_fixing_iff`).
6. **Count.** `Finite G` from `finite_algEquiv_of_two_le_genus`; `(orbit G P₁).ncard ≤ 4`
   (`Set.ncard_le_ncard` into `Set.range (ramified hr)`, `Set.ncard_range_of_injective`,
   `Nat.card_fin`); `Nat.card (stabilizer) ≤ 4` via `Subgroup.card_le_of_le`,
   `Nat.card_congr (fixingSubgroupEquiv ℂ⟮s⟯).toEquiv`, `Nat.card_eq_fintype_card`,
   `AlgEquiv.card_le`, `finrank_eq_four`; `Subgroup.index_mul_card` + `MulAction.index_stabilizer`
   ⇒ `Nat.card (F ≃ₐ[ℂ] F) ≤ 16`. State it as `Model.card_algEquiv_le`.
7. **`AutomorphismBound.lean`** (imports `CyclicCover`, `CyclicQuartic`, `QuarticIdentity`,
   `X18ModelWork.Automorphisms` for the pattern): build the `Model` on `F20curve`:
   from `exists_cyclic_quartic_generators` take `u z`; `s := u⁻¹`, `w := z * u⁻¹`;
   `w⁴ = qPoly s` by `field_simp` from `z⁴ = binaryQuartic u 1`; `ℂ⟮s, w⟯ = ⊤` since
   `u = s⁻¹, z = w / s`; `Transcendental ℂ u`: if `u = algebraMap c` then `z` is algebraic
   (`IsAlgebraic.of_pow`), so `⊤ = ℂ⟮u,z⟯ ≤ algebraicClosure ℂ F` (`mem_algebraicClosure_iff`),
   so the eta coordinate `f` of `exists_quartic_coordinates` is algebraic, hence constant
   (`transcendental_of_notMem_range` contrapositive), contradicting `x_order_infty hf = -4`
   (`MeromorphicFunction.order_nonneg_iff` with `coe_algebraMap`; namespace
   `TauCeti.RiemannSurface.MeromorphicFunction`). Then copy `comap_injective`, `finite_aut`,
   `card_aut_le`, `isModular`, `card_aut` from `X18ModelWork/Automorphisms.lean` with 18→20 and
   `card_modularAut_gamma1` from `X20ModelWork/ModularCount.lean`.
8. **`Classification.lean`**: copy `X18ModelWork/Classification.lean` verbatim with
   `pm18→pm20`, `projectiveGroup_pm18→projectiveGroup_pm20`, `subgroup_eq_pm18→subgroup_eq_pm20`,
   `genus_pm18→genus_pm20` (= 3), `card_modularAut_pm18→card_modularAut_pm20` (= 16),
   `isModular_pm18→isModular_pm20`; `result_for_level` and `invariants_for_level` then go through
   unchanged (`isExceptionalLevel_iff` simp closes the right-to-left direction).

Estimated remaining effort: 1–2 working days for an experienced Lean worker; the mathematics
is fully settled and every needed library lemma has been located.

## 4. Commands, scratch, scripts

* Environment: `export PATH="$HOME/.elan/bin:$PATH"`; work in `~/automorphisms_XDelta_x20/lean`.
* Check a file (fast, ≈ 10–60 s, no writes): `systemd-run --user --scope --quiet -p MemoryMax=60G -p MemorySwapMax=0 lake env lean Paper60/X20ModelWork/CyclicCover.lean`
* Build (serialized, capped): `flock .lake/claude-build.lock systemd-run --user --scope --quiet -p MemoryMax=150G -p MemorySwapMax=0 env LEAN_NUM_THREADS=4 lake build Paper60.X20ModelWork.CyclicCover`
  (the prerequisite Paper60 modules `X20ModelWork.{CyclicQuartic,ModularCount,…}`,
  `X18ModelWork.Automorphisms`, `MainStatement` are already built in this worktree; the first
  build took a few minutes, `scratch/x20_build1.log`; CyclicCover 8 s, `scratch/x20_build2.log`).
* **Never import an unbuilt Tau Ceti module** (it would compile into `~/Documents/Codex/…`).
  Test: `ls $(readlink -f .lake/packages/TauCeti)/.lake/build/lib/lean/TauCeti/<path>.olean`.
* Scratch (`~/automorphisms_XDelta_x20/scratch/x20/`): `Probe.lean`, `Probe2.lean`, `Probe3.lean`,
  `Probe4.lean` (`#check` lists of all lemma names used/needed; run with `lake env lean`),
  `Axioms.lean` (`#print axioms`), `Canonical_draft.lean` (unfinished Lean, see §2),
  `certs.sage` (Bézout certificates for `C₁, C₂` and for `q, q'`; the five permutation
  invariants; run `sage certs.sage`).
* Paper source: `~/overleaf_automorphisms_X1/main.tex` §8.1; model data `../logs/models/t_small.log`.
