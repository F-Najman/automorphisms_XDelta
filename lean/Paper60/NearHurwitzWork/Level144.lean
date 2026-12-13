import Paper60.NearHurwitzWork.L144Genus
import Paper60.NearHurwitzWork.L144Twelve
import Paper60.NearHurwitzWork.Exclude
import Paper60.NearHurwitzWork.GapChecks
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 40 (zero based): `X_Δ(144)`, `Δ = ⟨-1, 11, 71⟩`, genus `25`, exactly `576`
automorphisms, all modular

* **Genus** (`L144Genus`): `g = 25` (index `576`, no elliptic points, `48` cusps).
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 2016` or `#Aut ≤ 48 (g - 1) = 1152`.
* **Divisibility**: the `576` modular automorphisms (`table1_modularAutomorphisms 40`) form a
  subgroup, so `576 ∣ #Aut`.  Since `576 ∤ 2016`, `#Aut ∈ {576, 1152}`.
* **Excluding `1152 = 48 (g - 1)`.**  Riemann–Hurwitz for `X → X/Aut`,
  `1152 (2γ - 2 + ∑ (1 - 1/eᵢ)) = 48`, forces `γ = 0` and `{eᵢ} = {2, 3, 8}`
  (`NearHurwitzWork.three_of_branch` and the check `triple_1152_48`).  But the modular
  automorphism `τ ↦ τ + 1/12` (`L144Twelve`) has order `12` and fixes the cusp `∞`, so `12`
  divides the ramification index of that place, which is one of `2, 3, 8`: a contradiction.

So `#Aut = 576`, and the modular subgroup, of order `576`, is everything. -/

namespace Paper60.NearHurwitzWork.L144

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X144 := Analytic.Curve H

noncomputable instance : CompactSpace X144 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X144 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(144)`. -/
abbrev K144 := MeromorphicFunction X144

theorem k144_genus : TauCeti.genus ℂ K144 = 25 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X144)).trans genus_H)

instance finiteFieldAut : Finite (K144 ≃ₐ[ℂ] K144) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k144_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X144) (Y := X144)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K144 ≃ₐ[ℂ] K144) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X144) (Y := X144))

/-- The `576` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 576 := by
  have h := table1_modularAutomorphisms (40 : Fin 42)
  exact h

theorem dvd_card_aut : 576 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K144 : ℚ) - 2 = 48 := by
  rw [k144_genus]; norm_num

/-- **`X_Δ(144)` does not have `1152` automorphisms.** -/
theorem card_aut_ne_1152 : Nat.card (Analytic.Aut H) ≠ 1152 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_fixed (X := X144) [2, 3, 8] D1152 mem_D1152 triple_1152_48
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two tAut x0 tAut_x0
    (by rw [orderOf_tAut]; norm_num) (by rw [orderOf_tAut]; decide)

/-- **`#Aut(X_Δ(144)) = 576`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 576 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K144)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k144_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k144_genus] at hgap
  have hge : 576 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have hne := card_aut_ne_1152
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end Paper60.NearHurwitzWork.L144

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 40**: `X_Δ(144)` with `Δ = ⟨−1, 11, 71⟩` has genus `25` and exactly `576`
automorphisms, all of them modular. -/
theorem table1_row40_genus_full_aut :
    let r := NormalizerLean.Table1.entries (40 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 25 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 576 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 576 := L144.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 576 := L144.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L144.finiteAut
  refine ⟨L144.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60.NearHurwitzWork
