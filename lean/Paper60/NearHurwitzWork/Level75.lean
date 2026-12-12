import Paper60.NearHurwitzWork.L75Genus
import Paper60.NearHurwitzWork.L75Six
import Paper60.NearHurwitzWork.Exclude
import Paper60.NearHurwitzWork.GapChecks
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 36 (zero based): `X_Δ(75)`, `Δ = ⟨-1, 59⟩`, genus `17`, exactly `240`
automorphisms, all modular

* **Genus** (`L75Genus`): `g = 17` (index `480`, no elliptic points, `48` cusps).
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 1344` or `#Aut ≤ 48 (g - 1) = 768`.
* **Divisibility**: the `240` modular automorphisms (`table1_modularAutomorphisms 36`) form a
  subgroup, so `240 ∣ #Aut`, and `#Aut ∈ {240, 480, 720}` (`240 ∤ 1344`).
* **Riemann–Hurwitz** for `X → X/Aut` with `K = 2g - 2 = 32` (`NearHurwitzWork.three_of_branch`
  and the checks `triple_n_32`): `n = 720 = 45 (g - 1)` admits no branch data, and
  `n = 480 = 30 (g - 1)` forces the signature `(0; 2, 3, 10)`.  The modular automorphism `eAut`
  of `L75Six` (the order-six elliptic element `(1/√75)(15 -1; 75 0)` of the normalizer, which is
  not contained in the normalizer of `Γ₀(75)`) has a fixed point, so `6` divides one of `2, 3, 10`:
  a contradiction.

So `#Aut = 240`, and the modular subgroup, of order `240`, is everything. -/

namespace Paper60.NearHurwitzWork.L75

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X75 := Analytic.Curve H

noncomputable instance : CompactSpace X75 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X75 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(75)`. -/
abbrev K75 := MeromorphicFunction X75

theorem k75_genus : TauCeti.genus ℂ K75 = 17 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X75)).trans genus_H)

instance finiteFieldAut : Finite (K75 ≃ₐ[ℂ] K75) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k75_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X75) (Y := X75)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K75 ≃ₐ[ℂ] K75) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X75) (Y := X75))

/-- The `240` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 240 := by
  have h := table1_modularAutomorphisms (36 : Fin 42)
  exact h

theorem dvd_card_aut : 240 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K75 : ℚ) - 2 = 32 := by
  rw [k75_genus]; norm_num

/-- **`X_Δ(75)` does not have `720` automorphisms** (no admissible branch data). -/
theorem card_aut_ne_720 : Nat.card (Analytic.Aut H) ≠ 720 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_nil (X := X75) D720 mem_D720 triple_720_32
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two

/-- **`X_Δ(75)` does not have `480` automorphisms** (the signature would be
`(0; 2, 3, 10)`, but the modular automorphism `eAut` of order `6` has a fixed point). -/
theorem card_aut_ne_480 : Nat.card (Analytic.Aut H) ≠ 480 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_fixed (X := X75) [2, 3, 10] D480 mem_D480 triple_480_32
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two eAut x1 eAut_x1
    (by rw [orderOf_eAut]; norm_num) (by rw [orderOf_eAut]; decide)

/-- **`#Aut(X_Δ(75)) = 240`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 240 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K75)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k75_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k75_genus] at hgap
  have hge : 240 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have := card_aut_ne_480
  have := card_aut_ne_720
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end Paper60.NearHurwitzWork.L75

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 36**: `X_Δ(75)` with `Δ = ⟨−1, 59⟩` has genus `17` and exactly `240`
automorphisms, all of them modular. -/
theorem table1_row36_genus_full_aut :
    let r := NormalizerLean.Table1.entries (36 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 17 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 240 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 240 := L75.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 240 := L75.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L75.finiteAut
  refine ⟨L75.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60.NearHurwitzWork
