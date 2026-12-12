import Paper60.NearHurwitzWork.L192Genus
import Paper60.NearHurwitzWork.L192Six
import Paper60.NearHurwitzWork.Exclude
import Paper60.NearHurwitzWork.GapChecks
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 41 (zero based): `X_Δ(192)`, `Δ = ⟨-1, 91, 191⟩`, genus `41`, exactly `384`
automorphisms, all modular

* **Genus** (`L192Genus`): `g = 41` (index `768`, no elliptic points, `48` cusps).
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 3360` or `#Aut ≤ 48 (g - 1) = 1920`.
* **Divisibility**: the `384` modular automorphisms (`table1_modularAutomorphisms 41`) form a
  subgroup, so `384 ∣ #Aut`, and `#Aut ∈ {384, 768, 1152, 1536, 1920}` (`384 ∤ 3360`).
* **Riemann–Hurwitz** for `X → X/Aut` with `K = 2g - 2 = 80` (`NearHurwitzWork.three_of_branch`
  and the checks `triple_n_80`): `n = 1152` and `n = 1536` admit no branch data, `n = 768` forces
  the signature `(0; 2, 3, 16)` and `n = 1920 = 48 (g - 1)` forces `(0; 2, 3, 8)`.  In the last
  two cases the modular automorphism `eAut` of `L192Six` (the order-six elliptic element
  `(1/√192)(24 -1; 192 0)` of the normalizer, conjugate to that of `Γ₀(3)+`) has a fixed point,
  so `6` divides one of the branch indices: a contradiction.

So `#Aut = 384`, and the modular subgroup, of order `384`, is everything. -/

namespace Paper60.NearHurwitzWork.L192

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X192 := Analytic.Curve H

noncomputable instance : CompactSpace X192 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X192 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(192)`. -/
abbrev K192 := MeromorphicFunction X192

theorem k192_genus : TauCeti.genus ℂ K192 = 41 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X192)).trans genus_H)

instance finiteFieldAut : Finite (K192 ≃ₐ[ℂ] K192) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k192_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X192) (Y := X192)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K192 ≃ₐ[ℂ] K192) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X192) (Y := X192))

/-- The `384` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 384 := by
  have h := table1_modularAutomorphisms (41 : Fin 42)
  exact h

theorem dvd_card_aut : 384 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K192 : ℚ) - 2 = 80 := by
  rw [k192_genus]; norm_num

/-- **`X_Δ(192)` does not have `1152` automorphisms** (no admissible branch data). -/
theorem card_aut_ne_1152 : Nat.card (Analytic.Aut H) ≠ 1152 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_nil (X := X192) D1152 mem_D1152 triple_1152_80
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two

/-- **`X_Δ(192)` does not have `1536` automorphisms** (no admissible branch data). -/
theorem card_aut_ne_1536 : Nat.card (Analytic.Aut H) ≠ 1536 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_nil (X := X192) D1536 mem_D1536 triple_1536_80
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two

/-- **`X_Δ(192)` does not have `768` automorphisms** (the signature would be
`(0; 2, 3, 16)`, but the modular automorphism `eAut` of order `6` has a fixed point). -/
theorem card_aut_ne_768 : Nat.card (Analytic.Aut H) ≠ 768 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_fixed (X := X192) [2, 3, 16] D768 mem_D768 triple_768_80
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two eAut x1 eAut_x1
    (by rw [orderOf_eAut]; norm_num) (by rw [orderOf_eAut]; decide)

/-- **`X_Δ(192)` does not have `1920` automorphisms** (the signature would be
`(0; 2, 3, 8)`, but the modular automorphism `eAut` of order `6` has a fixed point). -/
theorem card_aut_ne_1920 : Nat.card (Analytic.Aut H) ≠ 1920 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_fixed (X := X192) [2, 3, 8] D1920 mem_D1920 triple_1920_80
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two eAut x1 eAut_x1
    (by rw [orderOf_eAut]; norm_num) (by rw [orderOf_eAut]; decide)

/-- **`#Aut(X_Δ(192)) = 384`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 384 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K192)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k192_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k192_genus] at hgap
  have hge : 384 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have := card_aut_ne_768
  have := card_aut_ne_1152
  have := card_aut_ne_1536
  have := card_aut_ne_1920
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end Paper60.NearHurwitzWork.L192

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 41**: `X_Δ(192)` with `Δ = ⟨−1, 91, 191⟩` has genus `41` and exactly `384`
automorphisms, all of them modular. -/
theorem table1_row41_genus_full_aut :
    let r := NormalizerLean.Table1.entries (41 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 41 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 384 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 384 := L192.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 384 := L192.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L192.finiteAut
  refine ⟨L192.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60.NearHurwitzWork
