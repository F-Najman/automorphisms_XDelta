import Paper60.NearHurwitzWork.L40bGenus
import Paper60.NearHurwitzWork.Exclude
import Paper60.NearHurwitzWork.GapChecks2
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 17 (zero based): `X_Δ(40)`, `Δ = ⟨-1, 9, 21, 31⟩`, genus `5`,
`32` modular automorphisms; partial result `#Aut ∈ {32, 64, 96, 160, 192}`

* **Genus** (`L40bGenus`): `g = 5`.
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 336` or `#Aut ≤ 48 (g - 1) = 192`.
* **Divisibility**: the `32` modular automorphisms (`table1_modularAutomorphisms 17`) form a
  subgroup, so `32 ∣ #Aut`.
* **Riemann–Hurwitz** for `X → X/Aut` with `K = 2g - 2 = 8`: `n = 128 = 4 · 32` admits no
  branch data (`NearHurwitzWork.three_of_branch` and the check `triple_128_8`).

So `#Aut = k · 32` with `k ∈ {1, 2, 3, 5, 6}`.

**Why the fixed-point method of rows 36, 40, 41 does not finish this row.** For `k ∈ {2, 3, 5, 6}`
the order `k · 32` exceeds `12 (g - 1)`, and the gap lemma leaves the triangle signatures `k = 2`:
`(2, 4, 8)`; `k = 3`: `(2, 3, 12)`, `(2, 4, 6)`, `(3, 3, 4)`; `k = 5`: `(2, 4, 5)`; `k = 6`:
`(2, 3, 8)`. The modular automorphisms are induced by the normalizer of `Γ_Δ(40)`, which is
conjugate to `Γ₀(10)⁺` (`thm:normalizer` of the paper); the action of the modular group on `X_Δ(40)`
has signature `(0; 2, 2, 2, 4)` (cone points: two of order `2` and one of order `4` from the
elliptic points of `Γ₀(10)⁺`, and the `16` cusps, with ramification `2`), so every cone order of the
modular group is `2` or `4`, and each of these signatures has an index divisible by `4`: no fixed
point of a modular automorphism can exclude any `k`. For `k = 2` the modular signature is moreover
an index-two subsignature of one of the candidate signatures, so finer orbifold arguments do not
exclude it either. -/

namespace Paper60.NearHurwitzWork.L40b

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X40b := Analytic.Curve H

noncomputable instance : CompactSpace X40b :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X40b :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(40)`. -/
abbrev K40b := MeromorphicFunction X40b

theorem k40b_genus : TauCeti.genus ℂ K40b = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X40b)).trans genus_H)

instance finiteFieldAut : Finite (K40b ≃ₐ[ℂ] K40b) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k40b_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X40b) (Y := X40b)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K40b ≃ₐ[ℂ] K40b) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X40b) (Y := X40b))

/-- The `32` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 32 := by
  have h := table1_modularAutomorphisms (17 : Fin 42)
  exact h

theorem dvd_card_aut : 32 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K40b : ℚ) - 2 = 8 := by
  rw [k40b_genus]; norm_num

/-- **`X_Δ(40)` does not have `128` automorphisms** (no admissible branch data). -/
theorem card_aut_ne_128 : Nat.card (Analytic.Aut H) ≠ 128 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_nil (X := X40b) Dv128 mem_Dv128 triple_128_8
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two

/-- **`#Aut(X_Δ(40)) ∈ {32, 64, 96, 160, 192}`.** -/
theorem card_aut_mem :
    Nat.card (Analytic.Aut H) ∈ ({32, 64, 96, 160, 192} : Finset ℕ) := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K40b)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k40b_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k40b_genus] at hgap
  have hge : 32 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have := card_aut_ne_128
  obtain ⟨m, hm⟩ := dvd_card_aut
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Paper60.NearHurwitzWork.L40b

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 17** (partial): `X_Δ(40)` with `Δ = ⟨-1, 9, 21, 31⟩` has genus `5`, `32` modular
automorphisms, and `#Aut ∈ {32, 64, 96, 160, 192}`. -/
theorem table1_row17_genus_card_aut_mem :
    let r := NormalizerLean.Table1.entries (17 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} = 32 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({32, 64, 96, 160, 192} : Finset ℕ) := by
  intro r
  exact ⟨L40b.genus_H, L40b.modular_card, L40b.card_aut_mem⟩

end Paper60.NearHurwitzWork
