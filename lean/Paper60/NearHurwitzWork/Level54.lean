import Paper60.NearHurwitzWork.L54Genus
import Paper60.NearHurwitzWork.Exclude
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 27 (zero based): `X_Δ(54)`, `Δ = ⟨-1, 35⟩`, genus `10`,
`108` modular automorphisms; partial result `#Aut ∈ {108, 216, 324, 432, 756}`

* **Genus** (`L54Genus`): `g = 10`.
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 756` or `#Aut ≤ 48 (g - 1) = 432`.
* **Divisibility**: the `108` modular automorphisms (`table1_modularAutomorphisms 27`) form a
  subgroup, so `108 ∣ #Aut`.

So `#Aut = k · 108` with `k ∈ {1, 2, 3, 4, 7}`.

**Why the fixed-point method of rows 36, 40, 41 does not finish this row.** For `k ∈ {2, 3, 4, 7}`
the order `k · 108` exceeds `12 (g - 1)`, and the gap lemma leaves the triangle signatures `k = 2`:
`(2, 3, 12)`, `(2, 4, 6)`, `(3, 3, 4)`; `k = 3`: `(2, 3, 9)`; `k = 4`: `(2, 3, 8)`; `k = 7`:
`(2, 3, 7)`. The modular automorphisms are induced by the normalizer of `Γ_Δ(54)`, which is
conjugate to `Γ₀(6)⁺` (`thm:normalizer` of the paper); the action of the modular group on `X_Δ(54)`
has signature `(0; 2, 2, 2, 3)` (cone points: three of order `2` from the elliptic points of
`Γ₀(6)⁺`, and the `36` cusps, with ramification `3`), so every cone order of the modular group is
`2` or `3`, and each of these signatures contains `2` and `3`: no fixed point of a modular
automorphism can exclude any `k`. For `k = 2` the modular signature is moreover an index-two
subsignature of one of the candidate signatures, so finer orbifold arguments do not exclude it
either. -/

namespace Paper60.NearHurwitzWork.L54

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X54 := Analytic.Curve H

noncomputable instance : CompactSpace X54 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X54 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(54)`. -/
abbrev K54 := MeromorphicFunction X54

theorem k54_genus : TauCeti.genus ℂ K54 = 10 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X54)).trans genus_H)

instance finiteFieldAut : Finite (K54 ≃ₐ[ℂ] K54) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k54_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X54) (Y := X54)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K54 ≃ₐ[ℂ] K54) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X54) (Y := X54))

/-- The `108` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 108 := by
  have h := table1_modularAutomorphisms (27 : Fin 42)
  exact h

theorem dvd_card_aut : 108 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K54 : ℚ) - 2 = 18 := by
  rw [k54_genus]; norm_num

/-- **`#Aut(X_Δ(54)) ∈ {108, 216, 324, 432, 756}`.** -/
theorem card_aut_mem :
    Nat.card (Analytic.Aut H) ∈ ({108, 216, 324, 432, 756} : Finset ℕ) := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K54)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k54_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k54_genus] at hgap
  have hge : 108 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  obtain ⟨m, hm⟩ := dvd_card_aut
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Paper60.NearHurwitzWork.L54

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 27** (partial): `X_Δ(54)` with `Δ = ⟨-1, 35⟩` has genus `10`, `108` modular
automorphisms, and `#Aut ∈ {108, 216, 324, 432, 756}`. -/
theorem table1_row27_genus_card_aut_mem :
    let r := NormalizerLean.Table1.entries (27 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 10 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} = 108 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({108, 216, 324, 432, 756} : Finset ℕ) := by
  intro r
  exact ⟨L54.genus_H, L54.modular_card, L54.card_aut_mem⟩

end Paper60.NearHurwitzWork
