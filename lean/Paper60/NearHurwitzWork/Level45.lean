import Paper60.NearHurwitzWork.L45Genus
import Paper60.NearHurwitzWork.Exclude
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 20 (zero based): `X_Δ(45)`, `Δ = ⟨-1, 34⟩`, genus `5`,
`48` modular automorphisms; partial result `#Aut ∈ {48, 96, 144, 192, 336}`

* **Genus** (`L45Genus`): `g = 5`.
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 336` or `#Aut ≤ 48 (g - 1) = 192`.
* **Divisibility**: the `48` modular automorphisms (`table1_modularAutomorphisms 20`) form a
  subgroup, so `48 ∣ #Aut`.

So `#Aut = k · 48` with `k ∈ {1, 2, 3, 4, 7}`.

**Why the fixed-point method of rows 36, 40, 41 does not finish this row.** For `k ∈ {2, 3, 4, 7}`
the order `k · 48` exceeds `12 (g - 1)`, and the gap lemma leaves the triangle signatures `k = 2`:
`(2, 3, 12)`, `(2, 4, 6)`, `(3, 3, 4)`; `k = 3`: `(2, 3, 9)`; `k = 4`: `(2, 3, 8)`; `k = 7`:
`(2, 3, 7)`. The modular automorphisms are induced by the normalizer of `Γ_Δ(45)`, which is
conjugate to `Γ₀(5)⁺` (`thm:normalizer` of the paper); the action of the modular group on `X_Δ(45)`
has signature `(0; 2, 2, 2, 3)` (cone points: three of order `2` from the elliptic points of
`Γ₀(5)⁺`, and the `16` cusps, with ramification `3`), so every cone order of the modular group is
`2` or `3`, and each of these signatures contains `2` and `3`: no fixed point of a modular
automorphism can exclude any `k`. For `k = 2` the modular signature is moreover an index-two
subsignature of one of the candidate signatures, so finer orbifold arguments do not exclude it
either. -/

namespace Paper60.NearHurwitzWork.L45

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X45 := Analytic.Curve H

noncomputable instance : CompactSpace X45 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X45 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(45)`. -/
abbrev K45 := MeromorphicFunction X45

theorem k45_genus : TauCeti.genus ℂ K45 = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X45)).trans genus_H)

instance finiteFieldAut : Finite (K45 ≃ₐ[ℂ] K45) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k45_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X45) (Y := X45)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K45 ≃ₐ[ℂ] K45) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X45) (Y := X45))

/-- The `48` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 48 := by
  have h := table1_modularAutomorphisms (20 : Fin 42)
  exact h

theorem dvd_card_aut : 48 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K45 : ℚ) - 2 = 8 := by
  rw [k45_genus]; norm_num

/-- **`#Aut(X_Δ(45)) ∈ {48, 96, 144, 192, 336}`.** -/
theorem card_aut_mem :
    Nat.card (Analytic.Aut H) ∈ ({48, 96, 144, 192, 336} : Finset ℕ) := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K45)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k45_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k45_genus] at hgap
  have hge : 48 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  obtain ⟨m, hm⟩ := dvd_card_aut
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Paper60.NearHurwitzWork.L45

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 20** (partial): `X_Δ(45)` with `Δ = ⟨-1, 34⟩` has genus `5`, `48` modular
automorphisms, and `#Aut ∈ {48, 96, 144, 192, 336}`. -/
theorem table1_row20_genus_card_aut_mem :
    let r := NormalizerLean.Table1.entries (20 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} = 48 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({48, 96, 144, 192, 336} : Finset ℕ) := by
  intro r
  exact ⟨L45.genus_H, L45.modular_card, L45.card_aut_mem⟩

end Paper60.NearHurwitzWork
