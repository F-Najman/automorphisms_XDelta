import Paper60.NearHurwitzWork.L28Genus
import Paper60.NearHurwitzWork.Exclude
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 6 (zero based): `X_Δ(28)`, `Δ = ⟨-1, 13, 15⟩`, genus `4`,
`36` modular automorphisms; partial result `#Aut ∈ {36, 72, 108, 144, 252}`

* **Genus** (`L28Genus`): `g = 4`.
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 252` or `#Aut ≤ 48 (g - 1) = 144`.
* **Divisibility**: the `36` modular automorphisms (`table1_modularAutomorphisms 6`) form a
  subgroup, so `36 ∣ #Aut`.

So `#Aut = k · 36` with `k ∈ {1, 2, 3, 4, 7}`.

**Why the fixed-point method of rows 36, 40, 41 does not finish this row.** For `k ∈ {2, 3, 4, 7}`
the order `k · 36` exceeds `12 (g - 1)`, and the gap lemma leaves the triangle signatures `k = 2`:
`(2, 3, 12)`, `(2, 4, 6)`, `(3, 3, 4)`; `k = 3`: `(2, 3, 9)`; `k = 4`: `(2, 3, 8)`; `k = 7`:
`(2, 3, 7)`. The modular automorphisms are induced by the normalizer of `Γ_Δ(28)`, which is
conjugate to `Γ₀(7)⁺` (`thm:normalizer` of the paper); the action of the modular group on `X_Δ(28)`
has signature `(0; 2, 2, 2, 3)` (cone points: two of order `2` and one of order `3` from the
elliptic points of `Γ₀(7)⁺`, and the `18` cusps, with ramification `2`), so every cone order of the
modular group is `2` or `3`, and each of these signatures contains `2` and `3`: no fixed point of a
modular automorphism can exclude any `k`. For `k = 2` the modular signature is moreover an index-two
subsignature of one of the candidate signatures, so finer orbifold arguments do not exclude it
either. -/

namespace Paper60.NearHurwitzWork.L28

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X28 := Analytic.Curve H

noncomputable instance : CompactSpace X28 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X28 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(28)`. -/
abbrev K28 := MeromorphicFunction X28

theorem k28_genus : TauCeti.genus ℂ K28 = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X28)).trans genus_H)

instance finiteFieldAut : Finite (K28 ≃ₐ[ℂ] K28) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k28_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X28) (Y := X28)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K28 ≃ₐ[ℂ] K28) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X28) (Y := X28))

/-- The `36` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 36 := by
  have h := table1_modularAutomorphisms (6 : Fin 42)
  exact h

theorem dvd_card_aut : 36 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K28 : ℚ) - 2 = 6 := by
  rw [k28_genus]; norm_num

/-- **`#Aut(X_Δ(28)) ∈ {36, 72, 108, 144, 252}`.** -/
theorem card_aut_mem :
    Nat.card (Analytic.Aut H) ∈ ({36, 72, 108, 144, 252} : Finset ℕ) := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K28)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k28_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k28_genus] at hgap
  have hge : 36 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  obtain ⟨m, hm⟩ := dvd_card_aut
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Paper60.NearHurwitzWork.L28

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 6** (partial): `X_Δ(28)` with `Δ = ⟨-1, 13, 15⟩` has genus `4`, `36` modular
automorphisms, and `#Aut ∈ {36, 72, 108, 144, 252}`. -/
theorem table1_row6_genus_card_aut_mem :
    let r := NormalizerLean.Table1.entries (6 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 4 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} = 36 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({36, 72, 108, 144, 252} : Finset ℕ) := by
  intro r
  exact ⟨L28.genus_H, L28.modular_card, L28.card_aut_mem⟩

end Paper60.NearHurwitzWork
