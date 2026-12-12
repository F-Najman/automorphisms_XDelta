import Paper60.NearHurwitzWork.L40aGenus
import Paper60.NearHurwitzWork.Exclude
import Paper60.NearHurwitzWork.GapChecks2
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 16 (zero based): `X_Δ(40)`, `Δ = ⟨-1, 21⟩`, genus `9`,
`64` modular automorphisms; partial result `#Aut ∈ {64, 128, 192, 320, 384}`

* **Genus** (`L40aGenus`): `g = 9`.
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 672` or `#Aut ≤ 48 (g - 1) = 384`.
* **Divisibility**: the `64` modular automorphisms (`table1_modularAutomorphisms 16`) form a
  subgroup, so `64 ∣ #Aut`.
* **Riemann–Hurwitz** for `X → X/Aut` with `K = 2g - 2 = 16`: `n = 256 = 4 · 64` admits no
  branch data (`NearHurwitzWork.three_of_branch` and the check `triple_256_16`).

So `#Aut = k · 64` with `k ∈ {1, 2, 3, 5, 6}`.

**Why the fixed-point method of rows 36, 40, 41 does not finish this row.** For `k ∈ {2, 3, 5, 6}`
the order `k · 64` exceeds `12 (g - 1)`, and the gap lemma leaves the triangle signatures `k = 2`:
`(2, 4, 8)`; `k = 3`: `(2, 3, 12)`, `(2, 4, 6)`, `(3, 3, 4)`; `k = 5`: `(2, 4, 5)`; `k = 6`:
`(2, 3, 8)`. The modular automorphisms are induced by the normalizer of `Γ_Δ(40)`, which is
conjugate to `Γ₀(10)⁺` (`thm:normalizer` of the paper); the action of the modular group on `X_Δ(40)`
has signature `(0; 2, 2, 2, 4)` (cone points: two of order `2` and one of order `4` from the
elliptic points of `Γ₀(10)⁺`, and the `32` cusps, with ramification `2`), so every cone order of the
modular group is `2` or `4`, and each of these signatures has an index divisible by `4`: no fixed
point of a modular automorphism can exclude any `k`. For `k = 2` the modular signature is moreover
an index-two subsignature of one of the candidate signatures, so finer orbifold arguments do not
exclude it either. -/

namespace Paper60.NearHurwitzWork.L40a

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X40a := Analytic.Curve H

noncomputable instance : CompactSpace X40a :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X40a :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(40)`. -/
abbrev K40a := MeromorphicFunction X40a

theorem k40a_genus : TauCeti.genus ℂ K40a = 9 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X40a)).trans genus_H)

instance finiteFieldAut : Finite (K40a ≃ₐ[ℂ] K40a) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k40a_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X40a) (Y := X40a)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K40a ≃ₐ[ℂ] K40a) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X40a) (Y := X40a))

/-- The `64` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 64 := by
  have h := table1_modularAutomorphisms (16 : Fin 42)
  exact h

theorem dvd_card_aut : 64 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K40a : ℚ) - 2 = 16 := by
  rw [k40a_genus]; norm_num

/-- **`X_Δ(40)` does not have `256` automorphisms** (no admissible branch data). -/
theorem card_aut_ne_256 : Nat.card (Analytic.Aut H) ≠ 256 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_nil (X := X40a) Dv256 mem_Dv256 triple_256_16
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two

/-- **`#Aut(X_Δ(40)) ∈ {64, 128, 192, 320, 384}`.** -/
theorem card_aut_mem :
    Nat.card (Analytic.Aut H) ∈ ({64, 128, 192, 320, 384} : Finset ℕ) := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K40a)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k40a_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k40a_genus] at hgap
  have hge : 64 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have := card_aut_ne_256
  obtain ⟨m, hm⟩ := dvd_card_aut
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Paper60.NearHurwitzWork.L40a

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 16** (partial): `X_Δ(40)` with `Δ = ⟨-1, 21⟩` has genus `9`, `64` modular
automorphisms, and `#Aut ∈ {64, 128, 192, 320, 384}`. -/
theorem table1_row16_genus_card_aut_mem :
    let r := NormalizerLean.Table1.entries (16 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 9 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} = 64 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({64, 128, 192, 320, 384} : Finset ℕ) := by
  intro r
  exact ⟨L40a.genus_H, L40a.modular_card, L40a.card_aut_mem⟩

end Paper60.NearHurwitzWork
