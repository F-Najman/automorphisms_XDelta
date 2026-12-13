import Paper60.NearHurwitzWork.L96Genus
import Paper60.NearHurwitzWork.Exclude
import Paper60.NearHurwitzWork.GapChecks2
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 37 (zero based): `X_Δ(96)`, `Δ = ⟨-1, 43⟩`, genus `17`,
`128` modular automorphisms; partial result `#Aut ∈ {128, 256, 384, 640, 768}`

* **Genus** (`L96Genus`): `g = 17`.
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 1344` or `#Aut ≤ 48 (g - 1) = 768`.
* **Divisibility**: the `128` modular automorphisms (`table1_modularAutomorphisms 37`) form a
  subgroup, so `128 ∣ #Aut`.
* **Riemann–Hurwitz** for `X → X/Aut` with `K = 2g - 2 = 32`: `n = 512 = 4 · 128` admits no
  branch data (`NearHurwitzWork.three_of_branch` and the check `triple_512_32`).

So `#Aut = k · 128` with `k ∈ {1, 2, 3, 5, 6}`.

**Why the fixed-point method of rows 36, 40, 41 does not finish this row.** For `k ∈ {2, 3, 5, 6}`
the order `k · 128` exceeds `12 (g - 1)`, and the gap lemma leaves the triangle signatures `k = 2`:
`(2, 4, 8)`; `k = 3`: `(2, 3, 12)`, `(2, 4, 6)`, `(3, 3, 4)`; `k = 5`: `(2, 4, 5)`; `k = 6`:
`(2, 3, 8)`. The modular automorphisms are induced by the normalizer of `Γ_Δ(96)`, which is
conjugate to `Γ₀(6)⁺` (`thm:normalizer` of the paper); the action of the modular group on `X_Δ(96)`
has signature `(0; 2, 2, 2, 4)` (cone points: three of order `2` from the elliptic points of
`Γ₀(6)⁺`, and the `32` cusps, with ramification `4`), so every cone order of the modular group is
`2` or `4`, and each of these signatures has an index divisible by `4`: no fixed point of a modular
automorphism can exclude any `k`. For `k = 2` the modular signature is moreover an index-two
subsignature of one of the candidate signatures, so finer orbifold arguments do not exclude it
either. -/

namespace Paper60.NearHurwitzWork.L96

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X96 := Analytic.Curve H

noncomputable instance : CompactSpace X96 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X96 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(96)`. -/
abbrev K96 := MeromorphicFunction X96

theorem k96_genus : TauCeti.genus ℂ K96 = 17 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X96)).trans genus_H)

instance finiteFieldAut : Finite (K96 ≃ₐ[ℂ] K96) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k96_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X96) (Y := X96)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K96 ≃ₐ[ℂ] K96) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X96) (Y := X96))

/-- The `128` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 128 := by
  have h := table1_modularAutomorphisms (37 : Fin 42)
  exact h

theorem dvd_card_aut : 128 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K96 : ℚ) - 2 = 32 := by
  rw [k96_genus]; norm_num

/-- **`X_Δ(96)` does not have `512` automorphisms** (no admissible branch data). -/
theorem card_aut_ne_512 : Nat.card (Analytic.Aut H) ≠ 512 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_nil (X := X96) D512 mem_D512 triple_512_32
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two

/-- **`#Aut(X_Δ(96)) ∈ {128, 256, 384, 640, 768}`.** -/
theorem card_aut_mem :
    Nat.card (Analytic.Aut H) ∈ ({128, 256, 384, 640, 768} : Finset ℕ) := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K96)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k96_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k96_genus] at hgap
  have hge : 128 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have := card_aut_ne_512
  obtain ⟨m, hm⟩ := dvd_card_aut
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Paper60.NearHurwitzWork.L96

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 37** (partial): `X_Δ(96)` with `Δ = ⟨-1, 43⟩` has genus `17`, `128` modular
automorphisms, and `#Aut ∈ {128, 256, 384, 640, 768}`. -/
theorem table1_row37_genus_card_aut_mem :
    let r := NormalizerLean.Table1.entries (37 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 17 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} = 128 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({128, 256, 384, 640, 768} : Finset ℕ) := by
  intro r
  exact ⟨L96.genus_H, L96.modular_card, L96.card_aut_mem⟩

end Paper60.NearHurwitzWork
