import Paper60.NearHurwitzWork.L128Genus
import Paper60.NearHurwitzWork.L128Eight
import Paper60.NearHurwitzWork.Exclude
import Paper60.NearHurwitzWork.GapChecks
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 39 (zero based): `X_Δ(128)`, `Δ = ⟨-1, 25, 127⟩` — partial results

* **Genus** (`L128Genus`): `g = 17` (index `384`, no elliptic points, `32` cusps).
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 1344` or `#Aut ≤ 48 (g - 1) = 768`.
* **Divisibility**: the `256` modular automorphisms (`table1_modularAutomorphisms 39`) form a
  subgroup, so `256 ∣ #Aut`, and `#Aut ∈ {256, 512, 768}` (`256 ∤ 1344`).
* **Riemann–Hurwitz** with `K = 2g - 2 = 32`: `n = 512` admits no branch data
  (`triple_512_32`), and `n = 768 = 48 (g - 1)` forces the signature `(0; 2, 3, 8)`
  (`triple_768_32`).  In that case the modular automorphism `τ ↦ τ + 1/8` (`L128Eight`, order
  `8`) fixes the cusp `∞`, so the cusp `∞` has ramification index exactly `8`.

**Open.**  The fixed-point argument used for rows 36, 40, 41 cannot exclude `768` here: the
modular group (order `256 = 2⁸`) acts with signature `(0; 2, 4, 8)`, and `(2, 4, 8)` is a
subgroup of index `3` of the triangle group `(2, 3, 8)` (Singerman's list), so every modular
automorphism with a fixed point has order dividing `8`.  Excluding `768` needs a finer invariant
(see the report: in the modular group the cusp stabilizer square `t²` and the order-four elliptic
element `y` are not conjugate, `|C(t²)| = 64 ≠ 16 = |C(y)|` and `#Fix(t²) = 8 ≠ 4 = #Fix(y)`,
while in a group of order `768` with signature `(2, 3, 8)` they would be conjugate). -/

namespace Paper60.NearHurwitzWork.L128

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X128 := Analytic.Curve H

noncomputable instance : CompactSpace X128 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X128 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(128)`. -/
abbrev K128 := MeromorphicFunction X128

theorem k128_genus : TauCeti.genus ℂ K128 = 17 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X128)).trans genus_H)

instance finiteFieldAut : Finite (K128 ≃ₐ[ℂ] K128) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k128_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X128) (Y := X128)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K128 ≃ₐ[ℂ] K128) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X128) (Y := X128))

/-- The `256` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 256 := by
  have h := table1_modularAutomorphisms (39 : Fin 42)
  exact h

theorem dvd_card_aut : 256 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

theorem two_genus_sub_two : 2 * (genus ℂ K128 : ℚ) - 2 = 32 := by
  rw [k128_genus]; norm_num

/-- **`X_Δ(128)` does not have `512` automorphisms** (no admissible branch data). -/
theorem card_aut_ne_512 : Nat.card (Analytic.Aut H) ≠ 512 := by
  rw [card_aut_eq_card_fieldAut]
  exact card_ne_of_nil (X := X128) D512 mem_D512 triple_512_32
    (by norm_num) (by norm_num) (by norm_num) two_genus_sub_two

/-- **`#Aut(X_Δ(128)) ∈ {256, 768}`.** -/
theorem card_aut_cases : Nat.card (Analytic.Aut H) = 256 ∨ Nat.card (Analytic.Aut H) = 768 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K128)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k128_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k128_genus] at hgap
  have hge : 256 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have := card_aut_ne_512
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

/-- **If `#Aut = 768`, the signature is `(0; 2, 3, 8)`**: every ramification index `> 1` of
`X_Δ(128) → X_Δ(128)/Aut` is `2`, `3` or `8`. -/
theorem ramificationIdx_of_768 (h768 : Nat.card (Analytic.Aut H) = 768)
    (P : Place ℂ K128)
    (hP : 1 < Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K128 ≃ₐ[ℂ] K128))) P) :
    Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K128 ≃ₐ[ℂ] K128))) P ∈ ([2, 3, 8] : List ℕ) := by
  rw [card_aut_eq_card_fieldAut] at h768
  obtain ⟨e, -, heS, hmem⟩ := branch_mem (X := X128) [2, 3, 8] D768 mem_D768 triple_768_32
    (by norm_num) (by norm_num) (by norm_num) h768 two_genus_sub_two
  exact heS _ (hmem P hP)

/-- **If `#Aut = 768`, the cusp `∞` has ramification index `8`**, its stabilizer being generated
by the modular automorphism `τ ↦ τ + 1/8`. -/
theorem ramificationIdx_x0_of_768 (h768 : Nat.card (Analytic.Aut H) = 768) :
    Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K128 ≃ₐ[ℂ] K128))) (place x0) = 8 := by
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed tAut x0 tAut_x0
  rw [orderOf_tAut] at hd
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K128 ≃ₐ[ℂ] K128))) (place x0) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have h8 := Nat.le_of_dvd hpos hd
  have hm := ramificationIdx_of_768 h768 (place x0) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h <;> rw [h] at hd <;> first | exact h | norm_num at hd

end Paper60.NearHurwitzWork.L128

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 39 (partial)**: `X_Δ(128)` with `Δ = ⟨−1, 25, 127⟩` has genus `17`,
`256` modular automorphisms, and either exactly `256` automorphisms (all modular) or `768`. -/
theorem table1_row39_genus_aut_cases :
    let r := NormalizerLean.Table1.entries (39 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 17 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} =
        256 ∧
      (Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 256 ∨
        Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 768) ∧
      (Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 256 →
        ∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 256 := L128.modular_card
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L128.finiteAut
  refine ⟨L128.genus_H, hmod, L128.card_aut_cases, fun heq u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60.NearHurwitzWork
