import Paper60.OpusBases.T1R6.Sections
import Paper60.OpusBases.Genus4.ClassifyGen
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.NearHurwitzWork.L28Genus
import Paper60.AutomorphismTables

/-! # Table 1, row 6: `X_Δ(28)`, `Δ = {±1, ±13}`, has exactly 36 automorphisms

The canonical model (`T1R6.Sections`) is the quadric `r₂r₃ = r₀² + 3r₁²` with the cubic
`r₀³ − 9r₀r₁² + (1 + 3ω)r₂³ + (1 + 3ω̄)r₃³ = 0`. In the split coordinates
`(r₀ + √−3 r₁, r₂, r₃/μ, (r₀ − √−3 r₁)/μ)` with `μ³ = −(1 + 3ω)/14` it is
`t³(w³ − 28) + β(w³ − 1) = 0`, `β = 2(1 + 3ω̄)`: cyclic trigonal over both rulings, like X₀(54).
The branch sextic `w⁶ − 29w³ + 28` has six roots modulo 61 permuted by exactly six Möbius maps,
so `#Aut ≤ 2 · 3 · 6 = 36` (`Genus4.card_le_bicyclic_gen`), the modular count. -/

namespace Paper60.OpusBases.T1R6

open TauCeti TauCeti.RiemannSurface Paper60.Analytic Polynomial
open scoped IntermediateField

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans NearHurwitzWork.L28.genus_H)

theorem finite_field : Finite (L ≃ₐ[ℂ] L) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)
attribute [local instance] finite_field

local instance : Fact (Nat.Prime 61) := ⟨by norm_num⟩

local notation "ι" => algebraMap ℂ L

/-- `√−3 = 1 + 2ω`. -/
def s3 : ℂ := 1 + 2 * L21.ω

theorem s3_sq : s3 ^ 2 = -3 := by
  unfold s3
  linear_combination 4 * L21.ω_sq

theorem s3_ne : s3 ≠ 0 := by
  intro h
  have := s3_sq
  rw [h] at this
  norm_num at this

/-- `c = 1 + 3ω`, `c' = 2 + 3ω`; `c · (−c') = 7`. -/
def cc : ℂ := 1 + 3 * L21.ω
def cc' : ℂ := 2 + 3 * L21.ω

theorem cc_norm : cc * cc' = -7 := by
  have := coeff_norm
  unfold cc cc'
  linear_combination -this

theorem cc_ne : cc ≠ 0 := fun h ↦ by have := cc_norm; rw [h, zero_mul] at this; norm_num at this
theorem cc'_ne : cc' ≠ 0 := fun h ↦ by have := cc_norm; rw [h, mul_zero] at this; norm_num at this

/-- A cube root `μ` of `−c/14`. -/
def mu : ℂ := Classical.choose (IsAlgClosed.exists_pow_nat_eq (-cc / 14) (by norm_num : 0 < 3))

theorem mu_cube : mu ^ 3 = -cc / 14 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (-cc / 14) (by norm_num : 0 < 3))

theorem mu_ne : mu ≠ 0 := by
  intro h
  have := mu_cube
  rw [h] at this
  have : cc = 0 := by linear_combination 14 * this
  exact cc_ne this

/-- The split coordinates. -/
def r' : Fin 4 → L :=
  ![r 0 + ι s3 * r 1, r 2, ι mu⁻¹ * r 3, ι mu⁻¹ * (r 0 - ι s3 * r 1)]

theorem smul_mem' (c : ℂ) {f : L} (hf : f ∈ riemannRochSpace poles) :
    ι c * f ∈ riemannRochSpace poles := by
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ c hf

theorem r'_mem (i : Fin 4) : r' i ∈ riemannRochSpace poles := by
  fin_cases i
  · exact Submodule.add_mem _ (r_mem 0) (smul_mem' _ (r_mem 1))
  · exact r_mem 2
  · exact smul_mem' _ (r_mem 3)
  · exact smul_mem' _ (Submodule.sub_mem _ (r_mem 0) (smul_mem' _ (r_mem 1)))

theorem r'_independent : LinearIndependent ℂ r' := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ j, (![g 0 + g 3 * mu⁻¹, s3 * (g 0 - g 3 * mu⁻¹), g 1, g 2 * mu⁻¹] : Fin 4 → ℂ) j •
      r j = 0 := by
    rw [← hg]
    simp only [Fin.sum_univ_four, r', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Algebra.smul_def, map_add, map_mul, map_sub]
    ring
  have h := Fintype.linearIndependent_iff.mp r_independent _ hsum
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  have hm : mu⁻¹ ≠ 0 := inv_ne_zero mu_ne
  have e1 : g 0 - g 3 * mu⁻¹ = 0 := (mul_eq_zero.mp h1).resolve_left s3_ne
  have g3 : g 3 = 0 := by
    have : g 3 * mu⁻¹ = 0 := by linear_combination (h0 - e1) / 2
    exact (mul_eq_zero.mp this).resolve_right hm
  have g0 : g 0 = 0 := by rw [g3, zero_mul, add_zero] at h0; exact h0
  have g2 : g 2 = 0 := (mul_eq_zero.mp h3).resolve_right hm
  intro i
  fin_cases i
  · exact g0
  · exact h2
  · exact g2
  · exact g3


theorem s3_sq' : ι s3 ^ 2 = -3 := by
  rw [← map_pow, s3_sq, map_neg, map_ofNat]

theorem mu_inv_mul : ι mu * ι mu⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ mu_ne, map_one]

theorem r'_quad : r' 0 * r' 3 = r' 1 * r' 2 := by
  simp only [r', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-ι mu⁻¹) * r_quad - (ι mu⁻¹ * r 1 ^ 2) * s3_sq'

theorem k_cc : ι mu⁻¹ ^ 3 * ι cc = -14 := by
  rw [← map_pow, ← map_mul, inv_pow, mu_cube]
  rw [show (-cc / 14)⁻¹ * cc = -14 by field_simp [cc_ne], map_neg, map_ofNat]

theorem k_eq : ι mu⁻¹ ^ 3 = 2 * ι cc' := by
  have h1 := k_cc
  have h2 : ι cc * ι cc' = -7 := by rw [← map_mul, cc_norm, map_neg, map_ofNat]
  have hc : ι cc ≠ 0 := (_root_.map_ne_zero _).mpr cc_ne
  apply mul_right_cancel₀ hc
  linear_combination h1 - 2 * h2

theorem r'_cubic : r' 3 ^ 3 - ι 28 * r' 1 ^ 3 + ι (-2 * cc') * r' 2 ^ 3 -
    ι (-2 * cc' * 1) * r' 0 ^ 3 = 0 := by
  have hO := r_cubic
  have hk := k_cc
  have hk2 := k_eq
  have hs := s3_sq'
  simp only [r', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_mul, map_neg, map_one,
    map_ofNat]
  rw [show (1 + 3 * L21.ω) = cc from rfl, show (2 + 3 * L21.ω) = cc' from rfl] at hO
  linear_combination (2 * ι mu⁻¹ ^ 3) * hO + (6 * ι mu⁻¹ ^ 3 * r 0 * r 1 ^ 2) * hs -
    (2 * r 2 ^ 3) * hk - (r 0 + ι s3 * r 1) ^ 3 * hk2

theorem eq_top_of_coords' (K : IntermediateField ℂ L) (hK : ∀ i, r i ∈ K) : K = ⊤ :=
  Genus4.eq_top_of_coords MeromorphicFunction.isFunctionField poles_nonneg poles_degree r r_mem
    pairs products_r_independent K hK

theorem r'_top (K : IntermediateField ℂ L) (hK : ∀ i, r' i ∈ K) : K = ⊤ := by
  apply eq_top_of_coords' K
  intro i
  have h0 := hK 0
  have h1 := hK 1
  have h2 := hK 2
  have h3 := hK 3
  simp only [r', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  have hr1 : r 1 ∈ K := by rw [r_one]; exact one_mem _
  have hr0 : r 0 ∈ K := by
    have h2' : ι (1 / 2 : ℂ) * 2 = 1 := by
      have h2 : ι (1 / 2 : ℂ) * ι 2 = 1 := by rw [← map_mul]; norm_num
      rwa [map_ofNat] at h2
    have : r 0 = ι (1 / 2) * (r 0 + ι s3 * r 1 + ι mu * (ι mu⁻¹ * (r 0 - ι s3 * r 1))) := by
      rw [← mul_assoc (ι mu), mu_inv_mul, one_mul]
      linear_combination (-r 0) * h2'
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (add_mem h0 (mul_mem (IntermediateField.algebraMap_mem _ _) h3))
  fin_cases i
  · exact hr0
  · exact hr1
  · exact h1
  · change r 3 ∈ K
    rw [show r 3 = ι mu * (ι mu⁻¹ * r 3) by rw [← mul_assoc, mu_inv_mul, one_mul]]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) h2

theorem r'_zero_mem : r' 0 ∈ ℂ⟮r' 2 / r' 0, r' 1 / r' 0⟯ := by
  have h0 : r' 0 ≠ 0 := r'_independent.ne_zero 0
  set t := r' 1 / r' 0
  set w := r' 2 / r' 0
  have ht : t ∈ ℂ⟮w, t⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hw : w ∈ ℂ⟮w, t⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have e3 : r' 3 = t * w * r' 0 := by
    apply mul_left_cancel₀ h0
    rw [r'_quad]
    simp only [t, w]
    field_simp
  -- `r'₀ − μ r'₃ = 2 √−3`
  have key : r' 0 * (1 - ι mu * t * w) = ι (2 * s3) := by
    have : r' 0 - ι mu * r' 3 = ι (2 * s3) := by
      simp only [r', Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, map_mul, map_ofNat]
      rw [← mul_assoc, mu_inv_mul, r_one]
      ring
    rw [← this, e3]
    ring
  have hden : 1 - ι mu * t * w ≠ 0 := by
    intro h
    rw [h, mul_zero] at key
    have : (2 : ℂ) * s3 = 0 := (algebraMap ℂ L).injective (by rw [← key, map_zero])
    exact mul_ne_zero two_ne_zero s3_ne this
  rw [show r' 0 = ι (2 * s3) / (1 - ι mu * t * w) by rw [← key, mul_div_cancel_right₀ _ hden]]
  exact div_mem (IntermediateField.algebraMap_mem _ _)
    (sub_mem (one_mem _) (mul_mem (mul_mem (IntermediateField.algebraMap_mem _ _) ht) hw))

/-- The branch sextic `w⁶ − 29w³ + 28 = (w³ − 28)(w³ − 1)`. -/
def branchZ : ℤ[X] := X ^ 6 - C 29 * X ^ 3 + C 28

theorem branchZ_monic : branchZ.Monic := by
  unfold branchZ
  monicity!

theorem branchZ_natDegree : branchZ.natDegree = 6 := by
  unfold branchZ
  compute_degree!

theorem branchZ_roots :
    ∀ s ∈ ([1, 13, 23, 44, 47, 55] : List (ZMod 61)),
      (branchZ.map (Int.castRingHom (ZMod 61))).IsRoot s := by
  have h : ∀ s ∈ ([1, 13, 23, 44, 47, 55] : List (ZMod 61)), s ^ 6 - 29 * s ^ 3 + 28 = 0 := by
    decide +kernel
  intro s hs
  have := h s hs
  simp only [IsRoot, eval_map, branchZ, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  linear_combination this

theorem branch_nodup : ([1, 13, 23, 44, 47, 55] : List (ZMod 61)).Nodup := by decide

theorem stab : OpusFour.Mobius.stabCountF ([1, 13, 23, 44, 47, 55] : List (ZMod 61)) = 6 := by
  rw [← OpusFour.Sextics.stabCount_eq_stabCountF]
  decide +kernel

theorem branch_root_iff (z : ℂ) :
    (branchZ.map (Int.castRingHom ℂ)).IsRoot z ↔ z ^ 3 = 28 ∨ z ^ 3 = 1 := by
  simp only [IsRoot, eval_map, branchZ, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  constructor
  · intro h
    have : (z ^ 3 - 28) * (z ^ 3 - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · rintro (h | h) <;> rw [show z ^ 6 = (z ^ 3) ^ 2 by ring, h] <;> norm_num

/-- The upper bound on the function-field automorphism group. -/
theorem field_bound : Nat.card (L ≃ₐ[ℂ] L) ≤ 36 := by
  have hβ : (-2 * cc' : ℂ) ≠ 0 := mul_ne_zero (by norm_num) cc'_ne
  have := Genus4.card_le_bicyclic_gen (α := 28) (β := -2 * cc') (γ := 1) (ρ := 1)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed genus_field
    poles_degree r' r'_mem r'_independent r'_top hβ (by norm_num) (by norm_num) one_ne_zero
    r'_quad r'_cubic r'_zero_mem branchZ 61 branchZ_monic 1 13 23 [44, 47, 55] branch_nodup
    (by rw [branchZ_natDegree]; rfl) branchZ_roots (fun z ↦ by rw [branch_root_iff])
  rw [stab] at this
  simpa using this

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X_Δ(28)| = 36** for `Δ = {±1, ±13}`. -/
theorem card_aut : Nat.card (Aut H) = 36 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · have hc : Nat.card {u : Aut H // IsModular u} = 36 := Paper60.table1_modularAutomorphisms 6
    rw [← hc]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  have hc : Nat.card {u : Aut H // IsModular u} = 36 := Paper60.table1_modularAutomorphisms 6
  rw [hc, card_aut] at hlt
  exact lt_irrefl _ hlt

end

/-- **Table 1, row 6**: `X_Δ(28)` with `Δ = (entries 6).subgroup` has exactly `36` automorphisms,
and all of them are modular. -/
theorem table1_row6_full_aut :
    let r := NormalizerLean.Table1.entries (6 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 36 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  ⟨card_aut, all_modular⟩

end Paper60.OpusBases.T1R6

#print axioms Paper60.OpusBases.T1R6.table1_row6_full_aut
