import L82T41at40
import L82Apply40
import Paper60.OpusFour.DiamondParity
import Paper60.OpusBases.Curve40

/-! # Level 40, the paper's Δ' = (ℤ/40)ˣ: UNCONDITIONAL (Worker 2)

`cuspTests40 : CuspTests40` discharges the premise of `L82Apply40` from
* `T41at40.T41_etaCuspForm` (T₄₁ = diag(6, 6, −6, 2, 2) on the eta basis of S₂(Γ_Δ′(40)), certified by
  the Euler products to degree 287 in `L82Jets40`),
* `T41at40.T41X_minus` (T₄₁ = −8 on the −1 eigenspace of ⟨9⟩), and
* the decomposition S₂(Γ_Δ(40)) = pullback(S₂(Γ_Δ′(40))) ⊕ (−1 eigenspace of ⟨9⟩)
  (`Row40Hecke.eigenspace_delta_one`).
On S₂(Γ_Δ(40)) the deck norm is `N = 1 + ⟨7⟩ + ⟨9⟩ + ⟨7⟩⟨9⟩`; it is `2(1 + ⟨7⟩)` on the pullback
and `0` on the −1 eigenspace.

Endpoint: `lemma82_40_top` (Lemma 8.2 for X_Δ(40), Δ = ⟨−1, 39, 21⟩, Δ' = (ℤ/40)ˣ). The
downstairs curve X₀(40) has 16 automorphisms, all modular (`OpusBases.Level40.X0_40_full_aut`,
analytic); its transfer to `CurveAut S` is not done here. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Paper60.Row40 Paper60.Row40Hecke Paper60.Row40Hecke.Minus Paper60.Lemma82.T41at40
open Paper60.IndependentWork.HeckeInclusion Paper60.OpusFour.DiamondParity
open Paper60.NearHurwitzWork.L40a

noncomputable section

private theorem d7sq_mem : d7_40 ^ 2 * d9⁻¹ ∈ D40a := mem_D40a_iff.mpr (by decide +kernel)
private theorem d7cube_mem : d7_40 ^ 3 * (d7_40 * d9)⁻¹ ∈ D40a := mem_D40a_iff.mpr (by decide +kernel)
private theorem d7sq_memY : d7_40 ^ 2 ∈ NearHurwitzWork.L40b.D40b :=
  NearHurwitzWork.L40b.mem_D40b_iff.mpr (by decide +kernel)

/-- The deck norm on S₂(Γ_Δ(40)). -/
theorem normC40_eq : normC40 = 1 + dia D40a d7_40 + delta + dia D40a d7_40 * delta := by
  show (∑ j : Fin 4, dia D40a (d7_40 ^ (j : ℕ))) = _
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have h0 : dia D40a (1 : (ZMod 40)ˣ) = 1 := diamondH_of_mem D40a (one_mem _)
  have h2 : dia D40a (d7_40 ^ 2) = delta := diamondH_eq_of_mul_inv_mem D40a d7sq_mem
  have h3 : dia D40a (d7_40 ^ ((3 : Fin 4) : ℕ)) = dia D40a d7_40 * delta := by
    rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, diamondH_eq_of_mul_inv_mem D40a d7cube_mem,
      diamondH_mul]
    rfl
  rw [h0, h2, h3]

theorem normC40_minus (f : SX) (hf : delta f = -f) : normC40 f = 0 := by
  rw [normC40_eq]
  simp only [LinearMap.add_apply, one_apply_eq_self, mul_apply_eq_comp, hf, map_neg]
  abel

theorem delta_pullbackY (g : S40) : delta (pullbackY g) = pullbackY g := by
  have h : pullbackY g ∈ Module.End.eigenspace delta 1 := by
    rw [eigenspace_delta_one]; exact LinearMap.mem_range_self _ _
  rw [Module.End.mem_eigenspace_iff, one_smul] at h
  exact h

theorem normC40_pullbackY (g : S40) :
    normC40 (pullbackY g) = pullbackY ((2 : ℂ) • (g + E7 g)) := by
  have hE : dia D40a d7_40 (pullbackY g) = pullbackY (E7 g) := (pullbackY_diamond d7_40 g).symm
  rw [normC40_eq]
  simp only [LinearMap.add_apply, one_apply_eq_self, mul_apply_eq_comp, delta_pullbackY, hE,
    map_smul, map_add]
  rw [two_smul]
  abel

theorem ofNat_apply' {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) [n.AtLeastTwo] (y : V) :
    (no_index (OfNat.ofNat n : Module.End ℂ V)) y = (OfNat.ofNat n : ℂ) • y := by
  rw [← map_ofNat (algebraMap ℂ (Module.End ℂ V)) n, Module.algebraMap_end_apply]

private theorem basis_coeff (c : ℂ) (i : Fin 5) (h : c = 0) :
    c • etaCuspForm i = 0 := by rw [h, zero_smul]

/-- On Y: `(T₄₁ − 6)(T₄₁ + 6)(1 + ⟨7⟩) = 0`. -/
theorem Y_plus : (T41 - 6) * (T41 + 6) * (1 + E7) = 0 := by
  apply basis40.ext
  intro i
  rw [basis40_apply, LinearMap.zero_apply]
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    ofNat_apply', E7_etaCuspForm, map_add, map_sub, map_smul, T41_etaCuspForm]
  simp only [smul_smul, ← add_smul, ← sub_smul]
  apply basis_coeff
  fin_cases i <;> norm_num [t41, signs]

/-- On Y: `(T₄₁ − 2)(T₄₁ + 8)(1 − ⟨7⟩) = 0`. -/
theorem Y_minus : (T41 - 2) * (T41 + 8) * (1 - E7) = 0 := by
  apply basis40.ext
  intro i
  rw [basis40_apply, LinearMap.zero_apply]
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    ofNat_apply', E7_etaCuspForm, map_add, map_sub, map_smul, T41_etaCuspForm]
  simp only [smul_smul, ← add_smul, ← sub_smul]
  apply basis_coeff
  fin_cases i <;> norm_num [t41, signs]

/-- **The Hecke tests at 41 hold (unconditional).** -/
theorem cuspTests40 : CuspTests40 := by
  have hT (g : S40) : T41X (pullbackY g) = pullbackY (T41 g) := (pullbackY_T41 g).symm
  have split (f : SX) : ∃ g : S40, ∃ fm : SX, delta fm = -fm ∧ f = pullbackY g + fm := by
    have hp : (2⁻¹ : ℂ) • (f + delta f) ∈ Module.End.eigenspace delta 1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul, map_smul, map_add, delta_delta, add_comm]
    rw [eigenspace_delta_one] at hp
    obtain ⟨g, hg⟩ := hp
    refine ⟨g, (2⁻¹ : ℂ) • (f - delta f), ?_, ?_⟩
    · rw [map_smul, map_sub, delta_delta, ← smul_neg, neg_sub]
    · rw [hg, ← smul_add]
      rw [show f + delta f + (f - delta f) = (2 : ℂ) • f by rw [two_smul]; abel, smul_smul]
      norm_num
  have hA (g : S40) : ((T41X - 6) * (T41X + 6)) (pullbackY g) =
      pullbackY (((T41 - 6) * (T41 + 6)) g) := by
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, ofNat_apply', hT,
      map_add, map_sub, map_smul]
  have hB (g : S40) : ((T41X - 2) * (T41X + 8)) (pullbackY g) =
      pullbackY (((T41 - 2) * (T41 + 8)) g) := by
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, ofNat_apply', hT,
      map_add, map_sub, map_smul]
  constructor
  · intro f
    obtain ⟨g, fm, hfm, rfl⟩ := split f
    change ((T41X - 6) * (T41X + 6)) (normC40 (pullbackY g + fm)) = 0
    rw [map_add, normC40_minus fm hfm, add_zero, normC40_pullbackY, hA]
    have h := LinearMap.congr_fun Y_plus g
    rw [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, LinearMap.zero_apply] at h
    rw [map_smul, h, smul_zero, map_zero]
  · intro f
    obtain ⟨g, fm, hfm, rfl⟩ := split f
    have h4 : ((4 : Module.End ℂ SX) - normC40) (pullbackY g + fm) =
        pullbackY ((2 : ℂ) • (g - E7 g)) + (4 : ℂ) • fm := by
      rw [LinearMap.sub_apply, ofNat_apply', map_add normC40, normC40_minus fm hfm, add_zero,
        normC40_pullbackY]
      simp only [map_smul, map_add, map_sub, smul_add, smul_sub]
      module
    change ((T41X - 2) * (T41X + 8)) (((4 : Module.End ℂ SX) - normC40) (pullbackY g + fm)) = 0
    rw [h4, map_add, hB]
    have h := LinearMap.congr_fun Y_minus g
    rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.zero_apply] at h
    rw [map_smul, h, smul_zero, map_zero, zero_add]
    have hm : (T41X + 8) fm = 0 := by
      rw [LinearMap.add_apply, ofNat_apply', T41X_minus fm hfm, ← add_smul]; norm_num
    rw [mul_apply_eq_comp, map_smul, hm, smul_zero, map_zero]

/-- **Lemma 8.2(a) hypothesis at 40, Δ' = (ℤ/40)ˣ (unconditional).** -/
theorem crossVanishes_40_top (κ : CyclotomicField 40 ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
    (R : Paper60.Arithmetic.RationalCurve 40 D40a κ) : Paper60.Forget.CrossVanishes R ⊤ :=
  crossVanishes_40_top_of_cusp_tests cuspTests40 κ R

/-- **Lemma 8.2 for X_Δ(40), Δ = ⟨−1, 39, 21⟩, Δ' = (ℤ/40)ˣ (unconditional).** -/
theorem lemma82_40_top (κ : CyclotomicField 40 ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
    (R : Paper60.Arithmetic.RationalCurve 40 D40a κ) (S : Paper60.Arithmetic.RationalCurve 40 ⊤ κ)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    Paper60.Forget.DescentConclusion (le_top : D40a ≤ ⊤) R S ι :=
  lemma82_40_top_of_cusp_tests cuspTests40 κ R S ι

end

end Paper60.Lemma82

#print axioms Paper60.Lemma82.normC40_eq
#print axioms Paper60.Lemma82.Y_plus
#print axioms Paper60.Lemma82.Y_minus
#print axioms Paper60.Lemma82.cuspTests40
#print axioms Paper60.Lemma82.crossVanishes_40_top
#print axioms Paper60.Lemma82.lemma82_40_top
