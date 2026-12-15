import Paper60.X0Batch.Basic

/-! # The full automorphism group of `X₀(144)`

`X₀(144)` has genus 13 (index 288, no elliptic points, 24 cusps) and 288 modular automorphisms
(`modular144`, `h = 12`).

The parabolic matrix `M = (1 0; 12 1)` (`Paper60.L72.Mmat`) normalizes `Γ₀(144)`: if `ad ≡ 1`
modulo 144 then `a ≡ d` modulo 12, so both conjugates have lower-left entry `12 (a - d) + c ≡ 0`.
The lower-left entry of `M^k` is `12 k`, so the induced automorphism has order exactly 12, and it
fixes the cusp `0`. The fixed-point bound `Paper60.FullLevel.fixed_point_bound` gives
`#Aut · (1/6 - 1/12) ≤ 2 · 13 - 2`, that is `#Aut ≤ 288`. The modular subgroup already has 288
elements, so every automorphism is modular. -/

namespace Paper60.X0Batch

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup NormalizerLean
open scoped MatrixGroups OnePoint UpperHalfPlane

/-- **`X₀(144)` has genus 13.** -/
theorem genus144 : Analytic.genus (gammaDelta 144 ⊤) = 13 := by
  apply genus_of_checks 144 13 288 0 0 24
  · have h := Gamma0_index_mul_prod_primeFactors (N := 144)
    rw [show (144 : ℕ).primeFactors = {2, 3} by decide +kernel] at h
    simp at h
    omega
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

namespace L144

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 144 ⊤

theorem mem_H_iff (g : SL(2, ℤ)) : g ∈ H ↔ ((g 1 0 : ℤ) : ZMod 144) = 0 := by
  rw [H, gammaDelta_top, Gamma0_mem]

theorem center_le_H : Subgroup.center SL(2, ℤ) ≤ H :=
  center_le_iff_neg_one_mem.mpr ((neg_one_mem_gammaDelta_iff 144 ⊤).mpr (Subgroup.mem_top _))

/-! ### The order-twelve automorphism fixing the cusp `0` -/

theorem conj_mem {h : SL(2, ℤ)} (hh : h ∈ H) :
    L72.Mmat * h * L72.Mmat⁻¹ ∈ H ∧ L72.Mmat⁻¹ * h * L72.Mmat ∈ H := by
  have h0 := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 144) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod 144) * ((h 1 1 : ℤ) : ZMod 144) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod 144) * h0
  have check1 : ∀ a d : ZMod 144, a * d = 1 → 12 * a - 12 * d = 0 := by
    decide +kernel
  have h144 : (144 : ZMod 144) = 0 := by decide
  have e1 := check1 _ _ had
  constructor
  · rw [mem_H_iff, L72.conj10]
    push_cast
    linear_combination e1 + h0 - ((h 0 1 : ℤ) : ZMod 144) * h144
  · rw [mem_H_iff, L72.conj10']
    push_cast
    linear_combination -e1 + h0 - ((h 0 1 : ℤ) : ZMod 144) * h144

theorem Mmat_mem_normalizer : L72.Mmat ∈ Subgroup.normalizer (H : Set SL(2, ℤ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (conj_mem hh).1, fun hh ↦ ?_⟩
  have := (conj_mem hh).2
  simpa [mul_assoc] using this

theorem piM_mem : sl2zToPSL2R L72.Mmat ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  Subgroup.le_normalizer_map sl2zToPSL2R (Subgroup.mem_map_of_mem _ Mmat_mem_normalizer)

abbrev gM : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  ⟨sl2zToPSL2R L72.Mmat, piM_mem⟩

/-- The modular automorphism induced by `M`. -/
noncomputable def tAut : Analytic.Aut H := Analytic.normalizerAut gM

theorem tAut_isModular : Analytic.IsModular tAut := Analytic.normalizerAut_isModular gM

theorem mem_of_map_mem {g : SL(2, ℤ)} (h : sl2zToPSL2R g ∈ H.map sl2zToPSL2R) : g ∈ H := by
  obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp h
  have hker : k⁻¹ * g ∈ sl2zToPSL2R.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [sl2zToPSL2R_ker] at hker
  have := H.mul_mem hk (center_le_H hker)
  simpa using this

theorem tAut_pow_eq_one_iff (k : ℕ) : tAut ^ k = 1 ↔ L72.Mmat ^ k ∈ H := by
  rw [tAut, ← L36.normalizerAut_pow, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, Subgroup.coe_pow]
  change sl2zToPSL2R L72.Mmat ^ k ∈ H.map sl2zToPSL2R ↔ _
  rw [← map_pow]
  exact ⟨mem_of_map_mem, Subgroup.mem_map_of_mem _⟩

/-- **`M` has order twelve modulo `Γ₀(144)`.** -/
theorem orderOf_tAut : orderOf tAut = 12 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(tAut_pow_eq_one_iff 12).mpr ((mem_H_iff _).mpr ?_), ?_⟩
  · rw [L72.Mmat_pow_10]
    decide
  · intro m hm hm0
    rw [Ne, tAut_pow_eq_one_iff, mem_H_iff, L72.Mmat_pow_10]
    interval_cases m <;> decide

/-- The cusp `0` of `X₀(144)`. -/
noncomputable abbrev x0 : Analytic.Curve H :=
  Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z L72.gam0)

/-- **`M` fixes the cusp `0`.** -/
theorem tAut_x0 : tAut x0 = x0 := by
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z L72.gam0)) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change sl2zToPSL2R L72.Mmat • (sl2zToPSL2R L72.gam0 • (∞ : OnePoint ℝ)) =
    sl2zToPSL2R L72.gam0 • ∞
  rw [smul_smul, ← map_mul, L72.Mmat_gam0, map_mul, mul_smul, L72.Tm12_smul_infty]

end L144

/-- **The fixed-point bound**: `#Aut(X₀(144)) ≤ 288`. -/
theorem card_aut144_le : Nat.card (Analytic.Aut (gammaDelta 144 ⊤)) ≤ 288 := by
  have h := card_aut_mul_le_of_fixed genus144 (by norm_num) L144.tAut L144.x0 L144.tAut_x0
    (by rw [L144.orderOf_tAut]; norm_num)
  rw [L144.orderOf_tAut] at h
  have h' : (Nat.card (Analytic.Aut (gammaDelta 144 ⊤)) : ℚ) ≤ 288 := by
    push_cast at h
    linarith
  exact_mod_cast h'

/-- **`X₀(144)`: genus 13, exactly 288 automorphisms, all modular.** -/
theorem X0_144_full_aut : Full 144 13 288 :=
  full_of_le genus144 (by norm_num) modular144 card_aut144_le (by norm_num)

end Paper60.X0Batch

#print axioms Paper60.X0Batch.genus144
#print axioms Paper60.X0Batch.L144.orderOf_tAut
#print axioms Paper60.X0Batch.L144.tAut_x0
#print axioms Paper60.X0Batch.X0_144_full_aut
