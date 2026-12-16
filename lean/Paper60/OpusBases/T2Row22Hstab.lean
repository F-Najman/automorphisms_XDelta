import Paper60.OpusBases.T2Row22Stab
import Paper60.OpusBases.T2Row22Core
import Paper60.OpusBases.StabIndex

/-! # Table 2, row 22: `X_Δ(196)` has exactly 672 automorphisms, all modular

`hstab`: every modular automorphism fixing the cusp `x0 = 1/14` is a power of `uAut`. A modular
automorphism is `normalizerAut g`; if it fixes `x0`, then `g·(1/14) = γ·(1/14)` for some `γ` in the
projective group (`cuspOrbitMk_eq_iff`), so a lift `h = γh⁻¹ĝ ∈ SL(2, ℝ)` normalizes `Γ_Δ(196)` and fixes
`1/14`. By `T2Row22Core.fix_eq`, `h = ±M(j)`, and `M(j) = G^r·M(28q)` with `M(28q) ∈ Γ_Δ(196)`, so the
automorphism is `uAut^r`. With `T2Row22Stab.table2_row22_full_of_stab` this gives
`table2_row22_full`. -/

namespace Paper60.OpusBases.T2Row22Hstab

open Matrix Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups OnePoint
open Paper60.OpusFour.Table2Mask.T2Row22 (H)
open Paper60.OpusBases.T2Row22Cusp (X K0 RS G gT uAut x0 A piZ comap_image_K0 image_K0 mem_K0_of
  G_pow coe_map)
open Paper60.OpusBases.T2Row22Core (Mm fix_eq)

noncomputable section

local instance : CompactSpace X := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X := H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

abbrev NH := Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ))

/-- `M(j)` in `SL(2, ℝ)`. -/
def MS (j : ℤ) : SL(2, ℝ) := ⟨Mm j, by rw [Mm, det_fin_two_of]; ring⟩

theorem MS_mul (j k : ℤ) : MS j * MS k = MS (j + k) := by
  apply Subtype.ext
  rw [coe_mul]
  ext i l
  fin_cases i <;> fin_cases l <;> simp [MS, Mm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem MS_nat (r : ℕ) : MS r = G ^ r := by
  apply Subtype.ext
  change Mm r = _
  rw [G_pow]
  ext i l
  fin_cases i <;> fin_cases l <;> simp [Mm] <;> ring

theorem MS28_mem (q : ℤ) : MS (28 * q) ∈ K0 := by
  have check : ∀ x : ZMod 196, 1 + 28 * x ∈ RS := by decide +kernel
  refine mem_K0_of _ (1 - 28 * q) (2 * q) (-392 * q) (1 + 28 * q) (by ring) ?_ ?_ ?_
  · change Mm (28 * q) = _
    ext i l
    fin_cases i <;> fin_cases l <;> simp [Mm] <;> ring
  · push_cast
    rw [show (392 : ZMod 196) = 0 by decide]
    ring
  · push_cast
    exact check _

theorem normalizer_K0_iff (s : SL(2, ℝ)) :
    s ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) ↔ piZ s ∈ NH := by
  have e : (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ =
      Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
    rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
      comap_image_K0]
  rw [← e, Subgroup.mem_comap, image_K0]

theorem nAut_eq {s s' : SL(2, ℝ)} (hs : piZ s ∈ NH) (hs' : piZ s' ∈ NH) (hK : s⁻¹ * s' ∈ K0) :
    Analytic.normalizerAut (⟨piZ s, hs⟩ : NH) = Analytic.normalizerAut (⟨piZ s', hs'⟩ : NH) := by
  rw [Analytic.normalizerAut_eq_iff, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  change (piZ s)⁻¹ * piZ s' ∈ Analytic.projectiveGroup H
  rw [← map_inv, ← map_mul, ← image_K0]
  exact Subgroup.mem_map_of_mem _ hK

/-- **`hstab`: modular automorphisms fixing `1/14` are powers of `uAut`.** -/
theorem hstab : ∀ v : Analytic.Aut H, Analytic.IsModular v → v x0 = x0 →
    v ∈ Subgroup.zpowers uAut := by
  rintro v ⟨g, rfl⟩ hx
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z A)) =
      Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z A) at hx
  rw [Subgroup.compactifiedQuotientConj_ofCusp] at hx
  unfold Subgroup.cuspOrbitOfSL2Z at hx
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk] at hx
  have hx2 := Subgroup.CompactifiedQuotient.ofCusp.inj hx
  rw [Subgroup.cuspOrbitMk_eq_iff, MulAction.mem_orbit_iff] at hx2
  obtain ⟨γ, hγ⟩ := hx2
  have hγ' : (γ : PSL(2, ℝ)) • (sl2zToPSL2R A • (∞ : OnePoint ℝ)) =
      (g : PSL(2, ℝ)) • (sl2zToPSL2R A • (∞ : OnePoint ℝ)) := hγ
  -- lifts
  obtain ⟨ĝ, hĝ⟩ := QuotientGroup.mk_surjective (g : PSL(2, ℝ))
  have hγP : (γ : PSL(2, ℝ)) ∈ K0.map piZ := by rw [image_K0]; exact γ.2
  obtain ⟨γh, hγhK, hγh⟩ := Subgroup.mem_map.mp hγP
  have hĝN : ĝ ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
    rw [normalizer_K0_iff]
    change (QuotientGroup.mk ĝ : PSL(2, ℝ)) ∈ NH
    rw [hĝ]; exact g.2
  set ĥ := γh⁻¹ * ĝ with hĥ
  have hĥN : ĥ ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.le_normalizer hγhK)) hĝN
  have hpĥ : piZ ĥ = (γ : PSL(2, ℝ))⁻¹ * g := by
    rw [hĥ, map_mul, map_inv, hγh]
    change _ * (QuotientGroup.mk ĝ : PSL(2, ℝ)) = _
    rw [hĝ]
  -- `ĥ` fixes `1/14`
  set Â := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A with hÂ
  have hfixP : (piZ (Â⁻¹ * ĥ * Â) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, hpĥ, mul_smul]
    have hA : (piZ Â : PSL(2, ℝ)) = sl2zToPSL2R A := rfl
    rw [hA]
    rw [← hγ', inv_smul_smul, inv_smul_smul]
  have h10 := (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff (Â⁻¹ * ĥ * Â)).mp
    hfixP
  rw [coe_mul, coe_mul, coe_inv, hÂ, coe_map] at h10
  simp [A, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h10
  obtain ⟨j, hj⟩ := fix_eq ĥ hĥN (by linarith)
  -- `v = normalizerAut ⟨piZ ĥ⟩`
  have hgĥ : Analytic.normalizerAut g =
      Analytic.normalizerAut (⟨piZ ĥ, (normalizer_K0_iff ĥ).mp hĥN⟩ : NH) := by
    have e : g = (⟨piZ ĝ, (normalizer_K0_iff ĝ).mp hĝN⟩ : NH) := by
      apply Subtype.ext
      change (g : PSL(2, ℝ)) = QuotientGroup.mk ĝ
      rw [hĝ]
    rw [e]
    apply nAut_eq
    rw [hĥ, ← mul_assoc]
    have hinv : ĝ⁻¹ ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := Subgroup.inv_mem _ hĝN
    have := (Subgroup.mem_normalizer_iff.mp hinv γh⁻¹).mp (K0.inv_mem hγhK)
    rwa [inv_inv] at this
  -- `ĥ = ±M(j)` and `M(j) = G^r · M(28q)`
  have hMN : MS j ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
    have hr : 0 ≤ j % 28 := Int.emod_nonneg _ (by norm_num)
    have hj' : MS j = MS ((j % 28).toNat) * MS (28 * (j / 28)) := by
      have hd : j % 28 + 28 * (j / 28) = j := by omega
      rw [MS_mul, Int.toNat_of_nonneg hr, hd]
    rw [hj', MS_nat]
    refine Subgroup.mul_mem _ (Subgroup.pow_mem _ ?_ _) (Subgroup.le_normalizer (MS28_mem _))
    rw [normalizer_K0_iff]; exact (gT).2
  have h2 : Analytic.normalizerAut (⟨piZ ĥ, (normalizer_K0_iff ĥ).mp hĥN⟩ : NH) =
      Analytic.normalizerAut (⟨piZ (MS j), (normalizer_K0_iff _).mp hMN⟩ : NH) := by
    apply nAut_eq
    rcases hj with hj | hj
    · have : ĥ = MS j := Subtype.ext hj
      rw [this, inv_mul_cancel]; exact K0.one_mem
    · have : ĥ = -MS j := Subtype.ext (by rw [coe_neg]; exact hj)
      have hm : (-MS j)⁻¹ * MS j = -1 := by
        have hi : (-MS j)⁻¹ = -(MS j)⁻¹ :=
          inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
        rw [hi, neg_mul, inv_mul_cancel]
      rw [this, hm]
      exact neg_one_mem_gammaDeltaReal 196 _ OpusFour.Table2Mask.T2Row22.neg_one_mem_Da
  set r := (j % 28).toNat with hrdef
  have h3 : Analytic.normalizerAut (⟨piZ (MS j), (normalizer_K0_iff _).mp hMN⟩ : NH) = uAut ^ r := by
    rw [T2Row22Cusp.uAut, ← L36.normalizerAut_pow]
    have e : gT ^ r = (⟨piZ (G ^ r), by rw [map_pow]; exact Subgroup.pow_mem _ gT.2 _⟩ : NH) :=
      Subtype.ext (by change (piZ G) ^ r = piZ (G ^ r); rw [map_pow])
    rw [e]
    apply nAut_eq
    have hr : 0 ≤ j % 28 := Int.emod_nonneg _ (by norm_num)
    have hj' : MS j = MS r * MS (28 * (j / 28)) := by
      have hd : j % 28 + 28 * (j / 28) = j := by omega
      rw [MS_mul, hrdef, Int.toNat_of_nonneg hr, hd]
    rw [hj', MS_nat, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact K0.inv_mem (MS28_mem _)
  rw [hgĥ, h2, h3]
  exact Subgroup.npow_mem_zpowers uAut r

/-- **Table 2, row 22: genus 109, exactly 672 automorphisms, all modular.** -/
theorem table2_row22_full :
    Analytic.genus H = 109 ∧ Nat.card (Analytic.Aut H) = 672 ∧
      ∀ v : Analytic.Aut H, Analytic.IsModular v :=
  T2Row22Stab.table2_row22_full_of_stab hstab

/-- The same exclusion through the generic `StabIndex.card_ne` (a check of its hypotheses). -/
theorem card_ne_1344' : Nat.card (Analytic.Aut H) ≠ 1344 :=
  StabIndex.card_ne x0 uAut T2Row22Cusp.uAut_x0 (by rw [T2Row22Cusp.orderOf_uAut]; norm_num) hstab
    (m := 672) (Paper60.OpusFour.table2_modularAutomorphisms (22 : Fin 28)) [2, 3, 168] T2Row22Stab.D
    T2Row22Stab.mem_D T2Row22Stab.triple (by norm_num) (by norm_num) (by norm_num)
    (by rw [T2Row22Cusp.k_genus]; norm_num) (by
      intro e he hd
      rw [T2Row22Cusp.orderOf_uAut] at hd ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · norm_num at hd
      · norm_num at hd
      · norm_num)

end

end Paper60.OpusBases.T2Row22Hstab

#print axioms Paper60.OpusBases.T2Row22Hstab.hstab
#print axioms Paper60.OpusBases.T2Row22Hstab.table2_row22_full
#print axioms Paper60.OpusBases.T2Row22Hstab.card_ne_1344'
