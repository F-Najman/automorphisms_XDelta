import Paper60.X0Aut.Trace96
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-! Order four in the modular group of X₀(96) can only fix cusps. -/
namespace Paper60.X0Aut.Trace96
open Matrix Matrix.SpecialLinearGroup OpusBases.X96Inf OpusBases.X96T
open OpusBases.G96 (H)
open scoped MatrixGroups UpperHalfPlane

private theorem trace_bound {g : SL(2, ℝ)} {z : ℍ} (hz : g • z = z) (hg : piZ g ≠ 1) :
    |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 :=
  (Matrix.isElliptic_iff_abs_trace_lt_two g.det_coe).mp
    (isElliptic_of_smul_eq_self_of_ne_one hz hg)

theorem free {g : PSL(2, ℝ)} (hg : g ∈ Analytic.projectiveGroup H) {z : ℍ}
    (hz : g • z = z) : g = 1 := by
  rw [← image_K0] at hg
  obtain ⟨A,hA,rfl⟩ := Subgroup.mem_map.mp hg
  by_contra hn
  have ht := trace_bound (g := A) (z := z) hz hn
  obtain ⟨p,hp,e⟩ := entry_of_mem hA
  rw [trace_fin_two, e, e] at ht
  have hb : |p 0 0 + p 1 1| < (2 : ℤ) := by exact_mod_cast ht
  have hd := p.det_coe
  rw [det_fin_two] at hd
  have hc := ((OpusBases.G96.mem_H_iff p).mp hp).1
  have h := congrArg (Int.castRingHom (ZMod 96)) hd
  simp only [map_sub, map_mul, map_one, Int.coe_castRingHom, hc, mul_zero, sub_zero] at h
  have h' : (((p 0 0 + p 1 1 : ℤ) : ZMod 96) - p 1 1) * p 1 1 = 1 := by
    push_cast
    rwa [add_sub_cancel_right]
  have check : ∀ d : ZMod 96, (-1-d)*d ≠ 1 ∧ (0-d)*d ≠ 1 ∧ (1-d)*d ≠ 1 := by
    decide +kernel
  obtain ⟨h1,h2,h3⟩ := check (p 1 1)
  rw [abs_lt] at hb
  rcases (show p 0 0 + p 1 1 = -1 ∨ p 0 0 + p 1 1 = 0 ∨ p 0 0 + p 1 1 = 1 by omega)
    with he|he|he <;> rw [he] at h' <;> push_cast at h' <;> contradiction

private theorem tr_sq (g : SL(2, ℝ)) :
    ((g^2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 2 := by
  have hd := g.det_coe
  rw [det_fin_two] at hd
  rw [sq, coe_mul, trace_fin_two, trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -2 * hd

private theorem involution_trace (g : SL(2, ℝ)) {z : ℍ} (hz : g • z = z)
    (hg : piZ g ≠ 1) (hs : piZ g ^ 2 = 1) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
  have hb := abs_lt.mp (trace_bound hz hg)
  rw [← map_pow] at hs
  have hm : g ^ 2 ∈ Subgroup.center SL(2, ℝ) := (QuotientGroup.eq_one_iff _).mp hs
  have h := tr_sq g
  rw [trace_fin_two] at hb ⊢
  rcases mem_center_iff_eq_one_or_eq_neg_one.mp hm with he | he <;>
    rw [he] at h <;> norm_num [trace_fin_two] at h <;> nlinarith

private theorem sq_one (g : NH) {z : ℍ} (hz : (g : PSL(2, ℝ)) • z = z)
    (h4 : (g : PSL(2, ℝ)) ^ 4 = 1) : (g : PSL(2, ℝ)) ^ 2 = 1 := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (g : PSL(2, ℝ))
  change piZ A = _ at hA
  have hn := (normalizer_K0_iff A).mpr (by rw [hA]; exact g.2)
  rw [← hA] at hz h4 ⊢
  by_contra h2
  have hf : (A^2 : SL(2, ℝ)) • z = z := by
    change (A : SL(2, ℝ)) • z = z at hz
    rw [sq, mul_smul, hz, hz]
  have ht := involution_trace (A^2) hf (by rwa [map_pow]) (by rw [map_pow, ← pow_mul]; exact h4)
  rw [tr_sq] at ht
  exact trace_sq_ne_two A hn (sub_eq_zero.mp ht)

theorem no_four {u : Analytic.Aut H} (hu : Analytic.IsModular u) (ho : orderOf u = 4)
    (z : ℍ) (hf : u (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' z)) : False := by
  obtain ⟨g,rfl⟩ := hu
  have he : (Quotient.mk'' ((g : PSL(2, ℝ)) • z) :
      MulAction.orbitRel.Quotient (Analytic.projectiveGroup H) ℍ) = Quotient.mk'' z :=
    Subgroup.CompactifiedQuotient.ofQuotient.inj hf
  obtain ⟨γ,hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he)
  let a : NH := ⟨γ, Subgroup.le_normalizer γ.2⟩
  let b := a⁻¹ * g
  have hz : (b : PSL(2, ℝ)) • z = z := by
    change ((γ : PSL(2, ℝ))⁻¹ * (g : PSL(2, ℝ))) • z = z
    rw [mul_smul, ← hγ]
    exact inv_smul_smul (γ : PSL(2, ℝ)) z
  have ha : Analytic.normalizerAut (H := H) a = 1 := by
    rw [← L36.normalizerAut_one, Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one,
      QuotientGroup.eq_one_iff]
    exact γ.2
  have hb : Analytic.normalizerAut (H := H) b = Analytic.normalizerAut g := by
    conv_rhs => rw [show g = a*b by exact (mul_inv_cancel_left a g).symm, L36.normalizerAut_mul, ha, one_mul]
  rw [← hb] at ho
  have key (n : ℕ) : Analytic.normalizerAut (H := H) b ^ n = 1 ↔
      (b : PSL(2, ℝ)) ^ n ∈ Analytic.projectiveGroup H := by
    rw [← L36.normalizerAut_pow, ← L36.normalizerAut_one, Analytic.normalizerAut_eq_iff,
      QuotientGroup.mk_one, QuotientGroup.eq_one_iff]
    rfl
  have h4 := (key 4).mp (orderOf_dvd_iff_pow_eq_one.mp ho.dvd)
  have he4 := free h4 (z := z) (by simp only [show 4 = 2+2 by rfl, pow_add, sq, mul_smul, hz])
  have hd := orderOf_dvd_of_pow_eq_one ((key 2).mpr (by rw [sq_one b hz he4]; exact Subgroup.one_mem _))
  rw [ho] at hd
  contradiction

end Paper60.X0Aut.Trace96
