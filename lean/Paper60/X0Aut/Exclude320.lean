import Paper60.X0Aut.Fricke96
import Paper60.X0Aut.FiveCount

/-! # Excluding order 320 on X₀(96)

Any automorphism centralizing the half translation takes infinity to a
cusp and is therefore modular. An element of order five would centralize
the entire order-32 core, which contains that translation. -/
namespace Paper60.X0Aut.L96
open Matrix Matrix.SpecialLinearGroup Subgroup
open OpusBases.X96T (K0 piZ image_K0 tAut tAut_isModular tAut_x0 x0 orderOf_tAut)
open scoped MatrixGroups UpperHalfPlane
noncomputable section
local instance : Finite (Analytic.Aut H) := OpusBases.X96T.finiteAut

private theorem no_interior {D : SL(2, ℝ)} (hD : D ∈ K0) {z : ℍ}
    (hf : piZ (D*A.val) • z = z) : False := by
  have hn : piZ (D*A.val) ≠ 1 := by
    intro he
    have hm := OpusBases.X96T.ker_piZ_le (show D*A.val ∈ piZ.ker from he)
    have h : a = 1 := by
      rw [a, ← map_one act,eq_comm,act_eq, Subgroup.coe_one, inv_one, one_mul]
      exact (K0.mul_mem_cancel_left hD).mp hm
    rw [a_eq, ← orderOf_dvd_iff_pow_eq_one,orderOf_tAut] at h
    contradiction
  have ht := Trace96.trace_bound (z := z) hf hn
  obtain ⟨p,hp,e⟩ := OpusBases.X96Inf.entry_of_mem hD
  have hc := ((OpusBases.G96.mem_H_iff p).mp hp).1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  obtain ⟨k,hk⟩ := hc
  let t : ℤ := p 0 0 + p 1 1 + 48*k
  have he : ((D*A.val : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = t := by
    rw [Matrix.SpecialLinearGroup.coe_mul, matA, trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, e, hk, t]
    ring
  rw [he] at ht
  have hb : |t| < (2 : ℤ) := by exact_mod_cast ht
  rw [abs_lt] at hb
  have hd := p.det_coe
  rw [det_fin_two, hk] at hd
  have h := congrArg (Int.castRingHom (ZMod 48)) hd
  have h' : (((t : ℤ) : ZMod 48) - p 1 1) * p 1 1 = 1 := by
    norm_num [t] at h ⊢
    rw [show (96 : ZMod 48) = 0 by decide,zero_mul,mul_zero,sub_zero] at h
    rw [show (48 : ZMod 48) = 0 by decide,zero_mul,add_zero,add_sub_cancel_right]
    exact h
  have check : ∀ d : ZMod 48, (-1-d)*d ≠ 1 ∧ (0-d)*d ≠ 1 ∧ (1-d)*d ≠ 1 := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := check (p 1 1)
  rcases (show t = -1 ∨ t = 0 ∨ t = 1 by omega) with ht|ht|ht <;>
    rw [ht] at h' <;> push_cast at h' <;> contradiction

theorem fixed_half_is_cusp {x : X} (hx : a x = x) : x ∈ cusps := by
  cases x with
  | ofCusp c => exact ⟨c,rfl⟩
  | ofQuotient q =>
    induction q using Quotient.inductionOn' with
    | h z =>
      have he : (Quotient.mk'' (piZ A.val • z) :
          MulAction.orbitRel.Quotient (Analytic.projectiveGroup H) ℍ) = Quotient.mk'' z :=
        Subgroup.CompactifiedQuotient.ofQuotient.inj hx
      obtain ⟨γ,hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he)
      have hd := (Analytic.projectiveGroup H).inv_mem γ.2
      have hd' : (γ : PSL(2, ℝ))⁻¹ ∈ K0.map piZ := by rw [image_K0]; exact hd
      obtain ⟨D,hD,h⟩ := Subgroup.mem_map.mp hd'
      apply (no_interior hD (z := z) ?_).elim
      rw [map_mul,h,mul_smul,← hγ]
      exact inv_smul_smul (γ : PSL(2, ℝ)) z

theorem centralizer_half : centralizer {a} ≤ M := by
  intro g hg
  apply modular_of_cusp_image (a := g) (x := x0) ⟨_,rfl⟩
  apply fixed_half_is_cusp
  have ht : a x0 = x0 := by
    rw [a_eq,sq,Diffeomorph.mul_apply,tAut_x0,tAut_x0]
  change (a*g) x0 = g x0
  rw [← (mem_centralizer_singleton_iff.mp hg).eq,Diffeomorph.mul_apply,ht]

theorem a_core (h : Nat.card (Analytic.Aut H) ≠ 64) : a ∈ M.normalCore := by
  rw [a_eq]
  exact sq_mem_of_index_two (core_index h) (⟨tAut,tAut_isModular⟩ : M)

theorem conjugate_in_core (h : Nat.card (Analytic.Aut H) ≠ 64) :
    ∃ u ∈ M.normalCore, u*a*u⁻¹ = b := by
  have hw : w⁻¹ = w := inv_eq_of_mul_eq_one_left (by rw [← sq, w_sq])
  by_cases hm : w ∈ M.normalCore
  · exact ⟨w,hm,by rw [hw,b_eq]⟩
  have ht : tAut*w ∈ M.normalCore :=
    (mul_mem_iff_of_index_two (core_index h) (a := ⟨tAut,tAut_isModular⟩)
      (b := ⟨w,w_mem⟩)).mpr (iff_of_false (translation_not_in_core h) hm)
  refine ⟨tAut*w,ht,?_⟩
  rw [_root_.mul_inv_rev,hw,mul_assoc tAut,← mul_assoc, mul_assoc tAut, ← b_eq,
    tb.eq,mul_assoc,mul_inv_cancel,mul_one]

theorem core_no_five (h : Nat.card (Analytic.Aut H) ≠ 64) (f : MulAut M.normalCore) :
    orderOf f ≠ 5 := by
  obtain ⟨u,hu,he⟩ := conjugate_in_core h
  have hb : b ∈ M.normalCore := he ▸ Normal.conj_mem _ (a_core h) u
  have hr : r ∈ M.normalCore := by
    rw [r_eq]
    exact sq_mem_of_index_two (core_index h) (⟨tAut*w,M.mul_mem tAut_isModular w_mem⟩ : M)
  refine Five32.no_five (core_card h) ⟨a,a_core h⟩ ⟨b,hb⟩ ⟨r,hr⟩
    ⟨⟨u,hu⟩,Subtype.ext he,fun e => b_ne_a (congrArg Subtype.val e)⟩
    ?_ ?_ (Subtype.ext r_sq) (Subtype.ext ar.eq) f
  · exact ⟨fun e => r_distinct.1 (congrArg Subtype.val e),
      fun e => r_distinct.2.1 (congrArg Subtype.val e),
      fun e => r_distinct.2.2.1 (congrArg Subtype.val e),
      fun e => r_distinct.2.2.2 (congrArg Subtype.val e)⟩
  · apply Subtype.ext
    change a^2 = 1
    rw [a_eq,← pow_mul,← orderOf_dvd_iff_pow_eq_one,orderOf_tAut]

theorem exclude_320 : Nat.card (Analytic.Aut H) ≠ 320 := by
  intro hc
  have h : Nat.card (Analytic.Aut H) ≠ 64 := by omega
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := Analytic.Aut H) 5 (by rw [hc]; decide)
  let f : Analytic.Aut H →* MulAut M.normalCore := MulAut.conjNormal
  have hd := (orderOf_map_dvd f g).trans hg.dvd
  have hf : f g = 1 := orderOf_eq_one_iff.mp
    (((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ hd).resolve_right (core_no_five h _))
  have ha := MulAut.conjNormal_apply (H := M.normalCore) g ⟨a,a_core h⟩
  change ((f g ⟨a,a_core h⟩ : M.normalCore) : Analytic.Aut H) = g*a*g⁻¹ at ha
  rw [hf] at ha
  have hm : g ∈ M := centralizer_half (mem_centralizer_singleton_iff.mpr
    (mul_inv_eq_iff_eq_mul.mp ha.symm))
  have hv := M.orderOf_dvd_natCard hm
  rw [hg,show Nat.card M = 64 from modular_card] at hv
  contradiction

theorem final_pair : Nat.card (Analytic.Aut H) = 64 ∨ Nat.card (Analytic.Aut H) = 192 := by
  have h := refined_orders
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  exact h.imp_right fun e => e.resolve_right exclude_320

end
end Paper60.X0Aut.L96
