import Paper60.OpusBases.X96Inf

/-! No real normalizer of Γ₀(96) has squared trace two. Conjugating
the two elementary unipotents gives integrality constraints. Reduction
modulo nine at the prime three then rules out elliptic order four. -/

namespace Paper60.X0Aut.Trace96
open Matrix Matrix.SpecialLinearGroup OpusBases.X96Inf OpusBases.X96T
open scoped MatrixGroups

private theorem residue (m n k l u : ℤ)
    (hu : u^2 = 192*k) (hs : (m+n)^2 = 4*l*k)
    (hp : 4*m*n = (2-m-n)^2) : False := by
  have h9 := congrArg (Int.castRingHom (ZMod 9)) hu
  simp only [map_pow, map_mul, map_ofNat, Int.coe_castRingHom] at h9
  have h3 : 3 ∣ k := by
    have test : ∀ a b : ZMod 9, a^2 = 192*b → 3*b = 0 := by decide
    have h : ((3*k : ℤ) : ZMod 9) = 0 := by push_cast; exact test _ _ h9
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    norm_num at h
    omega
  have hk : (k : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h3
  have hs' := congrArg (Int.castRingHom (ZMod 3)) hs
  have hp' := congrArg (Int.castRingHom (ZMod 3)) hp
  simp only [map_pow, map_mul, map_ofNat, map_add, map_sub, Int.coe_castRingHom, hk, mul_zero] at hs' hp'
  have test : ∀ a b : ZMod 3, (a+b)^2 = 0 → 4*a*b = (2-a-b)^2 → False := by decide
  exact test _ _ hs' hp'

private theorem arithmetic (a b c d : ℝ) (m n k l u : ℤ)
    (hm : (m : ℝ) = a^2) (hn : (n : ℝ) = d^2)
    (hk : 96*(k : ℝ) = c^2) (hl : (l : ℝ) = 96*b^2)
    (hu : (u : ℝ) = (a+d)*c) (hd : a*d-b*c = 1) (ht : (a+d)^2 = 2) : False := by
  have h1 : (u : ℝ)^2 = 192*k := by rw [hu, mul_pow, ht, ← hk]; ring
  have h2 : (m : ℝ)+n = -2*b*c := by rw [hm, hn]; linear_combination ht - 2*hd
  have h3 : ((m : ℝ)+n)^2 = 4*l*k := by
    rw [h2, hl]
    linear_combination -4*b^2*hk
  have h4 : 4*(m : ℝ)*n = (2-m-n)^2 := by
    have : 2-(m : ℝ)-n = 2*a*d := by rw [hm, hn]; linear_combination -ht
    rw [this, hm, hn]; ring
  exact residue m n k l u (by exact_mod_cast h1) (by exact_mod_cast h3) (by exact_mod_cast h4)

theorem trace_sq_ne_two (g : SL(2, ℝ)) (hg : g ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ))) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 ≠ 2 := by
  intro ht
  have hgi := Subgroup.inv_mem _ hg
  have h2 := (Subgroup.mem_normalizer_iff.mp hgi _).mp T1_mem
  rw [inv_inv] at h2
  obtain ⟨p,hp,ep⟩ := entry_of_mem ((Subgroup.mem_normalizer_iff.mp hg _).mp T1_mem)
  obtain ⟨q,_,eq⟩ := entry_of_mem h2
  obtain ⟨r,_,er⟩ := entry_of_mem ((Subgroup.mem_normalizer_iff.mp hg _).mp L1_mem)
  have hc := ((OpusBases.G96.mem_H_iff p).mp hp).1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  obtain ⟨k,hk⟩ := hc
  have hd := g.det_coe
  rw [det_fin_two] at hd
  rw [trace_fin_two] at ht
  refine arithmetic (g 0 0) (g 0 1) (g 1 0) (g 1 1)
    (p 0 1) (q 0 1) (-k) (-(r 0 1)) (q 0 0 - p 0 0) ?_ ?_ ?_ ?_ ?_ hd ht
  · rw [← ep]
    simp only [coe_mul, coe_inv]
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, T1]
    ring
  · rw [← eq]
    simp only [coe_mul, coe_inv]
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, T1]
    ring
  · have h := ep 1 0
    rw [hk] at h
    push_cast at h ⊢
    simp only [coe_mul, coe_inv] at h
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, T1] at h
    linear_combination h
  · rw [Int.cast_neg, ← er]
    simp only [coe_mul, coe_inv]
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, L1]
    ring
  · rw [Int.cast_sub, ← eq, ← ep]
    simp only [coe_mul, coe_inv]
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, T1]
    ring

end Paper60.X0Aut.Trace96
