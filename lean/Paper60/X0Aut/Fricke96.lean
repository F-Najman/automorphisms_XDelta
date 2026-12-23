import Paper60.X0Aut.Core96
import NormalizerLean.T8iso

/-! # The translation and Fricke involution at 96

For t the quarter translation and w the Fricke involution, the three
squares a = t², b = waw and r = (tw)² belong to the normal core in both
larger cases. The matrix computations below separate r from 1, a, b and ba.
-/
namespace Paper60.X0Aut.L96
open Matrix Matrix.SpecialLinearGroup NormalizerLean
open OpusBases.X96T (K0 piZ image_K0 comap_image_K0 Sk_mem_normalizer mem_K0_of tAut)
open OpusBases.X96Inf (normalizer_K0_iff)
open scoped MatrixGroups
noncomputable section

abbrev RNorm := Subgroup.normalizer (K0 : Set SL(2, ℝ))
def act : RNorm →* Analytic.Aut H where
  toFun g := Analytic.normalizerAut ⟨piZ g, (normalizer_K0_iff _).mp g.2⟩
  map_one' := by
    rw [← L36.normalizerAut_one]
    congr 1
  map_mul' g h := by
    rw [← L36.normalizerAut_mul]
    congr 1

theorem act_eq (g h : RNorm) : act g = act h ↔ (g : SL(2, ℝ))⁻¹ * h.val ∈ K0 := by
  change Analytic.normalizerAut (H := H) _ = Analytic.normalizerAut _ ↔ _
  rw [Analytic.normalizerAut_eq_iff, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  change (piZ g.val)⁻¹ * piZ h.val ∈ Analytic.projectiveGroup H ↔ _
  rw [← map_inv, ← map_mul, ← image_K0]
  exact SetLike.ext_iff.mp comap_image_K0 _

abbrev T : RNorm := ⟨S 4,Sk_mem_normalizer⟩
abbrev W : RNorm := ⟨fricke 96 (by decide), by
  have he : K0 = Gamma0R 96 := by
    change gammaDeltaReal 96 ⊤ = _
    rw [gammaDeltaReal, gammaDelta_top]
    rfl
  unfold RNorm
  rw [he]
  exact isAtkinLehner_mem_normalizer' (dvd_refl 96) (fricke_isAtkinLehner 96 (by decide))⟩

abbrev A := T^2
abbrev B := W*A*W
abbrev R := (T*W)^2
abbrev w := act W
abbrev a := act A
abbrev b := act B
abbrev r := act R

theorem w_mem : w ∈ M := Analytic.normalizerAut_isModular _
theorem t_eq : act T = tAut := rfl
theorem a_eq : a = tAut^2 := map_pow act T 2
theorem b_eq : b = w*a*w := by rw [b,B,map_mul,map_mul]
theorem r_eq : r = (tAut*w)^2 := by rw [r,R,map_pow,map_mul,t_eq]

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

theorem w_sq : w^2 = 1 := by
  rw [w,← map_pow,← map_one act,eq_comm,act_eq]
  change (1 : SL(2, ℝ))⁻¹ * (fricke 96 (by decide))^2 ∈ K0
  rw [inv_one,one_mul]
  have hs : Real.sqrt 96 * Real.sqrt 96 = 96 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 96 ≠ 0 := by positivity
  refine mem_K0_of _ (-1) 0 0 (-1) (by norm_num) ?_ (by simp) (by decide +kernel)
  rw [sq,coe_mul,coe_fricke]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> nlinarith [hs]

private theorem matT : (T.val : Mat) = !![1,1/4;0,1] := by
  change ((S 4 : SL(2, ℝ)) : Mat) = _
  rw [coe_S]; norm_num

private theorem eqA : A.val = S 2 := by
  apply Subtype.ext
  change ((S 4 ^ 2 : SL(2, ℝ)) : Mat) = _
  rw [coe_S_pow,coe_S]; norm_num

theorem matA : (A.val : Mat) = !![1,1/2;0,1] := by rw [eqA,coe_S]; norm_num

theorem matB : (B.val : Mat) = !![-1,0;48,-1] := by
  change ((fricke 96 (by decide) * A.val * fricke 96 (by decide) : SL(2, ℝ)) : Mat) = _
  rw [eqA,coe_fricke_S_fricke 96 2 _ (by decide)]
  norm_num

theorem matR : (R.val : Mat) = !![5,-1/4;24,-1] := by
  rw [R,sq,mul_assoc,← mul_assoc W T W,Subgroup.coe_mul,coe_mul,matT]
  have hu := coe_fricke_S_fricke 96 4 (by decide) (by decide)
  change ((W*T*W).val : Mat) = _ at hu
  rw [hu]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem r_sq : r^2 = 1 := by
  rw [r, ← map_pow, ← map_one act, eq_comm, act_eq,Subgroup.coe_one,inv_one,one_mul]
  refine mem_K0_of _ 19 (-1) 96 (-5) (by norm_num) ?_ (by decide) (by decide +kernel)
  rw [sq, Subgroup.coe_mul,coe_mul,matR]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem tb : Commute tAut b := by
  change act T * act B = act B * act T
  rw [← map_mul, ← map_mul,act_eq]
  refine mem_K0_of _ 13 3 576 133 (by norm_num) ?_ (by decide) (by decide +kernel)
  have m (x y : RNorm) : ((x*y).val : Mat) = (x.val : Mat) * (y.val : Mat) := coe_mul _ _
  rw [coe_mul,coe_inv,m T B,m B T,matT,matB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, trace_fin_two]

theorem ar : Commute a r := by
  change act A * act R = act R * act A
  rw [← map_mul, ← map_mul,act_eq]
  refine mem_K0_of _ 13 6 288 133 (by norm_num) ?_ (by decide) (by decide +kernel)
  rw [Subgroup.coe_mul,Subgroup.coe_mul,coe_mul,coe_inv,coe_mul,coe_mul,matA,matR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, trace_fin_two]

private theorem obstruction (g h : RNorm) (n : ℤ)
    (he : (((g.val⁻¹ * h.val : SL(2, ℝ)) : Mat) 1 0) = (n : ℝ))
    (hn : (n : ZMod 96) ≠ 0) : act g ≠ act h := by
  intro e
  obtain ⟨p,hp,ep⟩ := OpusBases.X96Inf.entry_of_mem ((act_eq g h).mp e)
  rw [ep] at he
  have hc : p 1 0 = n := by exact_mod_cast he
  apply hn
  rw [← hc]
  exact ((OpusBases.G96.mem_H_iff p).mp hp).1

theorem b_ne_a : b ≠ a := by
  apply obstruction B A (-48) _ (by decide)
  rw [coe_mul,coe_inv,matB,matA]
  norm_num [adjugate_fin_two,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

theorem r_distinct : r ≠ 1 ∧ r ≠ a ∧ r ≠ b ∧ r ≠ b*a := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← map_one act]
    apply obstruction R 1 (-24) _ (by decide)
    rw [Subgroup.coe_one,mul_one,coe_inv,matR]
    norm_num [adjugate_fin_two,trace_fin_two]
  · apply obstruction R A (-24) _ (by decide)
    rw [coe_mul,coe_inv,matR,matA]
    norm_num [adjugate_fin_two,trace_fin_two, Matrix.mul_apply,Fin.sum_univ_two]
  · apply obstruction R B 264 _ (by decide)
    rw [coe_mul,coe_inv,matR,matB]
    norm_num [adjugate_fin_two,trace_fin_two, Matrix.mul_apply,Fin.sum_univ_two]
  · rw [b,a,← map_mul]
    apply obstruction R (B*A) 264 _ (by decide)
    rw [Subgroup.coe_mul,coe_mul,coe_inv,coe_mul,matR,matB,matA]
    norm_num [adjugate_fin_two,trace_fin_two, Matrix.mul_apply,Fin.sum_univ_two]

end
end Paper60.X0Aut.L96
