import Check69Degree

/-! The three square classes over the rational parameter field. -/
namespace Paper60.OpusBases.X69.Model

open Polynomial Paper60.X13ModelWork.SexticExtension
open scoped IntermediateField

noncomputable section
set_option maxHeartbeats 2600000

def A : ℂ[X] := X^4 - 2*X^3 - 5*X^2 + 6*X - 3
def B : ℂ[X] := X^6 + 4*X^5 + 6*X^4 + 2*X^3 - 3*X^2 + 2*X + 5

theorem v_sq : v^2 = aeval t A := by simpa [A, map_ofNat] using model.2.2.2.1
theorem z_sq : z^2 = aeval t B := by simpa [B, map_ofNat] using model.2.2.2.2

private theorem nonsquare (P : ℂ[X]) (h : P.Separable) (hd : 0 < P.natDegree) :
    ¬ IsSquare (algebraMap ℂ[X] (RatFunc ℂ) P) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree h.ne_zero]
    exact_mod_cast hd.ne')
  exact not_isSquare_ratFunc_of_separable h hz

private theorem sep {P U V : ℂ[X]} {n : ℕ} (hn : n ≠ 0)
    (h : U*P + V*derivative P = (n : ℂ[X])) : P.Separable := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨C (n : ℂ)⁻¹ * U, C (n : ℂ)⁻¹ * V, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_natCast C, ← map_mul, inv_mul_cancel₀ hc, map_one]

theorem sep_A : A.Separable := by
  apply sep (U := 104*X^2 - 104*X - 358) (V := -26*X^3 + 39*X^2 + 161*X - 87)
    (by decide : 552 ≠ 0)
  simp [A, derivative_pow, derivative_mul, derivative_ofNat, map_ofNat]
  ring

theorem sep_B : B.Separable := by
  apply sep (U := -540*X^4 - 1038*X^3 - 694*X^2 + 458*X - 90)
    (V := 90*X^5 + 233*X^4 + 211*X^3 - 121*X^2 - 104*X + 317)
    (by decide : 184 ≠ 0)
  simp [B, derivative_pow, derivative_mul, derivative_ofNat, map_ofNat]
  ring

theorem sep_AB : (A*B).Separable := by
  apply sep (U := 33717220*X^8 + 313593806*X^7 - 13339974*X^6 - 2155895702*X^5 -
      3024440462*X^4 + 488503380*X^3 + 3693278220*X^2 - 202359536*X - 931837264)
    (V := -3371722*X^9 - 32033725*X^8 + 996352*X^7 + 280867334*X^6 + 460341150*X^5 -
      66986073*X^4 - 710774633*X^3 + 186550703*X^2 + 660575087*X - 434362401)
    (by decide : 3552861336 ≠ 0)
  simp [A, B, derivative_pow, derivative_mul, derivative_ofNat, map_ofNat]
  ring

theorem deg_A : A.natDegree = 4 := by unfold A; compute_degree!
theorem deg_B : B.natDegree = 6 := by unfold B; compute_degree!

abbrev K := ℂ⟮t⟯

theorem v_out : v ∉ K :=
  notMem_adjoin_of_sq_eq (nonsquare _ sep_A (by rw [deg_A]; decide)) transcendental_t v_sq

theorem z_out : z ∉ K :=
  notMem_adjoin_of_sq_eq (nonsquare _ sep_B (by rw [deg_B]; decide)) transcendental_t z_sq

theorem vz_out : v*z ∉ K := by
  apply notMem_adjoin_of_sq_eq (nonsquare _ sep_AB ?_) transcendental_t
  · rw [mul_pow, v_sq, z_sq, map_mul]
  · rw [natDegree_mul sep_A.ne_zero sep_B.ne_zero, deg_A, deg_B]
    decide

theorem deg_v : Module.finrank K K⟮v⟯ = 2 :=
  finrank_adjoin_of_sq_eq (nonsquare _ sep_A (by rw [deg_A]; decide)) transcendental_t v_sq

theorem deg_z : Module.finrank K K⟮z⟯ = 2 :=
  finrank_adjoin_of_sq_eq (nonsquare _ sep_B (by rw [deg_B]; decide)) transcendental_t z_sq

end
end Paper60.OpusBases.X69.Model

#print axioms Paper60.OpusBases.X69.Model.vz_out
