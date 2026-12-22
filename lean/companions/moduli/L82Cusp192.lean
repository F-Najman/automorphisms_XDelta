import L82Hecke192
import L82Level192

/-! # Worker 2's premise `CuspTests192`, certified (Worker 1)

On `S₂(Γ_Δ(192))` (Table 1 entry 41, Δ = ⟨−1, 91, 191⟩, genus 41) with `D = ⟨7⟩`, `T = T₅`:
`T² − 4 = 0` on `D = 1` (the 21 trivial-character eta quotients) and `T (T² − 12) = 0` on `D = −1`
(the 20 eta quotients of character (6/·)). Both follow from the T₅ matrices of `L82Hecke192`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Paper60.Lemma82.Cusp192

open Paper60.Lemma82 Paper60.Lemma82.Forms192 Paper60.IndependentWork.HeckeInclusion Polynomial

noncomputable section

theorem acts_ofNat' {n : ℕ} (b : Fin n → SX) (k : ℕ) [k.AtLeastTwo] :
    Acts (OfNat.ofNat k : Module.End ℂ SX) b (((k : ℤ) : Matrix (Fin n) (Fin n) ℚ)) := by
  rw [show (OfNat.ofNat k : Module.End ℂ SX) = ((k : ℤ) : Module.End ℂ SX) by
    rw [Int.cast_natCast]; rfl]
  exact acts_intCast b (k : ℤ)

theorem acts_vanish {n : ℕ} {O : Module.End ℂ SX} {b : Fin n → SX} {M : Matrix (Fin n) (Fin n) ℚ}
    (h : Acts O b M) (hM : M = 0) (i : Fin n) : O (b i) = 0 := by
  rw [h i, hM]
  simp

theorem plus_test : Plus.T5 ^ 2 - (((4 : ℕ) : ℤ) : Matrix (Fin 21) (Fin 21) ℚ) = 0 := by
  decide +kernel
theorem minus_test :
    Minus.T5 * (Minus.T5 ^ 2 - (((12 : ℕ) : ℤ) : Matrix (Fin 20) (Fin 20) ℚ)) = 0 := by
  decide +kernel

theorem plus_piece (i : Fin 21) : aeval T5X (X ^ 2 - 4 : ℤ[X]) (plusPiece i) = 0 := by
  simp only [map_sub, map_pow, aeval_X, map_ofNat]
  exact acts_vanish (acts_sub (acts_pow T5X_plus 2) (acts_ofNat' _ 4)) plus_test i

theorem minus_piece (i : Fin 20) : aeval T5X (X * (X ^ 2 - 12) : ℤ[X]) (minusPiece i) = 0 := by
  simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat]
  exact acts_vanish (acts_mul T5X_minus (acts_sub (acts_pow T5X_minus 2) (acts_ofNat' _ 12)))
    minus_test i

/-- **`CuspTests192`, unconditional.** -/
theorem cuspTests192 : CuspTests192 := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wp_of_D7 hf)
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul]; erw [plus_piece i]; rw [smul_zero]
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_Wm_of_D7 hf)
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul]; erw [minus_piece i]; rw [smul_zero]

end

end Paper60.Lemma82.Cusp192

#print axioms Paper60.Lemma82.Cusp192.cuspTests192
