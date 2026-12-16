import CheckEightTrace120Eta
import Paper60.CharacterHeckeWork.ResidualTraceAssembly.Result

/-! # The trace test at level 120

At 7 the four copies from level 20 and the three from level 30
contribute 16 and 48 respectively. The eigenvalue 4 on the level-120
eta combination contributes at least another 16.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan
open SectionSeven.Residual CharacterHeckeWork CharacterHeckeWork.ResidualTraceAssembly
open CharacterHeckeWork.Hecke720 CharacterHeckeWork.Hecke1440
open CongruenceSubgroup IndependentWork.HeckeInclusion

theorem trace120 : ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ 120 ∧ StrictTraceDelta 120 ℓ := by
  have hp : Nat.Prime 7 := by decide
  have hc : Nat.Coprime 7 120 := by decide
  refine ⟨7, hp, by decide, strictTraceDelta_of_X0 hp ?_⟩
  intro _ _
  obtain ⟨f, hf, he⟩ := EightTrace120Eta.eigen
  have h₁ := card_le_finrank_eigen (show 20 ∣ 120 by decide) hp hc
    Hecke640.E20_ne_zero Hecke540.T7_E20_real
  have h₂ := card_le_finrank_eigen (show 30 ∣ 120 by decide) hp hc
    Hecke600.F30_ne_zero Hecke600.T7_F30_real
  have h₃ := card_le_finrank_eigen (dvd_refl 120) hp hc hf he
  rw [show (120 / 20 : ℕ).divisors.card = 4 by decide] at h₁
  rw [show (120 / 30 : ℕ).divisors.card = 3 by decide] at h₂
  rw [show (120 / 120 : ℕ).divisors.card = 1 by decide] at h₃
  have hb := (trace_sq_ge_sum_eigen hc {2, -4, 4}).1
  rw [Finset.sum_insert (by norm_num : (2 : ℝ) ∉ ({-4,4} : Finset ℝ)),
    Finset.sum_pair (by norm_num : (-4 : ℝ) ≠ 4)] at hb
  have h₁' : (4 : ℝ) ≤ Module.finrank ℂ (eigenW 120 7 ((2 : ℝ) : ℂ)) := by exact_mod_cast h₁
  have h₂' : (3 : ℝ) ≤ Module.finrank ℂ (eigenW 120 7 ((-4 : ℝ) : ℂ)) := by exact_mod_cast h₂
  have h₃' : (1 : ℝ) ≤ Module.finrank ℂ (eigenW 120 7 ((4 : ℝ) : ℂ)) := by exact_mod_cast h₃
  norm_num at hb ⊢
  linarith

#print axioms trace120
end Paper60.OggPort.Scan
