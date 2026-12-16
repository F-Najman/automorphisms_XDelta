import CheckScanInert15T11
import CheckScanInert54T11
import CheckScanInert81T11
import CheckScanAllInert

/-! # The common inert prime 11 at levels 540, 900 and 972 -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace Paper60.OggPort.Scan
open Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open Paper60.CharacterHeckeWork.Hecke720
open Paper60.CharacterHeckeWork.Hecke1440
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open CongruenceSubgroup IndependentWork.HeckeInclusion

theorem strictTrace540T11 : StrictTraceDelta 540 11 := by
  obtain ⟨f, hf, he⟩ := Inert15T11.eigen
  obtain ⟨g, hg, he'⟩ := Inert54T11.eigen
  have hb := (trace_sq_ge_of_two_eigen (show 15 ∣ 540 by decide) (by decide)
    (by decide : Nat.Prime 11) (by decide) hf hg he he' (by norm_num)).1
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  rw [show (540 / 15 : ℕ).divisors.card = 9 by decide,
      show (540 / 54 : ℕ).divisors.card = 4 by decide] at hb
  norm_num at hb ⊢
  linarith

theorem strictTrace900T11 : StrictTraceDelta 900 11 := by
  obtain ⟨f, hf, he⟩ := Inert15T11.eigen
  have hb := (trace_sq_ge_of_eigen (show 15 ∣ 900 by decide)
    (by decide : Nat.Prime 11) (by decide) hf he).1
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  rw [show (900 / 15 : ℕ).divisors.card = 12 by decide] at hb
  norm_num at hb ⊢
  linarith

/-- At 972 the level-81 plane alone gives equality with the threshold.
The eigenvalue 3 at level 54 supplies the strict improvement. -/
theorem strictTrace972T11 : StrictTraceDelta 972 11 := by
  obtain ⟨F, G, hF, hG, hn, hz⟩ := Inert81T11.plane
  obtain ⟨g, hg, he⟩ := Inert54T11.eigen
  have hp : Nat.Prime 11 := by decide
  have hc : Nat.Coprime 11 972 := by decide
  have h81 : 81 ∣ 972 := by decide
  obtain ⟨h₁, h₂⟩ := CharacterHeckeWork.Hecke567.plane_eigen (c := 12) (by norm_num) hF hG
  have hn₁ : ∀ s : ℂ, F + s • G ≠ 0 := by
    intro s h
    have hm := congrArg (coeffLin 81 1) h
    rw [map_add, map_smul, map_zero, hz, smul_zero, add_zero] at hm
    exact hn hm
  have hn₂ : F - ((Real.sqrt 12 : ℝ) : ℂ) • G ≠ 0 := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hn₁ _
  have hsq : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hpos : 3 < Real.sqrt 12 := by nlinarith [Real.sqrt_nonneg (12 : ℝ)]
  have hneq : Real.sqrt 12 ≠ -Real.sqrt 12 := by linarith
  have he3 : (3 : ℝ) ∉ ({Real.sqrt 12, -Real.sqrt 12} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> linarith
  have c₁ := card_le_finrank_eigen h81 hp hc (hn₁ _) h₁
  have c₂ := card_le_finrank_eigen h81 hp hc hn₂ h₂
  have c₃ := card_le_finrank_eigen (show 54 ∣ 972 by decide) hp hc hg he
  rw [show (972 / 81 : ℕ).divisors.card = 6 by decide] at c₁ c₂
  rw [show (972 / 54 : ℕ).divisors.card = 6 by decide] at c₃
  have r₁ : (6 : ℝ) ≤ Module.finrank ℂ (eigenW 972 11 ((Real.sqrt 12 : ℝ) : ℂ)) := by
    exact_mod_cast c₁
  have r₂ : (6 : ℝ) ≤ Module.finrank ℂ (eigenW 972 11 ((-Real.sqrt 12 : ℝ) : ℂ)) := by
    exact_mod_cast c₂
  have r₃ : (6 : ℝ) ≤ Module.finrank ℂ (eigenW 972 11 ((3 : ℝ) : ℂ)) := by
    exact_mod_cast c₃
  have hb := (trace_sq_ge_sum_eigen hc {3, Real.sqrt 12, -Real.sqrt 12}).1
  rw [Finset.sum_insert he3, Finset.sum_pair hneq, neg_sq, hsq] at hb
  apply strictTraceDelta_of_X0 hp
  intro _ _
  norm_num at hb ⊢
  linarith

#print axioms strictTrace540T11
#print axioms strictTrace900T11
#print axioms strictTrace972T11

end Paper60.OggPort.Scan
