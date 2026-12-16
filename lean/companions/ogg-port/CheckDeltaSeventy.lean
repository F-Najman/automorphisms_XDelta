import CheckDeltaSeventy54T23
import CheckDeltaSeventy128T23
import CheckScanInertTransfer

/-! # The common inert prime 23 at levels 384 and 648

At 384 the nine old copies from 24 and 48 give exactly 576. Two
copies from 128 add 32. At 648 the levels 24 and 72 contribute 448
and six maps from level 54 contribute a further 216.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open Paper60.CharacterHeckeWork.Hecke720
open Paper60.CharacterHeckeWork.Hecke1440
open CongruenceSubgroup IndependentWork.HeckeInclusion

private theorem trace23_three {M L N : ℕ} [NeZero M] [NeZero L] [NeZero N]
    (h24 : 24 ∣ N) (hm : M ∣ N) (hl : L ∣ N) (hc : Nat.Coprime 23 N)
    (h₁ : ∃ f : SH (Gamma0 M), f ≠ 0 ∧ heckeGamma0 M 23 f = ((8 : ℝ) : ℂ) • f)
    {a : ℝ} (h₂ : ∃ f : SH (Gamma0 L), f ≠ 0 ∧ heckeGamma0 L 23 f = (a : ℂ) • f)
    (ha : a ∉ ({-8, 8} : Finset ℝ))
    (h : 576 < 64 * ((N / 24).divisors.card : ℝ) +
      64 * ((N / M).divisors.card : ℝ) + a ^ 2 * ((N / L).divisors.card : ℝ)) :
    StrictTraceDelta N 23 := by
  obtain ⟨f, hf, he⟩ := Inert24T23.eigen
  obtain ⟨g, hg, he'⟩ := h₁
  obtain ⟨u, hu, he''⟩ := h₂
  have hp : Nat.Prime 23 := by decide
  have r₁ : ((N / 24).divisors.card : ℝ) ≤ Module.finrank ℂ (eigenW N 23 ((-8 : ℝ) : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen h24 hp hc hf he
  have r₂ : ((N / M).divisors.card : ℝ) ≤ Module.finrank ℂ (eigenW N 23 ((8 : ℝ) : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen hm hp hc hg he'
  have r₃ : ((N / L).divisors.card : ℝ) ≤ Module.finrank ℂ (eigenW N 23 (a : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen hl hp hc hu he''
  have hb := (trace_sq_ge_sum_eigen hc {a, -8, 8}).1
  rw [Finset.sum_insert ha, Finset.sum_pair (by norm_num : (-8 : ℝ) ≠ 8)] at hb
  apply strictTraceDelta_of_X0 hp
  intro _ _
  norm_num at hb ⊢
  linarith [mul_le_mul_of_nonneg_left r₃ (sq_nonneg a)]

theorem strictTrace384T23 : StrictTraceDelta 384 23 := by
  apply trace23_three (by decide) (by decide) (by decide) (by decide)
    Inert48T23.eigen DeltaSeventy128T23.eigen (by norm_num)
  rw [show (384 / 24 : ℕ).divisors.card = 5 by decide,
      show (384 / 48 : ℕ).divisors.card = 4 by decide,
      show (384 / 128 : ℕ).divisors.card = 2 by decide]
  norm_num

theorem strictTrace648T23 : StrictTraceDelta 648 23 := by
  apply trace23_three (by decide) (by decide) (by decide) (by decide)
    Inert72T23.eigen DeltaSeventy54T23.eigen (by norm_num)
  rw [show (648 / 24 : ℕ).divisors.card = 4 by decide,
      show (648 / 72 : ℕ).divisors.card = 3 by decide,
      show (648 / 54 : ℕ).divisors.card = 6 by decide]
  norm_num

theorem allInert384 : allInert 384 23 [(2,7),(3,1)] := by decide +kernel
theorem allInert648 : allInert 648 23 [(2,3),(3,4)] := by decide +kernel

#print axioms strictTrace384T23
#print axioms strictTrace648T23
#print axioms allInert384
#print axioms allInert648

end Paper60.OggPort.Scan
