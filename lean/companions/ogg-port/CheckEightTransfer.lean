import CheckEightTransferEta
import CheckEightTransferNew
import CheckEightInert52
import CheckEightInert65
import CheckEightInert76
import CheckEightInert82
import CheckEightInertEta
import Paper60.SectionSeven.TraceTransfer

/-! # Additional strict trace tests in Section 8

At these levels the CM inequality is available separately. This permits
any good prime in the trace test. Five witnesses transfer by divisibility,
and the two estimates at 168 and 180 add old copies of two eigenforms
with distinct eigenvalues.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan
open Paper60.SectionSeven Paper60.CharacterHeckeWork
open Paper60.CharacterHeckeWork.ResidualTraceAssembly

private theorem trace168 : StrictTraceDelta 168 13 := by
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  have h := (Hecke504.gamma0_T13_sq_ge_of_42_14 168 (by decide) (by decide)).1
  rw [show (168 / 42 : ℕ).divisors.card = 3 by decide,
      show (168 / 14 : ℕ).divisors.card = 6 by decide] at h
  exact lt_of_lt_of_le (by norm_num) h

private theorem trace180 : StrictTraceDelta 180 7 := by
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  have h := Hecke600.gamma0_T7_sq_gt_of_30_20 180 (by decide)
  norm_num
  exact h

def eightTransfer : List ℕ :=
  [47, 55, 70, 77, 95, 104, 110, 115, 118, 119, 132, 135, 136, 140, 143,
   152, 154, 155, 156, 159, 164, 165, 168, 175, 176, 180, 188, 190, 195, 198]

theorem eightTransfer_witness {N : ℕ} (hm : N ∈ eightTransfer) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ N ∧ StrictTraceDelta N ℓ := by
  simp only [eightTransfer, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, by decide, Residual.Source47T2.strictTrace47⟩
  · exact Residual.TransferSource55T3.strictTrace55
  · exact Residual.TransferSource35T3.strictTrace70
  · exact Residual.TransferSource77T2.strictTrace77
  · exact Residual.TransferSource95T3.strictTrace95
  · exact ⟨3, by decide, by decide, strictTraceDelta_of_dvd
      (by decide : 52 ∣ 104) (by decide) Brandt.Eight52.strictTrace52⟩
  · exact Residual.TransferSource55T3.strictTrace110
  · exact ⟨3, by decide, by decide, Residual.Source23T3.strictTrace115⟩
  · exact ⟨3, by decide, by decide, Residual.Source59T3.strictTrace118⟩
  · exact ⟨3, by decide, by decide, Residual.Source119T3.strictTrace119⟩
  · exact ⟨7, by decide, by decide, Residual.Source33T7.strictTrace132⟩
  · exact Residual.TransferSource135T2.strictTrace135
  · exact Residual.TransferSource68T5.strictTrace136
  · exact Residual.TransferSource35T3.strictTrace140
  · exact Residual.TransferSource143T2.strictTrace143
  · exact ⟨3, by decide, by decide, strictTraceDelta_of_dvd
      (by decide : 76 ∣ 152) (by decide) Brandt.Eight76.strictTrace76⟩
  · exact Residual.TransferSource77T3.strictTrace154
  · exact Residual.TransferSource155T2.strictTrace155
  · exact ⟨5, by decide, by decide, Residual.Source78T5.strictTrace156⟩
  · exact Residual.Source159T5.strictTrace159
  · exact ⟨3, by decide, by decide, strictTraceDelta_of_dvd
      (by decide : 82 ∣ 164) (by decide) Brandt.Eight82.strictTrace82⟩
  · exact ⟨2, by decide, by decide, Residual.Source11T2.strictTrace165⟩
  · exact ⟨13, by decide, by decide, trace168⟩
  · exact ⟨2, by decide, by decide, Residual.Source35T2.strictTrace175⟩
  · exact Residual.TransferSource88T3.strictTrace176
  · exact ⟨7, by decide, by decide, trace180⟩
  · exact ⟨5, by decide, by decide, strictTraceDelta_of_dvd
      (by decide : 94 ∣ 188) (by decide) Residual.Source47T5.strictTrace94⟩
  · exact Residual.TransferSource95T3.strictTrace190
  · exact ⟨2, by decide, by decide, strictTraceDelta_of_dvd
      (by decide : 65 ∣ 195) (by decide) Brandt.Eight65.strictTrace65⟩
  · exact Residual.TransferSource33T7.strictTrace198

#print axioms eightTransfer_witness

end Paper60.OggPort.Scan
