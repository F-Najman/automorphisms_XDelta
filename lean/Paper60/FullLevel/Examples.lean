import Paper60.FullLevel.Transport
import Paper60.AutomorphismLiftingWork.Level49
import Paper60.AutomorphismLiftingWork.Level50
import NormalizerDelta.Table2

/-! The two changes of level in the remark on the Klein and Bring curves.
The statements use the compact analytic quotients, with the subgroups
from Table 1, and include the normalizer noncontainment from Table 2. -/

namespace Paper60.FullLevel

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint Manifold ContDiff UpperHalfPlane Pointwise

noncomputable section

theorem delta49 : L49.D49 = squareDelta 7 := by
  ext u
  rw [squareDelta, NormalizerLean.mem_deltaPm]
  let r := ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7)
  have fwd : ∀ a : ZMod 49, a ^ 14 = 1 → r a = 1 ∨ r a = -1 := by decide +kernel
  have bwd : ∀ a : ZMod 49, r a = 1 ∨ r a = -1 → a ^ 7 = 1 ∨ (-a) ^ 7 = 1 := by
    decide +kernel
  constructor
  · intro hu
    apply fwd
    simpa using congrArg (fun x : (ZMod 49)ˣ => (x : ZMod 49)) (L49.pow14_of_mem_D49 hu)
  · intro hu
    rcases bwd u hu with h | h
    · exact L49.mem_D49_of_pow_seven h
    · have h' : -u ∈ L49.D49 := L49.mem_D49_of_pow_seven h
      simpa using L49.D49.mul_mem L49.neg_one_mem_D49 h'

/-- The two congruence conditions modulo 10 and 5 coincide on units at level 50. -/
theorem delta50_mod10 : L50.D50 = NormalizerLean.deltaPm 50 10 (by decide) := by
  ext u
  rw [NormalizerLean.mem_deltaPm]
  have h : ∀ a : ZMod 50, a ^ 10 = 1 ↔
      ZMod.castHom (by decide : 10 ∣ 50) (ZMod 10) a = 1 ∨
      ZMod.castHom (by decide : 10 ∣ 50) (ZMod 10) a = -1 := by decide +kernel
  rw [← h]
  refine ⟨fun hu => ?_, L50.mem_D50_of_pow_ten⟩
  simpa using congrArg (fun x : (ZMod 50)ˣ => (x : ZMod 50)) (L50.pow10_of_mem_D50 hu)

theorem delta50 : L50.D50 = NormalizerLean.deltaPm 50 5 (by decide) := by
  ext u
  rw [NormalizerLean.mem_deltaPm]
  have h : ∀ a b : ZMod 50, a * b = 1 → (a ^ 10 = 1 ↔
      ZMod.castHom (by decide : 5 ∣ 50) (ZMod 5) a = 1 ∨
      ZMod.castHom (by decide : 5 ∣ 50) (ZMod 5) a = -1) := by
    decide +kernel
  rw [← h u u.inv u.val_inv]
  refine ⟨fun hu => ?_, L50.mem_D50_of_pow_ten⟩
  simpa using congrArg (fun x : (ZMod 50)ˣ => (x : ZMod 50)) (L50.pow10_of_mem_D50 hu)

theorem gamma1_two : Gamma1 2 = Gamma0 2 := by
  refine le_antisymm (Gamma1_le_Gamma0 _) ?_
  intro g hg
  have hc := Gamma0_mem.mp hg
  have hd : (g 0 0 : ZMod 2) * (g 1 1 : ZMod 2) = 1 := by
    have hh := congrArg (Int.cast : ℤ → ZMod 2) g.property
    rw [Matrix.det_fin_two] at hh
    push_cast at hh
    rw [hc, mul_zero, sub_zero] at hh
    exact hh
  have h : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide
  exact (Gamma1_mem _ _).mpr ⟨(h _ _ hd).1, (h _ _ hd).2, hc⟩

theorem mixed_five : Gamma 5 ⊓ Gamma1 10 = Gamma 5 ⊓ Gamma0 2 := by
  rw [show Gamma1 10 = Gamma1 5 ⊓ Gamma1 2 from Gamma1_lcm_eq_inf 5 2, ← inf_assoc,
    inf_eq_left.mpr (Gamma_le_Gamma1 5), gamma1_two]

/-- Row 25 is the compact principal curve X(7). -/
def iso49 : Iso L49.H (Gamma 7) := by
  unfold L49.H
  rw [delta49]
  exact squareIso 7

/-- Row 26 is the compact quotient by Γ(5) ∩ Γ₀(2). -/
def iso50 : Iso L50.H (Gamma 5 ⊓ Gamma0 2) := by
  unfold L50.H
  rw [delta50_mod10, ← mixed_five]
  exact mixedIso (N := 50) (M := 5) (by decide) (by decide)

theorem table2_delta49 : L49.D49 = (NormalizerLean.Table2.entries 0).subgroup := by
  let u := ZMod.unitOfCoprime 1 (by decide : Nat.Coprime 1 49)
  have hu : u = 1 := by decide +revert
  let D : Subgroup (ZMod 49)ˣ := (NormalizerLean.Table2.entries 0).subgroup
  change D ⊔ Subgroup.zpowers u = D
  rw [hu, Subgroup.zpowers_one_eq_bot, sup_bot_eq]

theorem table2_delta50 : L50.D50 = (NormalizerLean.Table2.entries 1).subgroup := by
  let u := ZMod.unitOfCoprime 1 (by decide : Nat.Coprime 1 50)
  have hu : u = 1 := by decide +revert
  let D : Subgroup (ZMod 50)ˣ := (NormalizerLean.Table2.entries 1).subgroup
  change D ⊔ Subgroup.zpowers u = D
  rw [hu, Subgroup.zpowers_one_eq_bot, sup_bot_eq]

/-- The analytic statements in the remark, including the two strict
failures of normalizer containment. -/
theorem level49 :
    Nonempty (Iso L49.H (Gamma 7)) ∧ Analytic.genus L49.H = 3 ∧
    Nat.card (Analytic.Aut L49.H) = 168 ∧
    (∀ a : Analytic.Aut L49.H, Analytic.IsModular a) ∧
    ¬ NormalizerLean.NormG (gammaDeltaReal 49 L49.D49) ≤ NormalizerLean.Norm0 49 := by
  refine ⟨⟨iso49⟩, L49.genus_H, table1_row25_genus_full_aut.2.1, table1_row25_genus_full_aut.2.2, ?_⟩
  rw [gammaDeltaReal_eq_normalizerLean, table2_delta49]
  exact (NormalizerLean.Table2.indices 0).2.2

theorem level50 :
    Nonempty (Iso L50.H (Gamma 5 ⊓ Gamma0 2)) ∧ Analytic.genus L50.H = 4 ∧
    Nat.card (Analytic.Aut L50.H) = 120 ∧
    (∀ a : Analytic.Aut L50.H, Analytic.IsModular a) ∧
    ¬ NormalizerLean.NormG (gammaDeltaReal 50 L50.D50) ≤ NormalizerLean.Norm0 50 := by
  refine ⟨⟨iso50⟩, L50.genus_H, L50.card_aut, table1_row26_genus_full_aut.2.2, ?_⟩
  rw [gammaDeltaReal_eq_normalizerLean, table2_delta50]
  exact (NormalizerLean.Table2.indices 1).2.2

end
end Paper60.FullLevel
