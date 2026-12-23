import CheckScanTrivialNew
import CheckScanTrivialNine
import Paper60.FullScanWork.Small69
import Paper60.SectionEight.PointCount

/-! # The trivial character in the small-level scan

The level-nine term vanishes after imposing the unit condition at −3.
At 108, one also has a stronger bound on the number of primitive forms
from the dimension of the entire new space. The table counts old copies.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.IdealCharacters
open CharacterHeckeWork FullScanWork TauCeti
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Verdict69
open Trivial

private theorem primitive_108 : cmCount 108 1 3 108 ≤ 1 := by
  let m : ℕ+ := 108
  let M : {M : ℕ+ // (M : ℕ) ∣ 108} := ⟨m, dvd_refl _⟩
  have hn : Nat.card {g : HeckeRing.GL2.Newform m 2 // g.χ = 1} = 1 :=
    (newCount_eq m).trans newCount108
  change cmCount 108 1 3 M.val ≤ 1
  rw [cmCount_eq, ← hn]
  exact Nat.card_le_card_of_injective
    (fun g => ⟨g.val, (trivial_iff g.val M.property).mp g.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun y : {g : HeckeRing.GL2.Newform m 2 // g.χ = 1} => y.val) h))

private theorem three_108 : Module.finrank ℂ (cmSubspaceBy 108 1 3) ≤ 6 := by
  classical
  have h3 : 3 ∣ 108 := by decide
  let L := {M : ℕ+ // (M : ℕ) ∣ 108}
  let j : L := ⟨9, by decide⟩
  let k : L := ⟨108, by decide⟩
  have hj : j ∈ (Finset.univ : Finset L) := Finset.mem_univ _
  have hk : k ∈ (Finset.univ : Finset L).erase j := by
    exact Finset.mem_erase.mpr ⟨by decide +kernel, Finset.mem_univ _⟩
  have hu (M : L) := Trivial.twice_cmCount (Or.inl rfl) CMScore504.fund_three h3 M
  have hn : classNum 3 = 1 := CMScore504.classNum_three
  have hc : condExp 108 3 1 = (3 : ℕ).factorization := by
    funext p
    simp [condExp, conductor_epsChar CMScore504.fund_three h3]
  have hij : idealSum 108 3 1 j.val = 1 := by
    change idealSum 108 3 1 9 = 1
    rw [idealSum, hc]
    decide +kernel
  have hik : idealSum 108 3 1 k.val = 4 := by
    change idealSum 108 3 1 108 = 4
    rw [idealSum, hc]
    decide +kernel
  have hj0 := hu j
  rw [hn, hij] at hj0
  have hk1 : cmCount 108 1 3 k.val ≤ 1 := primitive_108
  have hf : FacOK 108 [(2,2), (3,3)] := facB_sound (by decide +kernel)
  have he := term_eq (by decide : 108 ≤ 10^7) hf
    (show 3 ∈ discSet 108 from mem_discSet.mpr ⟨⟨h3, by decide⟩, CMScore504.fund_three⟩)
  rw [show term [(2,2), (3,3)] 3 = 20 by decide +kernel] at he
  suffices 2 * (Module.finrank ℂ (cmSubspaceBy 108 1 3) : ℤ) + 8 ≤
      classNum 3 * ∏ p ∈ Nat.primeFactors 108, EFactor 108 3 1 p by omega
  rw [natCast_finrank_cmSubspaceBy, ← sum_card_divisors_mul_idealSum h3 1,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj,
    ← Finset.sum_erase_add _ _ hk, ← Finset.sum_erase_add _ _ hk,
    add_assoc, add_assoc, add_assoc]
  apply add_le_add
  · refine Finset.sum_le_sum fun M _ => ?_
    rw [mul_left_comm, mul_left_comm (classNum 3 : ℤ)]
    exact mul_le_mul_of_nonneg_left (hu M) (by positivity)
  · rw [hn, hij, hik, show (108 / (j.val : ℕ)).divisors.card = 6 by decide +kernel,
      show (108 / (k.val : ℕ)).divisors.card = 1 by decide +kernel]
    omega

private def weight (n : ℕ) (fs : List (ℕ × ℕ)) (D : ℕ) : ℤ :=
  if n = 108 ∧ D = 3 then 6
  else if 9 ∣ n then corrected n fs D
  else adjusted fs D

private theorem weight_bound {n D : ℕ} [NeZero n] {fs : List (ℕ × ℕ)}
    (hn : n ≤ 10^7) (hf : FacOK n fs) (hD : D ∈ discSet n) :
    (Module.finrank ℂ (cmSubspaceBy n 1 D) : ℤ) ≤ weight n fs D := by
  unfold weight
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact_mod_cast three_108
  split
  · rename_i h9
    unfold corrected
    split
    · subst D
      have hh := twice_three h9
      rw [term_eq hn hf hD] at hh
      omega
    · exact adjusted_bound hn hf hD
  · exact adjusted_bound hn hf hD

/-- Trivial-character CM bounds for the flagged small levels with
at least one subgroup passing the point-count test. -/
def pointTrivial : List (ℕ × ℕ) :=
  [(33,0), (39,0), (40,0), (45,0), (49,1), (52,0), (54,2), (55,0),
   (56,0), (57,0), (63,0), (64,3), (66,0), (69,0), (72,2), (75,0),
   (80,0), (81,2), (84,0), (92,0), (96,2), (99,0), (100,0), (108,6),
   (112,0), (117,0), (120,0), (126,0), (128,5), (132,0), (135,2), (138,0),
   (141,0), (144,4), (147,2), (150,0), (160,2), (162,4), (168,0), (171,0),
   (175,0), (180,2), (184,0), (189,2), (192,6), (196,3), (200,0)]

theorem eightTrivial_levels :
    pointTrivial.map Prod.fst = Small69.smallFails.filter
      (fun n => 13 ≤ n && 0 < SectionEight.passingTable.getD (n - 13) 0) := by
  decide +kernel

/-- Also include the small levels where the point-count test gives no rows.
Their character bounds can be used with a separate trace proof. -/
def eightTrivial : List (ℕ × ℕ) :=
  pointTrivial ++ [(13,0), (16,0), (17,0), (18,0), (19,0), (20,0), (21,0), (24,0),
    (25,0), (27,1), (28,0), (32,1), (36,1), (42,0), (48,0), (60,0)]

private def checkTrivial (e : ℕ × ℕ) : Bool :=
  let n := e.1
  let fs := factorL n
  decide (n ≤ 10^7 ∧ facB n fs = true ∧ (discGen n fs).Nodup ∧
    ((discGen n fs).map (weight n fs)).sum ≤ (e.2 : ℤ))

private theorem trivial_verified : eightTrivial.all checkTrivial = true := by
  decide +kernel

theorem cm_eightTrivial {N b : ℕ} [NeZero N] (hm : (N,b) ∈ eightTrivial) :
    Module.finrank ℂ (cmSubspace N 1) ≤ b := by
  have hv := List.all_eq_true.mp trivial_verified _ hm
  simp only [checkTrivial, decide_eq_true_eq] at hv
  obtain ⟨hn,hf,hnd,hb⟩ := hv
  have h := facB_sound hf
  have hu := by_sum_bound _ h hnd (fun _ => weight_bound hn h)
  exact_mod_cast hu.trans hb

#print axioms eightTrivial_levels
#print axioms cm_eightTrivial
end Paper60.OggPort.Scan
