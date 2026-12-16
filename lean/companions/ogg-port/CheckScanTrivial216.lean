import CheckScanTrivialNew
import CheckScanTrivialNine

/-! # The CM dimension at level 216

The primitive weight-two space at level 108 has dimension one. In addition
to removing level nine, use that dimension to cap its contribution at
level 216, where it occurs twice.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Paper60.OggPort.Trivial
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.IdealCharacters
open CharacterHeckeWork CongruenceSubgroup FullScanWork TauCeti
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69
noncomputable section

private theorem cm108 : cmCount 216 1 3 108 ≤ 1 := by
  let m : ℕ+ := 108
  let M : {M : ℕ+ // (M : ℕ) ∣ 216} := ⟨m, by decide +kernel⟩
  have hn : Nat.card {g : HeckeRing.GL2.Newform m 2 // g.χ = 1} = 1 :=
    (newCount_eq m).trans newCount108
  change cmCount 216 1 3 M.val ≤ 1
  rw [cmCount_eq, ← hn]
  exact Nat.card_le_card_of_injective
    (fun g => ⟨g.val, (trivial_iff g.val M.property).mp g.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun y : {g : HeckeRing.GL2.Newform m 2 // g.χ = 1} => y.val) h))

private theorem sum108 : idealSum 216 3 1 108 = 4 := by
  have hc : condExp 216 3 1 = (3 : ℕ).factorization := by
    funext p
    simp [condExp, conductor_epsChar CMScore504.fund_three (show 3 ∣ 216 by decide)]
  rw [idealSum,hc]
  decide +kernel

theorem three_at_216 : Module.finrank ℂ (cmSubspaceBy 216 1 3) ≤ 10 := by
  classical
  have h3 : 3 ∣ 216 := by decide
  let L := {M : ℕ+ // (M : ℕ) ∣ 216}
  let j : L := ⟨9, by decide⟩
  let k : L := ⟨108, by decide⟩
  have hj : j ∈ (Finset.univ : Finset L) := Finset.mem_univ _
  have hk : k ∈ (Finset.univ : Finset L).erase j := by
    exact Finset.mem_erase.mpr ⟨by decide +kernel, Finset.mem_univ _⟩
  have hu (M : L) := twice_cmCount (Or.inl rfl) CMScore504.fund_three h3 M
  have hn : classNum 3 = 1 := CMScore504.classNum_three
  have hij : idealSum 216 3 1 j.val = 1 := by
    have hc : condExp 216 3 1 = (3 : ℕ).factorization := by
      funext p
      simp [condExp, conductor_epsChar CMScore504.fund_three h3]
    change idealSum 216 3 1 9 = 1
    rw [idealSum, hc]
    decide +kernel
  have hik : idealSum 216 3 1 k.val = 4 := sum108
  have hj0 := hu j
  rw [hn, hij] at hj0
  have hk1 : cmCount 216 1 3 k.val ≤ 1 := cm108
  have hf : FacOK 216 [(2,3), (3,3)] := facB_sound (by decide +kernel)
  have he := term_eq (by decide : 216 ≤ 10^7) hf
    (show 3 ∈ discSet 216 from mem_discSet.mpr ⟨⟨h3, by decide⟩, CMScore504.fund_three⟩)
  rw [show term [(2,3), (3,3)] 3 = 32 by decide +kernel] at he
  suffices 2 * (Module.finrank ℂ (cmSubspaceBy 216 1 3) : ℤ) + 12 ≤
      classNum 3 * ∏ p ∈ Nat.primeFactors 216, EFactor 216 3 1 p by omega
  rw [natCast_finrank_cmSubspaceBy, ← sum_card_divisors_mul_idealSum h3 1,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj,
    ← Finset.sum_erase_add _ _ hk, ← Finset.sum_erase_add _ _ hk,
    add_assoc, add_assoc, add_assoc]
  apply add_le_add
  · refine Finset.sum_le_sum fun M _ => ?_
    rw [mul_left_comm, mul_left_comm (classNum 3 : ℤ)]
    exact mul_le_mul_of_nonneg_left (hu M) (by positivity)
  · rw [hn, hij, hik, show (216 / (j.val : ℕ)).divisors.card = 8 by decide +kernel,
      show (216 / (k.val : ℕ)).divisors.card = 2 by decide +kernel]
    omega

theorem cm_at_216 : Module.finrank ℂ (cmSubspace 216 1) ≤ 10 := by
  have hf : FacOK 216 [(2,3), (3,3)] := facB_sound (by decide +kernel)
  let w (D : ℕ) : ℤ := if D = 3 then 10 else adjusted [(2,3), (3,3)] D
  have hw (D : ℕ) (hD : D ∈ discSet 216) :
      (Module.finrank ℂ (cmSubspaceBy 216 1 D) : ℤ) ≤ w D := by
    unfold w
    split
    · subst D
      exact_mod_cast three_at_216
    · exact adjusted_bound (by decide) hf hD
  have hl := by_sum_bound w hf (by decide +kernel) hw
  rw [show ((discGen 216 [(2,3), (3,3)]).map w).sum = 10 by decide +kernel] at hl
  omega

end
end Paper60.OggPort.Trivial
namespace Paper60.OggPort
open CMBridgeWork.DimensionBridge CongruenceSubgroup

theorem cm_trivial_216 :
    2 * Module.finrank ℂ (cmSubspace 216 1) + 1 < Analytic.genus (Gamma0 216) := by
  have hg := FullScanWork.Genus69.twelve_genus 216
  rw [show FullScanSpec.threshold12 216 = 288 by decide +kernel] at hg
  have := Trivial.cm_at_216
  omega

#print axioms cm_trivial_216
end Paper60.OggPort
