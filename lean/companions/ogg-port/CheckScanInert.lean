import CheckPositiveCriterion
import CheckScanTotal
import CheckScanTrivialHalf
import Paper60.SectionSeven.TraceTransfer

/-! # The norm-difference test at primes inert in every possible CM field

At trivial character the contribution of a field can first be excluded
by the conductor count. For each remaining field only inertness of ℓ
is needed. No upper bound on the whole CM dimension is required.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical
open Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Disc69 Paper60.FullScanWork.Check69
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open Trivial

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "H₀" => (⊤ : Subgroup (ZMod N)ˣ)

def inertTest (n ℓ : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  n ≤ 10^7 ∧ facB n fs = true ∧
  ∀ D ∈ discGen n fs, adjusted fs D ≤ 0 ∨ kroneckerSym (-(D : ℤ)) ℓ = -1

instance (n ℓ : ℕ) (fs : List (ℕ × ℕ)) : Decidable (inertTest n ℓ fs) := by
  unfold inertTest
  infer_instance

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

include hg in
theorem cm_norm_zero {fs : List (ℕ × ℕ)} (ht : inertTest N ℓ fs) :
    classicalCMNorm H₀ ℓ = 0 := by
  obtain ⟨hn, hF, hs⟩ := ht
  have hf := facB_sound hF
  unfold classicalCMNorm
  apply Finset.sum_eq_zero
  intro v _
  obtain ⟨χ, hχ⟩ := v.property
  have hχ' := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ H₀ χ.val).mp χ.property
  rw [show χ.val = 1 from MonoidHom.ext fun d => hχ' d (Subgroup.mem_top d)] at hχ
  obtain ⟨hind, D, hd, hcm⟩ := hχ
  have hv : v.val ∈ cmIndexBy N 1 D := ⟨hind, hcm⟩
  have hdiv := dvd_of_mem_cmIndexBy Ribet.count (MonoidHom.one_apply _) hd hv
  have hmem := (disc_mem hf D).mp ⟨Nat.mem_divisors.mpr ⟨hdiv, NeZero.ne N⟩, hd⟩
  rcases hs D hmem with he | hi
  · have hb := adjusted_bound hn hf (mem_discSet.mpr ⟨⟨hdiv, NeZero.ne N⟩, hd⟩)
    rw [cmSubspaceBy, finrank_span_lrForm_image] at hb
    have hc : 0 < Nat.card (cmIndexBy N 1 D) :=
      Nat.card_pos_iff.mpr ⟨⟨v.val, hv⟩, inferInstance⟩
    omega
  · have hm : ¬ ℓ ∣ (v.val.1.val.1 : ℕ) :=
      fun h => hg (h.trans (dvd_of_mul_left_dvd v.val.1.property))
    have hz : qCoeff v.val.2.toCuspForm ℓ = 0 := hcm ℓ Fact.out hm hi
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]

include hg in
theorem modular_of_inert_strictTrace {fs : List (ℕ × ℕ)} (ht : inertTest N ℓ fs)
    (htr : StrictTraceDelta N ℓ) (ι : ℚbar →ₐ[ℚ] ℂ) :
    ∀ a : xHFunctionFieldBar N H₀ ≃ₐ[ℚbar] xHFunctionFieldBar N H₀,
      IsFourierModular N H₀ ι a := by
  have hs := (htr ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg) H₀).1
  apply modular_of_norm_difference H₀ ℓ hg ι (Subgroup.mem_top _)
  rw [← classicalNorms_sum H₀ ℓ hg, cm_norm_zero ℓ hg ht, add_zero] at hs
  rwa [cm_norm_zero ℓ hg ht, sub_zero]

set_option maxHeartbeats 3200000 in
theorem inert216 : inertTest 216 5 [(2,3),(3,3)] := by decide +kernel
set_option maxHeartbeats 3200000 in
theorem inert432 : inertTest 432 5 [(2,4),(3,3)] := by decide +kernel
set_option maxHeartbeats 3200000 in
theorem inert256 : inertTest 256 7 [(2,8)] := by decide +kernel
set_option maxHeartbeats 3200000 in
theorem inert512 : inertTest 512 7 [(2,9)] := by decide +kernel
set_option maxHeartbeats 3200000 in
theorem inert288 : inertTest 288 11 [(2,5),(3,2)] := by decide +kernel

#print axioms cm_norm_zero
#print axioms modular_of_inert_strictTrace
#print axioms inert216
#print axioms inert432
#print axioms inert256
#print axioms inert512
#print axioms inert288

end
end Paper60.OggPort.Scan
