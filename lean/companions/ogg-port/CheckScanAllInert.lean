import CheckScanInert
import CheckScanPower
import Paper60.CharacterHeckeWork.Hecke567.Result

/-! # A common inert prime for all diamond characters

If every possible CM field is inert at the same prime, Proposition 4.1(b)
works simultaneously for all signed subgroups. The level-81 plane for
T₂ and the level-128 eigenvectors for T₇ supply the strict inequalities.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Disc69
open Paper60.CharacterHeckeWork.ResidualTraceAssembly

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "ℚbar" => AlgebraicClosure ℚ

def allInert (n ℓ : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  facB n fs = true ∧ ∀ D ∈ discGen n fs, kroneckerSym (-(D : ℤ)) ℓ = -1

instance (n ℓ : ℕ) (fs : List (ℕ × ℕ)) : Decidable (allInert n ℓ fs) := by
  unfold allInert
  infer_instance

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

include hg in
theorem cm_norm_zero_all (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {fs : List (ℕ × ℕ)} (ht : allInert N ℓ fs) : classicalCMNorm Δ ℓ = 0 := by
  have hf := facB_sound ht.1
  unfold classicalCMNorm
  apply Finset.sum_eq_zero
  intro v _
  obtain ⟨χ, hind, D, hd, hcm⟩ := v.property
  have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  have hv : v.val ∈ cmIndexBy N χ.val D := ⟨hind, hcm⟩
  have hdiv := dvd_of_mem_cmIndexBy Ribet.count (he _ hs) hd hv
  have hmem := (disc_mem hf D).mp ⟨Nat.mem_divisors.mpr ⟨hdiv, NeZero.ne N⟩, hd⟩
  have hm : ¬ ℓ ∣ (v.val.1.val.1 : ℕ) :=
    fun h => hg (h.trans (dvd_of_mul_left_dvd v.val.1.property))
  have hz : qCoeff v.val.2.toCuspForm ℓ = 0 := hcm ℓ Fact.out hm (ht.2 D hmem)
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]

include hg in
theorem modular_of_all_inert (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {fs : List (ℕ × ℕ)} (ht : allInert N ℓ fs)
    (htr : StrictTraceDelta N ℓ) (ι : ℚbar →ₐ[ℚ] ℂ) :
    ∀ a : xHFunctionFieldBar N Δ ≃ₐ[ℚbar] xHFunctionFieldBar N Δ,
      IsFourierModular N Δ ι a := by
  have h := (htr ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg) Δ).1
  apply modular_of_norm_difference Δ ℓ hg ι hs
  rw [← classicalNorms_sum Δ ℓ hg, cm_norm_zero_all Δ ℓ hg hs ht, add_zero] at h
  rwa [cm_norm_zero_all Δ ℓ hg hs ht, sub_zero]

theorem strictTraceDelta_243_2 : StrictTraceDelta 243 2 := by
  apply strictTraceDelta_of_X0 Nat.prime_two
  intro _ _
  have h := CharacterHeckeWork.Hecke567.gamma0_T2_sq_gt_of_81 243
    (by decide) (by decide) (by decide +kernel)
  norm_num
  exact h

theorem allInert243 : allInert 243 2 [(3,5)] := by decide +kernel
theorem allInert256 : allInert 256 7 [(2,8)] := by decide +kernel
theorem allInert512 : allInert 512 7 [(2,9)] := by decide +kernel
theorem allInert1024 : allInert 1024 7 [(2,10)] := by decide +kernel

#print axioms cm_norm_zero_all
#print axioms modular_of_all_inert
#print axioms strictTraceDelta_243_2
#print axioms allInert243
#print axioms allInert256
#print axioms allInert512
#print axioms allInert1024

end
end Paper60.OggPort.Scan
