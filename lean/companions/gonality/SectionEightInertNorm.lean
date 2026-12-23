import SectionEightInertTransfer
import SectionEightInert72IResult

/-! # The norm difference at the common inert prime 23 -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Inert
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.GenusEnumeration ModularFormClass TauCeti
open FullScanWork FullScanWork.Fac69 FullScanWork.Disc69
open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped Classical

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local notation "H144" => maskSub _ valid144
local notation "H72" => maskSub _ valid72

/-- All four possible discriminants are inert at 23. -/
theorem cm_zero (H : Subgroup (ZMod 144)ˣ) (hs : (-1 : (ZMod 144)ˣ) ∈ H) : classicalCMNorm H 23 = 0 := by
  have hf : FacOK 144 [(2,4),(3,2)] := facB_sound (by decide +kernel)
  have hi : ∀ D ∈ discGen 144 [(2,4),(3,2)], kroneckerSym (-(D : ℤ)) 23 = -1 := by
    decide +kernel
  unfold classicalCMNorm
  apply Finset.sum_eq_zero
  intro v _
  obtain ⟨χ,hind,D,hd,hcm⟩ := v.property
  have hv : v.val ∈ cmIndexBy 144 χ.val D := ⟨hind,hcm⟩
  have he : IsEvenChar χ.val := by
    exact (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ H _).mp χ.property _ hs
  have hdiv := dvd_of_mem_cmIndexBy Ribet.count he hd hv
  have hmem := (disc_mem hf D).mp ⟨Nat.mem_divisors.mpr ⟨hdiv,by decide⟩,hd⟩
  have hm : ¬ 23 ∣ (v.val.1.val.1 : ℕ) :=
    fun h => (by decide : ¬ 23 ∣ 144) (h.trans (dvd_of_mul_left_dvd v.val.1.property))
  have hz : qCoeff v.val.2.toCuspForm 23 = 0 := hcm 23 Fact.out hm (hi D hmem)
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- The order-12 group at level 144 has norm difference at least
twice the trace of the eight-dimensional subspace at level 72. -/
theorem difference_bound :
    (608 : ℝ) ≤ classicalNonCMNorm H144 23 - classicalCMNorm H144 23 := by
  have hs := neg_one_mem_maskSub valid144
  have ht : (304 : ℝ) ≤ fullTrace H72 23 (by decide) := Level72I.trace_bound
  have hu := twice72
  rw [trace_sum H144, cm_zero H144 hs] at hu
  rw [cm_zero H144 hs]
  linarith

theorem modular_of_72 :
    (∀ u : Analytic.Aut (gammaDelta 144 H144), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 144 H144 ≃ₐ[AlgebraicClosure ℚ] xHFunctionFieldBar 144 H144),
      IsFourierModular 144 H144 ι a := by
  have hs := neg_one_mem_maskSub valid144
  have hg : 2 ≤ Analytic.genus (gammaDelta 144 H144) := by
    rw [← Kernel.genusB_eq valid144]
    decide +kernel
  have h : ((23 : ℝ) + 1)^2 < classicalNonCMNorm H144 23 - classicalCMNorm H144 23 := by
    exact lt_of_lt_of_le (by norm_num) difference_bound
  exact ⟨modularityCriterion_analytic _ 23 (by decide) hs hg (.inr (.inl h)),
    fun ι => modularityCriterion _ 23 (by decide) ι hs (.inr (.inl h))⟩

#print axioms cm_zero
#print axioms difference_bound
#print axioms modular_of_72

end Paper60.OggPort.Scan.Inert
