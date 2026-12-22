import CheckClassicalCMTrace
import CheckArithmeticTateGenusRank
import CheckOldformDegeneracyIndependenceBound

/-! # The norm inequality forces genus at least two

At a good prime each summand is bounded by the square of the Hecke degree.
Count all old copies in the genus, using the common integral comparison.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Criterion

open AlgebraicCurve ModularCurve Paper60.OggHecke Paper60.OggPort
open SectionSeven CMBridgeWork.DimensionBridge IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti Paper60.Hecke
open scoped Classical TensorProduct

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "K" => PadicAlgCl ℓ
local notation "I" => IntermediateTateEigencharacters N Δ ∅ ℓ K
local notation "t" => (Sum.inl ⟨ℓ, Fact.out, hg, Set.notMem_empty _⟩ : GoodHeckeGen N ∅)
local instance : Finite I := finite_intermediateTateEigencharacters
local instance : Fintype I := Fintype.ofFinite _

/-- The arithmetic Tate rank also counts twice the dimension of cusp forms. -/
theorem finrank_SH_eq_genus :
    Module.finrank ℂ (SH (gammaDelta N Δ)) = Analytic.genus (gammaDelta N Δ) := by
  let C := CuspForm (CohCarrier.GammaH N Δ) 2
  obtain ⟨_, _, eC, eT, _, _⟩ :=
    exists_integral_goodOperator_matrices N Δ ∅ 2 (PadicAlgCl 2)
  have hc := eC.finrank_eq
  have ht := eT.finrank_eq
  have hfin : Module.Finite ℂ C := Module.Finite.equiv (DiamondCompare.identify N Δ).symm
  rw [Module.finrank_prod, Module.finrank_pi, (DiamondCompare.identify N Δ).finrank_eq] at hc
  rw [finrank_arithmeticJacobianTate_eq_twice_analyticGenus, Module.finrank_pi] at ht
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [two_mul]; exact hc.trans ht.symm)

open P2MW.S_ModularCurve_exists_monic_aeval_tateGenOpH_T_eq_zero_forall_norm_root_lt.SpecTpRed in
include hg in
/-- Each old copy contributes at most the square of the Hecke degree. -/
theorem nonCMNorm_le :
    classicalNonCMNorm Δ ℓ ≤
      (Analytic.genus (gammaDelta N Δ) : ℝ) * ((ℓ : ℝ) + 1)^2 := by
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex ℓ K
  obtain ⟨P, hP⟩ := exists_packets_common_embedding Δ τ
  obtain ⟨hn, _⟩ := classicalNorms_eq_packetNorms P hg ℓ hg τ hP
  have hcard : Fintype.card (StrongCopies P) ≤ Analytic.genus (gammaDelta N Δ) := by
    rw [← Nat.card_eq_fintype_card, ← finrank_SH_eq_genus, ← card_all_copies P hg]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [← hn]
  calc
    _ ≤ ∑ _ : StrongCopies P, ((ℓ : ℝ) + 1)^2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨x, hx, he⟩ := exists_complex_eigenform_of_tate τ.toRingHom i.val.1
      have hbd := norm_sq_lt_of_heckeTLinH_eq_smul N Δ 2 (Fact.out : ℓ.Prime) hg x hx
        (τ (i.val.1.val t)) (he t)
      rw [sub_self, zpow_zero, mul_one] at hbd
      exact hbd.le
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

include hg in
/-- In particular, the norm test of Theorem 5.6 excludes genera zero and one. -/
theorem genus_of_difference
    (h : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ) :
    2 ≤ Analytic.genus (gammaDelta N Δ) := by
  have hcm : 0 ≤ classicalCMNorm Δ ℓ := by
    unfold classicalCMNorm
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra! hsmall
  have hgen : (Analytic.genus (gammaDelta N Δ) : ℝ) ≤ 1 := by
    exact_mod_cast (show Analytic.genus (gammaDelta N Δ) ≤ 1 by omega)
  exact h.not_ge ((sub_le_self _ hcm).trans ((nonCMNorm_le Δ ℓ hg).trans
    (mul_le_of_le_one_left (sq_nonneg _) hgen)))

#print axioms finrank_SH_eq_genus
#print axioms nonCMNorm_le
#print axioms genus_of_difference

end
end Paper60.Criterion
