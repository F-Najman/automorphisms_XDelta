import CheckRealTwistTranslate
import TauCeti.Analysis.Complex.RootsOfUnity.Automorphism

/-! # Projecting a Fourier expansion onto two opposite classes

The paired translates of a single cusp form, at the common level Nw²,
give the coefficient filter 1_{n = r} + 1_{n = -r}. Writing both signs
is essential for using the plus periods. This also handles coincident
classes, with multiplicity two.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.RealTwist

open CongruenceSubgroup ModularFormClass HeckeRing.GL2 ModularCurve TauCeti
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

open ZMod

variable {N w : ℕ} [NeZero w]

def pairWeight (r j : ZMod w) : ℂ :=
  (if j = r then 1 else 0) + (if j = -r then 1 else 0)

def selectPair (r : ZMod w) (f : CuspForm (Gamma1 N) 2) :
    CuspForm (Gamma1 (N * w ^ 2)) 2 :=
  CuspForm.twist (pairWeight r) (mul_dvd_mul_left N (dvd_pow_self w (by decide : 2 ≠ 0)))
    (by rw [← sq]; exact dvd_mul_left _ _) f

theorem selectPair_coeff (r : ZMod w) (f : CuspForm (Gamma1 N) 2) (n : ℕ) :
    qCoeff (selectPair r f) n = pairWeight r n * qCoeff f n :=
  CuspForm.qExpansion_twist_coeff _ _ _ _ _

theorem selectPair_zero (r : ZMod w) (f : CuspForm (Gamma1 N) 2)
    (hf : ∀ n : ℕ, ((n : ZMod w) = r ∨ (n : ZMod w) = -r) → qCoeff f n = 0) :
    selectPair r f = 0 := by
  apply CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map _)
  ext n
  change qCoeff (selectPair r f) n = (UpperHalfPlane.qExpansion 1 0).coeff n
  rw [selectPair_coeff, UpperHalfPlane.qExpansion_zero, map_zero]
  by_cases hn : (n : ZMod w) = r ∨ (n : ZMod w) = -r
  · rw [hf n hn, mul_zero]
  push Not at hn
  simp [pairWeight, hn.1, hn.2]

theorem selectPair_one_ne_zero (w : ℕ) [NeZero w] {f : CuspForm (Gamma1 N) 2}
    (hf : qCoeff f 1 = 1) : selectPair (1 : ZMod w) f ≠ 0 := by
  intro he
  have h := selectPair_coeff (1 : ZMod w) f 1
  rw [he, hf, mul_one, Nat.cast_one, pairWeight, ite_eq_left rfl] at h
  change (UpperHalfPlane.qExpansion 1 0).coeff 1 = _ at h
  rw [UpperHalfPlane.qExpansion_zero, map_zero] at h
  split at h <;> norm_num at h

def weight (r a : ZMod w) : ℂ := (w : ℂ)⁻¹ * stdAddChar (-(r * a))

private theorem dft_pairWeight (r a : ZMod w) :
    𝓕 (pairWeight r) a = stdAddChar (-(r * a)) + stdAddChar (-(r * -a)) := by
  rw [dft_apply]
  simp only [pairWeight, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul, mul_neg]

private theorem at_negative (f : CuspForm (Gamma1 N) 2) (a : ZMod w) (z : ℍ) :
    f ((-((a.val : ℝ) / w)) +ᵥ z) = f ((((-a).val : ℝ) / w) +ᵥ z) := by
  by_cases ha : a = 0
  · simp [ha]
  let : NeZero a := ⟨ha⟩
  have hw : (w : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne w
  have h : ((-a).val : ℝ) / w = 1 + -(a.val / (w : ℝ)) := by
    rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub a.val_lt.le]
    field_simp
    ring
  rw [h, add_vadd, SlashInvariantForm.vAdd_apply_of_mem_strictPeriods f _
    (one_mem_strictPeriods_Gamma1_map N)]

theorem selectPair_sum (r : ZMod w) (f : CuspForm (Gamma1 N) 2)
    (T : ZMod w → CuspForm (Gamma1 (N * w ^ 2)) 2)
    (hT : ∀ a z, T a z = f (((a.val : ℝ) / w) +ᵥ z) + f ((-((a.val : ℝ) / w)) +ᵥ z)) :
    selectPair r f = ∑ a, weight r a • T a := by
  ext z
  simp only [selectPair, CuspForm.twist_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hT, at_negative f, dft_pairWeight, add_mul, mul_add, weight,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  refine congrArg (_ + ·) ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod w)) _ _ (fun a => ?_)
  simp only [Equiv.neg_apply, neg_neg]

theorem weight_galois (r : (ZMod w)ˣ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a : ZMod w, σ (weight 1 a) = weight (r : ZMod w) a := by
  obtain ⟨σ, hσ⟩ := r.exists_ringEquiv_apply_stdAddChar_one
  refine ⟨σ, fun a => ?_⟩
  simp only [weight, map_mul, map_inv₀, map_natCast, one_mul, map_stdAddChar_of_map_stdAddChar_one hσ,
    mul_neg]

#print axioms selectPair_coeff
#print axioms selectPair_zero
#print axioms selectPair_one_ne_zero
#print axioms selectPair_sum
#print axioms weight_galois

end

end Paper60.OggPort.RealTwist
