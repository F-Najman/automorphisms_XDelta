import SectionEightEisenCycle
import SectionEightMixedArithmetic

/-! # Invariance under the two generators at level 96 -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup HeckeRing.GL2
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open ModularForm TauCeti.ModularForm Mixed
open scoped MatrixGroups ModularForm UpperHalfPlane

private theorem series_neg96 (i : ZMod 96) : ⇑(series (-i)) = - ⇑(series i) := by
  have he := slash_series i (-1) (by simp) (-1) (by simp)
  change ⇑(series i) ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = _ at he
  rw [SL_slash_neg, SlashAction.slash_one, mul_neg_one] at he
  simpa using he.symm

theorem invariant_double {m s : ℕ} [NeZero s] (hv : validB 96 m = true)
    (e : Fin s → Pair 96) (w : Fin s → ℤ)
    (hgen : ∀ a : ZMod 96, m.testBit a.val = true →
      ∃ k : Fin 4, ∃ l : Fin 2, a = 7 ^ k.val * 17 ^ l.val ∨ a = -(7 ^ k.val * 17 ^ l.val))
    (hf : ∀ t : Fin s, shift 4 3 (shift 4 1 t) = t ∧ shift 4 1 (shift 4 3 t) = t)
    (hg : ∀ t : Fin s, shift 8 4 (shift 8 4 t) = t)
    (he : ∀ t, e (shift 4 1 t) = dilate e 7 t ∨ e (shift 4 1 t) = dilate e (-7) t)
    (hi : ∀ t, e (shift 8 4 t) = dilate e 17 t ∨ e (shift 8 4 t) = dilate e (-17) t)
    (hw : ∀ t, w (shift 4 1 t) = w t ∧ w (shift 8 4 t) = w t) :
    Invariant (maskSub m hv) e w := by
  let Q (a : ZMod 96) := ⇑(quad (dilate e a) w)
  have step (g : ZMod 96) (σ : Fin s ≃ Fin s)
      (hp : ∀ t, e (σ t) = dilate e g t ∨ e (σ t) = dilate e (-g) t)
      (hwt : ∀ t, w (σ t) = w t) (k : ℕ) (a : ZMod 96) : Q (g^k * a) = Q a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      refine Eq.trans ?_ ih
      unfold Q
      rw [quad_fun, quad_fun]
      conv => rhs; rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hwt]
      rcases hp t with h | h <;>
        simp only [dilate, h, mul_assoc, mul_neg, neg_mul, series_neg96, neg_neg]
  let σ : Fin s ≃ Fin s := ⟨shift 4 1, shift 4 3, fun t => (hf t).1, fun t => (hf t).2⟩
  let τ : Fin s ≃ Fin s := ⟨shift 8 4, shift 8 4, hg, hg⟩
  intro u hu
  obtain ⟨k,l,hu'⟩ := hgen u (mem_maskSub.mp hu)
  have h := step 7 σ he (fun t => (hw t).1) k.val (17^l.val)
  have h' := step 17 τ hi (fun t => (hw t).2) l.val 1
  rw [mul_one] at h'
  apply DFunLike.coe_injective
  have one : Q 1 = ⇑(quad e w) := by
    have heq : dilate e 1 = e := by funext t; simp [dilate]
    unfold Q
    rw [heq]
  change Q u = _
  rw [← one, ← h', ← h]
  rcases hu' with hu' | hu'
  · rw [hu']
  · rw [hu']
    simp only [Q, quad_fun, dilate, mul_neg, series_neg96, neg_mul, neg_neg]

#print axioms invariant_double

end Paper60.OggPort.Scan.Eisen
