import SectionEightEisenForms

/-! # Cyclic descent of Eisenstein products via signed permutations -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup HeckeRing.GL2
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open ModularForm TauCeti.ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

variable {N s : ℕ} [NeZero N]

private theorem neg_series (i : ZMod N) : ⇑(series (-i)) = - ⇑(series i) := by
  have he := slash_series i (-1) (by simp) (-1) (by simp)
  change ⇑(series i) ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = _ at he
  rw [SL_slash_neg, SlashAction.slash_one, mul_neg_one] at he
  simpa using he.symm

def times (p : Pair N) (a : ZMod N) : Pair N := (p.1 * a, p.2 * a)

private def term (p : Pair N) : ℍ → ℂ := ⇑(series p.1) * ⇑(series p.2)

private theorem term_neg (p : Pair N) (v : ZMod N) : term (times p (-v)) = term (times p v) := by
  simp only [term, times, mul_neg, neg_series, neg_mul, neg_neg]

theorem invariant_cycle {m r : ℕ} (hv : validB N m = true)
    (e : Fin s → Pair N) (w : Fin s → ℤ)
    (g : ZMod N) (f b : Fin s → Fin s)
    (hgen : ∀ a : ZMod N, m.testBit a.val = true →
      ∃ k : Fin r, a = g ^ k.val ∨ a = -(g ^ k.val))
    (hf : ∀ t, b (f t) = t ∧ f (b t) = t)
    (he : ∀ t, e (f t) = times (e t) g ∨ e (f t) = times (e t) (-g))
    (hw : ∀ t, w (f t) = w t) :
    Invariant (maskSub m hv) e w := by
  let σ : Fin s ≃ Fin s := ⟨f,b,fun t => (hf t).1,fun t => (hf t).2⟩
  let Q (a : ZMod N) := ∑ t, (w t : ℂ) • term (times (e t) a)
  have step (a : ZMod N) : Q (g * a) = Q a := by
    unfold Q
    conv => rhs; rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = (w (f t) : ℂ) • term (times (e (f t)) a)
    rw [hw]
    rcases he t with h | h
    · simp only [h, times, mul_assoc]
    · rw [h, show times (times (e t) (-g)) a = times (e t) (-(g*a)) by
        simp [times, mul_assoc], term_neg]
  have pw (k : ℕ) : Q (g ^ k) = Q 1 := by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [pow_succ', step, ih]
  intro u hu
  obtain ⟨k,hk⟩ := hgen u (mem_maskSub.mp hu)
  apply DFunLike.coe_injective
  rw [quad_fun, quad_fun]
  have h1 : Q 1 = ∑ t, (w t : ℂ) • term (e t) := by simp [Q, times]
  change Q u = ∑ t, (w t : ℂ) • term (e t)
  rw [← h1]
  rcases hk with h | h
  · rw [h, pw]
  · rw [h, ← pw k.val]
    simp only [Q, term_neg]

#print axioms invariant_cycle

end
end Paper60.OggPort.Scan.Eisen
