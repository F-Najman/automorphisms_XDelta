import Paper60.Row33.FormsModular
import Paper60.SectionSeven.ResidualEta

/-! # The three weight-two eta products pulled up from X₀(33)

The central product has order two at all cusps. Its square is the common
factor cleared in the weight-six Fourier calculation.
-/

namespace Paper60.Row33

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open TauCeti.ModularForm
open SectionSeven.Residual (EtaData)
open scoped MatrixGroups ModularForm UpperHalfPlane

private def baseExp (i : Fin 3) (d : ℕ) : ℤ :=
  if d = 1 ∨ d = 11 then ![2, 1, 0] i else ![0, 1, 2] i

private theorem baseData (i : Fin 3) : EtaData 33 (baseExp i) (i.val + 1) where
  weight := (show ∀ j : Fin 3, (∑ d ∈ (33 : ℕ).divisors, baseExp j d) = 2 * 2 by
    decide +kernel) i
  first := (show ∀ j : Fin 3, (∑ d ∈ (33 : ℕ).divisors, (d : ℤ) * baseExp j d) =
    24 * ((j.val + 1 : ℕ) : ℤ) by decide +kernel) i
  second := (show ∀ j : Fin 3, (24 : ℤ) ∣ ∑ d ∈ (33 : ℕ).divisors,
    ((33 / d : ℕ) : ℤ) * baseExp j d by decide +kernel) i
  positive := (show ∀ (j : Fin 3) (d : ℕ), d ∈ (33 : ℕ).divisors →
    0 < etaQuotientOrder 33 (baseExp j) d by decide +kernel) i
  character := (show ∀ (j : Fin 3) (d : Fin 33), Nat.Coprime d 33 →
    (∏ δ ∈ (33 : ℕ).divisors, kroneckerSym (δ : ℤ) (d.val : ℤ) ^
      (baseExp j δ % 2).toNat) = 1 by decide +kernel) i

noncomputable def baseForm (i : Fin 3) : CuspForm G33 2 :=
  CuspForm.restrict (Subgroup.map_mono (gammaDelta_le_gamma0 33 D))
    (SectionSeven.Residual.etaForm (baseData i))

noncomputable def denom : CuspForm G33 2 := baseForm 1

theorem denom_ne_zero (z : ℍ) : denom z ≠ 0 :=
  etaQuotient_ne_zero 33 (baseExp 1) z.im_pos

/-- The order measured in the full diamond cusp parameter. -/
theorem denom_order (s : SL(2, ℤ)) :
    (qExpansion (cuspWidthGamma0 33 s : ℝ) ((denom : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      ((2 : ℕ) : ℕ∞) := by
  apply etaQuotient_slash_qExpansion_order 33 (baseExp 1) (baseData 1).weight s
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 33,
      ((33 / (33 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        etaQuotientOrder 33 (baseExp 1) ((33 : ℕ).gcd a.val) = 2 := by decide +kernel
  have hg : (33 : ℕ).gcd c = (33 : ℕ).gcd (c % 33) := by
    exact (Nat.gcd_rec 33 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (33 : ℕ).gcd (c ^ 2) = (33 : ℕ).gcd ((c % 33) ^ 2) := by
    rw [Nat.gcd_rec 33 (c ^ 2), Nat.gcd_rec 33 ((c % 33) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← etaQuotientOrder_gcd]
  change ((33 / (33 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    etaQuotientOrder 33 (baseExp 1) ((33 : ℕ).gcd c) = _
  rw [hg₂, hg]
  push_cast
  exact check ⟨c % 33, Nat.mod_lt _ (by decide)⟩

private theorem etaForm_first (i : Fin 3) :
    etaForm (i.castLE (by decide : 3 ≤ 5)) = etaPiece (i.castLE (by decide : 3 ≤ 15)) := by
  let k := i.castLE (by decide : 3 ≤ 15)
  have he : ∀ (l : Fin 3) (j : Fin 15), etaMatrix (l.castLE (by decide)) j =
      if j = l.castLE (by decide) then 1584 else 0 := by decide +kernel
  have hm (j : Fin 15) : (etaMatrix (i.castLE (by decide)) j : ℂ) =
      if j = k then 1584 else 0 := by simp [he, k]
  simp [etaForm, hm, ite_smul, k, inv_smul_smul₀]

theorem etaForm_first_apply (i : Fin 3) (τ : ℍ) :
    etaForm (i.castLE (by decide : 3 ≤ 5)) τ = baseForm i τ * denom τ ^ 2 := by
  rw [etaForm_first]
  change etaQuotient 33 (etaExponent (i.castLE (by decide))) τ =
    etaQuotient 33 (baseExp i) τ * etaQuotient 33 (baseExp 1) τ ^ 2
  have he : ∀ (l : Fin 3) (d : ℕ), d ∈ (33 : ℕ).divisors →
      etaExponent (l.castLE (by decide)) d = baseExp l d + baseExp 1 d * 2 := by
    decide +kernel
  simp only [etaQuotient, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d hd => ?_
  have hτ : 0 < ((d : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.2 (Nat.pos_of_mem_divisors hd)) τ.im_pos
  rw [he i d hd, zpow_add₀ (_root_.ModularForm.eta_ne_zero hτ), zpow_mul, zpow_ofNat]

end Paper60.Row33
