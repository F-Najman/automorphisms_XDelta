import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-! # Holomorphic automorphisms of the upper half-plane are Möbius transformations

A holomorphic map `F : ℍ → ℍ` with a holomorphic left inverse is `τ ↦ g • τ` for some
`g ∈ SL(2, ℝ)`.  Translate `F I` back to `I` by an element `q` of `SL(2, ℝ)`; in the disc
coordinate centred at `I` the result is a holomorphic self-map of the unit disc fixing `0` with a
holomorphic left inverse, hence a rotation `w ↦ c w` (Schwarz), and the rotation matrix
`rotation θ` with `e^{2iθ} = c` acts in the same way.  This is the identification
`Aut(ℍ) = PSL(2, ℝ)` used in the last lifting argument of §5. -/

noncomputable section

namespace Paper60.HalfPlaneAut

open UpperHalfPlane Metric Set Matrix.SpecialLinearGroup
open scoped MatrixGroups ComplexConjugate Manifold Complex.UnitDisc

/-- The explicit inverse of the disc coordinate centred at `I`, as a map `ℂ → ℍ`. -/
def toH (w : ℂ) : ℍ :=
  ofComplex (((UpperHalfPlane.I : ℂ) - conj (UpperHalfPlane.I : ℂ) * w) / (1 - w))

theorem toH_eq (w : 𝔻) : toH w = (discCoordinateHomeomorph UpperHalfPlane.I).symm w := by
  rw [toH, ← coe_discCoordinateHomeomorph_symm_apply, ofComplex_apply]

theorem toH_discCoordinate (τ : ℍ) : toH (discCoordinate UpperHalfPlane.I τ) = τ := by
  have h := toH_eq (discCoordinateHomeomorph UpperHalfPlane.I τ)
  rw [coe_discCoordinateHomeomorph_apply] at h
  rw [h, Homeomorph.symm_apply_apply]

theorem discCoordinate_toH {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    discCoordinate UpperHalfPlane.I (toH w) = w := by
  have h := toH_eq (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
  rw [Complex.UnitDisc.coe_mk] at h
  rw [h, discCoordinate_discCoordinateHomeomorph_symm, Complex.UnitDisc.coe_mk]

theorem toH_zero : toH 0 = UpperHalfPlane.I := by
  have h := toH_discCoordinate UpperHalfPlane.I
  rwa [discCoordinate_self] at h

theorem differentiableAt_comp_toH {Φ : ℍ → ℂ} (hΦ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Φ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : DifferentiableAt ℂ (fun w ↦ Φ (toH w)) w := by
  set p : ℍ := (discCoordinateHomeomorph UpperHalfPlane.I).symm
    (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
  have hp : (p : ℂ) =
      ((UpperHalfPlane.I : ℂ) - conj (UpperHalfPlane.I : ℂ) * w) / (1 - w) := by
    simp only [p, coe_discCoordinateHomeomorph_symm_apply, Complex.UnitDisc.coe_mk]
  have h1 : DifferentiableAt ℂ (Φ ∘ ofComplex) (p : ℂ) := mdifferentiableAt_iff.mp (hΦ p)
  rw [hp] at h1
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ ((UpperHalfPlane.I : ℂ) - conj (UpperHalfPlane.I : ℂ) * w) / (1 - w)) w :=
    (analyticOnNhd_discCoordinateHomeomorph_symm UpperHalfPlane.I w hw).differentiableAt
  have h3 := h1.comp w h2
  exact h3

theorem mdifferentiable_sl_smul (g : SL(2, ℝ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ g • τ) := by
  have h := mdifferentiable_smul (g := Matrix.SpecialLinearGroup.toGL g) (by simp)
  simpa [Matrix.SpecialLinearGroup.toGL_smul] using h

theorem mdifferentiable_psl_smul (p : PSL(2, ℝ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ p • τ) := by
  induction p using QuotientGroup.induction_on with
  | _ g => simpa only [UpperHalfPlane.pslMk_smul] using mdifferentiable_sl_smul g

/-- Every unimodular complex number is the multiplier of a rotation about `I`. -/
theorem exists_rotation_multiplier {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ θ : ℝ, conj (denom (rotation θ) (UpperHalfPlane.I : ℂ)) /
      denom (rotation θ) (UpperHalfPlane.I : ℂ) = c := by
  refine ⟨Complex.arg c / 2, ?_⟩
  set θ : ℝ := Complex.arg c / 2
  have hd : denom (rotation θ) (UpperHalfPlane.I : ℂ) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    simp only [denom]
    simp
    rw [show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have hcd : conj (denom (rotation θ) (UpperHalfPlane.I : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hd, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [hcd, hd, ← Complex.exp_sub]
  have hc' : c = Complex.exp ((Complex.arg c : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I c
    rw [hc, Complex.ofReal_one, one_mul] at this
    exact this.symm
  rw [hc']
  congr 1
  simp only [θ]
  push_cast
  ring

/-- **Holomorphic automorphisms of `ℍ` are Möbius transformations.**  A holomorphic map
`F : ℍ → ℍ` with a holomorphic left inverse is the action of an element of `SL(2, ℝ)`. -/
theorem exists_eq_smul_of_leftInverse {F G : ℍ → ℍ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) (hGF : ∀ τ, G (F τ) = τ) :
    ∃ g : SL(2, ℝ), ∀ τ, F τ = g • τ := by
  obtain ⟨q, hq⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I (F UpperHalfPlane.I)
  set F' : ℍ → ℍ := fun τ ↦ q⁻¹ • F τ with hF'def
  set G' : ℍ → ℍ := fun τ ↦ G (q • τ) with hG'def
  have hF'I : F' UpperHalfPlane.I = UpperHalfPlane.I := by
    simp only [F', ← hq, inv_smul_smul]
  have hG'F' : ∀ τ, G' (F' τ) = τ := fun τ ↦ by
    simp only [F', G', smul_inv_smul, hGF]
  have hF' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F' := (mdifferentiable_sl_smul q⁻¹).comp hF
  have hG' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G' := hG.comp (mdifferentiable_sl_smul q)
  set f : ℂ → ℂ := fun w ↦ discCoordinate UpperHalfPlane.I (F' (toH w)) with hfdef
  set g : ℂ → ℂ := fun w ↦ discCoordinate UpperHalfPlane.I (G' (toH w)) with hgdef
  have hf : DifferentiableOn ℂ f (ball 0 1) := fun w hw ↦
    (differentiableAt_comp_toH ((mdifferentiable_discCoordinate UpperHalfPlane.I).comp hF')
      hw).differentiableWithinAt
  have hg : DifferentiableOn ℂ g (ball 0 1) := fun w hw ↦
    (differentiableAt_comp_toH ((mdifferentiable_discCoordinate UpperHalfPlane.I).comp hG')
      hw).differentiableWithinAt
  have hfmaps : MapsTo f (ball 0 1) (ball 0 1) := fun w _ ↦
    mem_ball_zero_iff.mpr (norm_discCoordinate_lt_one _ _)
  have hgmaps : MapsTo g (ball 0 1) (ball 0 1) := fun w _ ↦
    mem_ball_zero_iff.mpr (norm_discCoordinate_lt_one _ _)
  have hgf : ∀ w ∈ ball (0 : ℂ) 1, g (f w) = w := fun w hw ↦ by
    simp only [f, g]
    rw [toH_discCoordinate, hG'F', discCoordinate_toH hw]
  have hf0 : f 0 = 0 := by
    simp only [f]
    rw [toH_zero, hF'I, discCoordinate_self]
  obtain ⟨c, hc, hfc⟩ :=
    TauCeti.exists_eqOn_const_mul_of_leftInvOn_ball_of_map_zero hf hg hfmaps hgmaps hgf hf0
  obtain ⟨θ, hθ⟩ := exists_rotation_multiplier hc
  refine ⟨q * rotation θ, fun τ ↦ ?_⟩
  have key : discCoordinate UpperHalfPlane.I (F' τ) =
      discCoordinate UpperHalfPlane.I (rotation θ • τ) := by
    rw [discCoordinate_specialLinearGroup_smul_of_smul_eq_self
      (TauCeti.UpperHalfPlane.rotation_smul_I θ), hθ]
    have h := hfc (mem_ball_zero_iff.mpr (norm_discCoordinate_lt_one UpperHalfPlane.I τ))
    simpa only [f, toH_discCoordinate] using h
  have hτ := discCoordinate_injective UpperHalfPlane.I key
  calc F τ = q • F' τ := by simp only [F', smul_inv_smul]
    _ = (q * rotation θ) • τ := by rw [hτ, mul_smul]

end Paper60.HalfPlaneAut
