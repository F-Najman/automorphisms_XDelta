import Paper60.OpenAILevel16Work.QuinticIdentityCutoff
import Paper60.OpenAILevel16Work.QuinticIdentitySeries

/-! The quintic relation in the meromorphic function field of the compact analytic X₁(16). -/

open Asymptotics CongruenceSubgroup Filter Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface
open Paper60.IndependentWork.X16Hyperelliptic (f16)
open Paper60.OpenAILevel16Work.Model
open Paper60.X13ModelWork.CuspDivisor (cuspDatumWidthOne cuspOrbit_cuspDatumWidthOne)
open scoped Manifold MatrixGroups IntermediateField

noncomputable section

namespace Paper60.OpenAILevel16Work.QuinticIdentity

private theorem translation_mem : 1 * ModularGroup.T * (1 : SL(2, ℤ))⁻¹ ∈ Gamma1 16 := by
  simp

private def inftyDatum : ((Gamma1 16).map sl2zToPSL2R).CuspDatum :=
  cuspDatumWidthOne (Gamma1 16) 1 translation_mem

/-- The nonpolar width-one cusp used to verify the quintic. -/
def inftyCusp : X16 := ofCusp ((Gamma1 16).cuspOrbitOfSL2Z 1)

private theorem inftyCusp_eq : inftyCusp = ofCusp inftyDatum.cuspOrbit :=
  (congrArg ofCusp (cuspOrbit_cuspDatumWidthOne _ _ translation_mem)).symm

private theorem inftyCusp_ne_polarCusp {f : F16curve} (hf : Extends16 f x16) :
    inftyCusp ≠ polarCusp := by
  have h := Genus16_CompactXNonnegAtNonpolarCusp16 hf AnalyticEquation_CoordinateMDiff16.1
    XInvariant 1 (by decide)
  change 0 ≤ MeromorphicFunction.order inftyCusp f at h
  intro heq
  rw [heq, x_order_polarCusp hf] at h
  exact (by decide : ¬ (0 : WithTop ℤ) ≤ -2) h

private def polynomial : Polynomial ℂ :=
  Polynomial.X * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 2 * Polynomial.X - 1)

private theorem residual_finitePart {f g : F16curve} (hf : Extends16 f x16)
    (hg : Extends16 g y16) (τ : ℍ) :
    (g ^ 2 - f16 f).finitePart (ofQuotient (Quotient.mk _ τ)) = y16 τ ^ 2 - f16 (x16 τ) := by
  apply MeromorphicFunction.finitePart_of_eq_coe
  have h := MeromorphicFunction.aeval_apply_of_eq_coe (hf τ) polynomial
  have h' : (f16 f) (ofQuotient (Quotient.mk _ τ)) = ↑(f16 (x16 τ) : ℂ) := by
    simpa only [polynomial, f16, map_mul, map_pow, map_add, map_sub, Polynomial.aeval_X,
      map_one, map_ofNat, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] using h
  exact MeromorphicFunction.sub_apply_of_eq_coe (MeromorphicFunction.pow_apply_of_eq_coe (hg τ) 2) h'

private theorem residual_mdifferentiable : MDiff (fun τ : ℍ ↦ y16 τ ^ 2 - f16 (x16 τ)) := by
  obtain ⟨hx, hy⟩ := AnalyticEquation_CoordinateMDiff16
  rw [UpperHalfPlane.mdifferentiable_iff] at hx hy ⊢
  unfold f16
  exact (hy.pow 2).sub ((hx.mul ((hx.pow 2).add (differentiableOn_const 1))).mul
    (((hx.pow 2).add (hx.const_mul 2)).sub (differentiableOn_const 1)))

/-- The actual descended quintic residual vanishes to order at least eleven at infinity. -/
theorem residual_order_infty {f g : F16curve} (hf : Extends16 f x16) (hg : Extends16 g y16) :
    (11 : WithTop ℤ) ≤ MeromorphicFunction.order inftyCusp (g ^ 2 - f16 f) := by
  rw [inftyCusp_eq, MeromorphicFunction.order_apply]
  refine natCast_le_meromorphicOrderAt_ofCusp (D := inftyDatum) (n := 11)
    (residual_finitePart hf hg) (.of_forall fun τ ↦ residual_mdifferentiable _) ?_
  have hs : inftyDatum.scaling = 1 := by
    change (sl2zToPSL2R (1 : SL(2, ℤ)))⁻¹ = 1
    simp
  have hw : inftyDatum.width = 1 := rfl
  simp only [hs, inv_one, one_smul, hw, div_one]
  refine residual_isBigO.norm_right.congr_right (fun τ ↦ ?_)
  simp only [nome, norm_pow, TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul,
    ← Real.exp_natCast_mul, UpperHalfPlane.coe_im]
  congr 1
  push_cast
  ring

/-- On the compact analytic modular curve X₁(16), the descended Siegel coordinates satisfy
`y² = x (x² + 1)(x² + 2x - 1)`. -/
theorem quintic_identity {f g : F16curve} (hf : Extends16 f x16) (hg : Extends16 g y16) :
    g ^ 2 = f16 f :=
  quintic_eq_of_order_ge_eleven hf hg (inftyCusp_ne_polarCusp hf) (residual_order_infty hf hg)

/-- The meromorphic function field of X₁(16) has these generators and the published quintic
relation in the normalization of the level-16 Siegel coordinates. -/
theorem exists_quintic_generators :
    ∃ f g : F16curve, Extends16 f x16 ∧ Extends16 g y16 ∧ g ^ 2 = f16 f ∧ ℂ⟮f, g⟯ = ⊤ := by
  obtain ⟨f, g, hf, hg⟩ := Genus16_CompactCoordinatesExist16
  exact ⟨f, g, hf, hg, quintic_identity hf hg, coordinates_generate_field hf hg⟩

/-- Rewriting in the coordinates `X = (x + 1)/2` and `Y = y/2` gives the quintic
printed by `code/t_small.m` in the level-16 row of `logs/models/t_small.log`. -/
theorem quintic_identity_magma {f g : F16curve} (hf : Extends16 f x16) (hg : Extends16 g y16) :
    let X := (f + 1) / 2
    (g / 2) ^ 2 = 8 * X ^ 5 - 12 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1 := by
  let : CharZero F16curve := Algebra.charZero_of_charZero ℂ F16curve
  dsimp only
  have h := quintic_identity hf hg
  unfold f16 at h
  linear_combination h / 4

end Paper60.OpenAILevel16Work.QuinticIdentity
