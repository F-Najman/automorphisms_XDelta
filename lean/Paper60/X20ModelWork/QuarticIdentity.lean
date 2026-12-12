import Paper60.X20ModelWork.FourierAnalysis
import Paper60.X20ModelWork.CuspArithmetic
import Paper60.IndependentWork.CuspNome

/-! Yang's equation in the meromorphic function field of the compact analytic X₁(20). -/

namespace Paper60.X20ModelWork.QuarticIdentity

open Asymptotics CongruenceSubgroup Filter Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface
open Coordinates CuspArithmetic
open FourierCertificate (residual)

private abbrev quarticResidual := @FourierCertificate.residual

open scoped Manifold MatrixGroups

noncomputable section

abbrev F20curve := MeromorphicFunction X20

/-- A meromorphic function on X₁(20) extending a specified function on the half-plane. -/
def Extends (f : F20curve) (u : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (u τ : OnePoint ℂ)

theorem x_order_infty {f : F20curve} (hf : Extends f xCoord) :
    MeromorphicFunction.order infinityCusp f = (-4 : WithTop ℤ) :=
  IndependentWork.CuspNome.pole_order_of_nome_limit 20 hf x_invariant 4 FourierAnalysis.tendsto_xCoord_mul_nome

theorem y_order_infty {g : F20curve} (hg : Extends g yCoord) :
    MeromorphicFunction.order infinityCusp g = (-5 : WithTop ℤ) :=
  IndependentWork.CuspNome.pole_order_of_nome_limit 20 hg y_invariant 5 FourierAnalysis.tendsto_yCoord_mul_nome

private theorem residual_apply {P : X20} {f g : F20curve} {x y : ℂ}
    (hf : f P = (x : OnePoint ℂ)) (hg : g P = (y : OnePoint ℂ)) :
    quarticResidual f g P = (↑(quarticResidual x y) : OnePoint ℂ) := by
  have h₂ : (2 : F20curve) P = ((2 : ℂ) : OnePoint ℂ) := by
    simpa only [map_ofNat] using congrFun (MeromorphicFunction.coe_algebraMap (X := X20) 2) P
  have h₃ : (3 : F20curve) P = ((3 : ℂ) : OnePoint ℂ) := by
    simpa only [map_ofNat] using congrFun (MeromorphicFunction.coe_algebraMap (X := X20) 3) P
  have h₁ : (1 : F20curve) P = ((1 : ℂ) : OnePoint ℂ) := by simp
  let mul := @MeromorphicFunction.mul_apply_of_eq_coe
  let add := @MeromorphicFunction.add_apply_of_eq_coe
  let sub := @MeromorphicFunction.sub_apply_of_eq_coe
  let pow := @MeromorphicFunction.pow_apply_of_eq_coe
  unfold quarticResidual FourierCertificate.residual
  exact sub (sub (add (add (pow hg 4) (mul hf (pow hg 3)))
    (mul (mul hf (sub (mul h₂ hf) h₃)) (pow hg 2)))
    (mul (mul hf (sub (mul h₂ (pow hf 2)) h₁)) hg))
    (mul (pow hf 4) (sub hf h₁))

private theorem residual_mdifferentiable : MDiff (fun τ : ℍ ↦ quarticResidual (xCoord τ) (yCoord τ)) := by
  have hx : MDiff xCoord := mdiff_etaProd xExponents
  have hw := mdiff_etaProd wExponents
  rw [UpperHalfPlane.mdifferentiable_iff] at hx hw ⊢
  have hy : DifferentiableOn ℂ (fun z : ℂ ↦ yCoord (ofComplex z)) {z | 0 < z.im} :=
    hw.add (differentiableOn_const 1)
  unfold quarticResidual FourierCertificate.residual
  have h₁ : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) {z | 0 < z.im} :=
    differentiableOn_const 1
  have h₃ : DifferentiableOn ℂ (fun _ : ℂ ↦ (3 : ℂ)) {z | 0 < z.im} :=
    differentiableOn_const 3
  exact ((((hy.pow 4).add (hx.mul (hy.pow 3))).add
    ((hx.mul ((hx.const_mul 2).sub h₃)).mul (hy.pow 2))).sub
    ((hx.mul (((hx.pow 2).const_mul 2).sub h₁)).mul hy)).sub
    ((hx.pow 4).mul (hx.sub h₁))

/-- The descended quartic residual vanishes to order at least one at infinity. -/
theorem residual_order_infty {f g : F20curve} (hf : Extends f xCoord) (hg : Extends g yCoord) :
    (1 : WithTop ℤ) ≤ MeromorphicFunction.order infinityCusp (quarticResidual f g) :=
  IndependentWork.CuspNome.order_ge_one_at_infty 20
    (fun τ ↦ MeromorphicFunction.finitePart_of_eq_coe (residual_apply (hf τ) (hg τ)))
    residual_mdifferentiable FourierAnalysis.residual_isBigO

/-- On compact analytic X₁(20), Yang's descended eta coordinates satisfy his quartic equation. -/
theorem quartic_identity {f g : F20curve} (hf : Extends f xCoord) (hg : Extends g yCoord) :
    quarticResidual f g = 0 := by
  let _ : CompactSpace X20 :=
    (Gamma1 20).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have horder := residual_order_infty hf hg
  have hzero : (quarticResidual f g) infinityCusp = ((0 : ℂ) : OnePoint ℂ) :=
    MeromorphicFunction.order_pos_iff.mp (lt_of_lt_of_le (by decide) horder)
  have hregular (P : X20) : (quarticResidual f g) P ≠ OnePoint.infty := by
    by_cases hP : P = infinityCusp
    · rw [hP, hzero]
      exact OnePoint.coe_ne_infty _
    have hs := orders_nonnegative_away_from_infinity
      (fun τ ↦ ⟨hf τ, hg τ⟩) hP
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp (MeromorphicFunction.order_nonneg_iff.mp hs.1)
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp (MeromorphicFunction.order_nonneg_iff.mp hs.2)
    rw [residual_apply hx.symm hy.symm]
    exact OnePoint.coe_ne_infty _
  obtain ⟨c, hc⟩ := MeromorphicFunction.exists_algebraMap_eq_of_forall_ne_infty hregular
  have hco : (c : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rwa [← hc, MeromorphicFunction.coe_algebraMap] at hzero
  have hc₀ : c = 0 := OnePoint.coe_injective hco
  rw [← hc, hc₀, map_zero]

/-- The actual curve admits meromorphic coordinates satisfying Yang's level-20 equation. -/
theorem exists_quartic_coordinates :
    ∃ f g : F20curve, Extends f xCoord ∧ Extends g yCoord ∧ FourierCertificate.residual f g = 0 := by
  obtain ⟨f, g, h⟩ := exists_coordinates
  exact ⟨f, g, fun τ ↦ (h τ).1, fun τ ↦ (h τ).2, quartic_identity
    (fun τ ↦ (h τ).1) (fun τ ↦ (h τ).2)⟩

end

end Paper60.X20ModelWork.QuarticIdentity
