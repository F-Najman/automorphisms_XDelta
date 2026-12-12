import Paper60.X18ModelWork.FourierAnalysis
import Paper60.X18ModelWork.CuspArithmetic
import Paper60.X18ModelWork.YangModel
import Paper60.IndependentWork.CuspNome

/-! Yang's equation in the meromorphic function field of the compact analytic X₁(18). -/

namespace Paper60.X18ModelWork.CubicIdentity

open Asymptotics CongruenceSubgroup Filter Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface
open Coordinates CuspArithmetic FourierCertificate YangModel

open scoped Manifold MatrixGroups

noncomputable section

abbrev F18curve := MeromorphicFunction X18

/-- A meromorphic function on X₁(18) extending a specified function on the half-plane. -/
def Extends (f : F18curve) (u : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (u τ : OnePoint ℂ)

theorem x_order_infty {f : F18curve} (hf : Extends f xCoord) :
    MeromorphicFunction.order infinityCusp f = (-3 : WithTop ℤ) :=
  IndependentWork.CuspNome.pole_order_of_nome_limit 18 hf x_invariant 3 FourierAnalysis.tendsto_xCoord_mul_nome

theorem y_order_infty {g : F18curve} (hg : Extends g yCoord) :
    MeromorphicFunction.order infinityCusp g = (-4 : WithTop ℤ) :=
  IndependentWork.CuspNome.pole_order_of_nome_limit 18 hg y_invariant 4 FourierAnalysis.tendsto_yCoord_mul_nome

private theorem residual_apply {P : X18} {f g : F18curve} {x y : ℂ}
    (hf : f P = (x : OnePoint ℂ)) (hg : g P = (y : OnePoint ℂ)) :
    cubicResidual f g P = (↑(cubicResidual x y) : OnePoint ℂ) := by
  have h₂ : (2 : F18curve) P = ((2 : ℂ) : OnePoint ℂ) := by
    simpa only [map_ofNat] using congrFun (MeromorphicFunction.coe_algebraMap (X := X18) 2) P
  have h₃ : (3 : F18curve) P = ((3 : ℂ) : OnePoint ℂ) := by
    simpa only [map_ofNat] using congrFun (MeromorphicFunction.coe_algebraMap (X := X18) 3) P
  let mul := @MeromorphicFunction.mul_apply_of_eq_coe
  let add := @MeromorphicFunction.add_apply_of_eq_coe
  let sub := @MeromorphicFunction.sub_apply_of_eq_coe
  let pow := @MeromorphicFunction.pow_apply_of_eq_coe
  unfold cubicResidual
  exact sub (add (add (pow hg 3) (mul hf (pow hg 2)))
    (mul (sub (mul h₂ (pow hf 2)) (mul h₂ hf)) hg))
    (add (sub (pow hf 4) (mul h₃ (pow hf 3))) (mul h₂ (pow hf 2)))

private theorem residual_mdifferentiable : MDiff (fun τ : ℍ ↦ cubicResidual (xCoord τ) (yCoord τ)) := by
  have hx : MDiff xCoord := mdiff_etaProd xExponents
  have hw := mdiff_etaProd wExponents
  rw [UpperHalfPlane.mdifferentiable_iff] at hx hw ⊢
  have hy : DifferentiableOn ℂ (fun z : ℂ ↦ yCoord (ofComplex z)) {z | 0 < z.im} :=
    hw.sub (differentiableOn_const 1)
  unfold cubicResidual
  exact (((hy.pow 3).add (hx.mul (hy.pow 2))).add
    ((((hx.pow 2).const_mul 2).sub (hx.const_mul 2)).mul hy)).sub
    (((hx.pow 4).sub ((hx.pow 3).const_mul 3)).add ((hx.pow 2).const_mul 2))

/-- The descended cubic residual vanishes to order at least one at infinity. -/
theorem residual_order_infty {f g : F18curve} (hf : Extends f xCoord) (hg : Extends g yCoord) :
    (1 : WithTop ℤ) ≤ MeromorphicFunction.order infinityCusp (cubicResidual f g) :=
  IndependentWork.CuspNome.order_ge_one_at_infty 18
    (fun τ ↦ MeromorphicFunction.finitePart_of_eq_coe (residual_apply (hf τ) (hg τ)))
    residual_mdifferentiable FourierAnalysis.residual_isBigO

/-- On compact analytic X₁(18), Yang's descended eta coordinates satisfy his cubic equation. -/
theorem cubic_identity {f g : F18curve} (hf : Extends f xCoord) (hg : Extends g yCoord) :
    YangRelation f g := by
  let _ : CompactSpace X18 :=
    (Gamma1 18).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have horder := residual_order_infty hf hg
  have hzero : (cubicResidual f g) infinityCusp = ((0 : ℂ) : OnePoint ℂ) :=
    MeromorphicFunction.order_pos_iff.mp (lt_of_lt_of_le (by decide) horder)
  have hregular (P : X18) : (cubicResidual f g) P ≠ OnePoint.infty := by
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
  have hid : cubicResidual f g = 0 := by rw [← hc, hc₀, map_zero]
  exact sub_eq_zero.mp hid

/-- The actual curve admits meromorphic coordinates satisfying Yang's level-18 equation. -/
theorem exists_cubic_coordinates :
    ∃ f g : F18curve, Extends f xCoord ∧ Extends g yCoord ∧ YangRelation f g := by
  obtain ⟨f, g, h⟩ := exists_coordinates
  exact ⟨f, g, fun τ ↦ (h τ).1, fun τ ↦ (h τ).2, cubic_identity
    (fun τ ↦ (h τ).1) (fun τ ↦ (h τ).2)⟩

end

end Paper60.X18ModelWork.CubicIdentity
