import Paper60.X18ModelWork.FourierAnalysis
import Paper60.X18ModelWork.CuspArithmetic
import Paper60.X18ModelWork.YangModel

/-! Yang's equation in the meromorphic function field of the compact analytic X₁(18). -/

namespace Paper60.X18ModelWork.CubicIdentity

open Asymptotics CongruenceSubgroup Filter Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface
open Coordinates CuspArithmetic FourierCertificate YangModel
open IndependentWork.EulerProductAtCusp (nome)
open X13ModelWork.CuspDivisor (cuspDatumWidthOne cuspOrbit_cuspDatumWidthOne)
open scoped Manifold MatrixGroups

noncomputable section

abbrev F18curve := MeromorphicFunction X18

/-- A meromorphic function on X₁(18) extending a specified function on the half-plane. -/
def Extends (f : F18curve) (u : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (u τ : OnePoint ℂ)

private theorem translation_mem : 1 * ModularGroup.T * (1 : SL(2, ℤ))⁻¹ ∈ Gamma1 18 := by
  simp

private def inftyDatum : ((Gamma1 18).map sl2zToPSL2R).CuspDatum :=
  cuspDatumWidthOne (Gamma1 18) 1 translation_mem

private theorem infinityCusp_eq : infinityCusp = ofCusp inftyDatum.cuspOrbit :=
  (congrArg ofCusp (cuspOrbit_cuspDatumWidthOne _ _ translation_mem)).symm

private theorem inftyDatum_scaling : inftyDatum.scaling = 1 := by
  change (sl2zToPSL2R (1 : SL(2, ℤ)))⁻¹ = 1
  simp

private theorem pole_order_of_nome_limit {f : F18curve} {u : ℍ → ℂ}
    (hf : Extends f u) (hu : ∀ γ ∈ Gamma1 18, ∀ τ, u (γ • τ) = u τ)
    (n : ℕ) (hl : Tendsto (fun τ : ℍ ↦ u τ * nome τ ^ n) atImInfty (nhds 1)) :
    MeromorphicFunction.order infinityCusp f = (-(n : ℤ) : WithTop ℤ) := by
  have hF (τ : ℍ) : f.finitePart (ofQuotient (Quotient.mk _ τ)) = u τ :=
    MeromorphicFunction.finitePart_of_eq_coe (hf τ)
  have hm := (meromorphicAt_ofCusp_iff inftyDatum hF).mp
    (f.meromorphicAt_finitePart (ofCusp inftyDatum.cuspOrbit))
  have hs (g : MulAction.stabilizer ((Gamma1 18).map sl2zToPSL2R) inftyDatum.cusp) (τ : ℍ) :
      u (g • τ) = u τ := X13ModelWork.CompactDescent.apply_smul_of_mem_map _ hu
        (g : (Gamma1 18).map sl2zToPSL2R).2 τ
  have hw : inftyDatum.width = 1 := rfl
  have hiff (k : ℤ) : (u =O[atImInfty] fun τ ↦ Real.exp (2 * Real.pi * (k : ℝ) * τ.im)) ↔
      ((-k : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order infinityCusp f := by
    rw [infinityCusp_eq, MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp inftyDatum hF]
    simpa only [inftyDatum_scaling, inv_one, one_smul, hw, div_one] using
      TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension
        inftyDatum k u hs hm
  have hlimit : Tendsto (fun τ : ℍ ↦ ‖u τ‖ * Real.exp (-(2 * Real.pi * n) * τ.im))
      atImInfty (nhds 1) := by
    refine (by simpa only [norm_one] using hl.norm :
      Tendsto (fun τ : ℍ ↦ ‖u τ * nome τ ^ n‖) atImInfty (nhds 1)).congr fun τ ↦ ?_
    rw [norm_mul, norm_pow, nome, TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul,
      ← Real.exp_natCast_mul, UpperHalfPlane.coe_im]
    congr 2
    ring
  have hlow := (hiff n).mp (by simpa only [Int.cast_natCast] using
    X13ModelWork.CuspDivisor.isBigO_exp_of_tendsto hlimit)
  have hnot : ¬ ((-((n : ℤ) - 1) : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order infinityCusp f := by
    intro h
    have hbound := ((hiff ((n : ℤ) - 1)).mpr h).norm_left.mul
      (isBigO_refl (fun τ : ℍ ↦ Real.exp (-(2 * Real.pi * n) * τ.im)) atImInfty)
    have hsmall := hbound.congr_right (fun τ ↦ show _ = Real.exp (-(2 * Real.pi) * τ.im) by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring)
    have hzero := hsmall.trans_tendsto
      (IndependentWork.X13Hyperelliptic.tendsto_exp_neg_mul_im (by positivity : 0 < 2 * Real.pi))
    exact one_ne_zero (tendsto_nhds_unique hlimit hzero)
  generalize he : MeromorphicFunction.order infinityCusp f = o at hlow hnot ⊢
  cases o using WithTop.recTopCoe with
  | top => exact absurd le_top hnot
  | coe k =>
    rw [WithTop.coe_le_coe] at hlow hnot
    change -(n : ℤ) ≤ k at hlow
    have hk : k = -(n : ℤ) := by omega
    exact congrArg (fun z : ℤ ↦ (z : WithTop ℤ)) hk

theorem x_order_infty {f : F18curve} (hf : Extends f xCoord) :
    MeromorphicFunction.order infinityCusp f = (-3 : WithTop ℤ) :=
  pole_order_of_nome_limit hf x_invariant 3 FourierAnalysis.tendsto_xCoord_mul_nome

theorem y_order_infty {g : F18curve} (hg : Extends g yCoord) :
    MeromorphicFunction.order infinityCusp g = (-4 : WithTop ℤ) :=
  pole_order_of_nome_limit hg y_invariant 4 FourierAnalysis.tendsto_yCoord_mul_nome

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
    (1 : WithTop ℤ) ≤ MeromorphicFunction.order infinityCusp (cubicResidual f g) := by
  rw [infinityCusp_eq, MeromorphicFunction.order_apply]
  refine natCast_le_meromorphicOrderAt_ofCusp (D := inftyDatum) (n := 1)
    (fun τ ↦ MeromorphicFunction.finitePart_of_eq_coe (residual_apply (hf τ) (hg τ)))
    (.of_forall fun τ ↦ residual_mdifferentiable _) ?_
  have hw : inftyDatum.width = 1 := rfl
  simp only [inftyDatum_scaling, inv_one, one_smul, hw, div_one]
  refine FourierAnalysis.residual_isBigO.norm_right.congr_right (fun τ ↦ ?_)
  simp only [nome, TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, UpperHalfPlane.coe_im,
    Nat.cast_one, mul_one, neg_mul]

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
