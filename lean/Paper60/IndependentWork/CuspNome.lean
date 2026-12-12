import Paper60.IndependentWork.GeneralizedEta
import Paper60.IndependentWork.EulerProductAtCusp

/-! Order at infinity on a compact modular curve from a bound in its width-one coordinate. -/

namespace Paper60.IndependentWork.CuspNome

open Asymptotics CongruenceSubgroup Filter Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface
open EulerProductAtCusp (nome)
open X13ModelWork.CuspDivisor (cuspDatumWidthOne cuspOrbit_cuspDatumWidthOne)
open scoped Manifold MatrixGroups

noncomputable section

def infinityCusp (N : ℕ) [NeZero N] : Paper60.Analytic.Curve (Gamma1 N) :=
  ofCusp ((Gamma1 N).cuspOrbitOfSL2Z 1)

private theorem translation_mem (N : ℕ) [NeZero N] : 1 * ModularGroup.T * (1 : SL(2, ℤ))⁻¹ ∈ Gamma1 N := by
  simp

private def inftyDatum (N : ℕ) [NeZero N] : ((Gamma1 N).map sl2zToPSL2R).CuspDatum :=
  cuspDatumWidthOne (Gamma1 N) 1 (translation_mem N)

private theorem infinityCusp_eq (N : ℕ) [NeZero N] :
    infinityCusp N = ofCusp (inftyDatum N).cuspOrbit :=
  (congrArg ofCusp (cuspOrbit_cuspDatumWidthOne _ _ (translation_mem N))).symm

private theorem inftyDatum_scaling (N : ℕ) [NeZero N] : (inftyDatum N).scaling = 1 := by
  change (sl2zToPSL2R (1 : SL(2, ℤ)))⁻¹ = 1
  simp

theorem pole_order_of_nome_limit (N : ℕ) [NeZero N] {f : MeromorphicFunction (Paper60.Analytic.Curve (Gamma1 N))} {u : ℍ → ℂ}
    (hf : ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (u τ : OnePoint ℂ)) (hu : ∀ γ ∈ Gamma1 N, ∀ τ, u (γ • τ) = u τ)
    (n : ℕ) (hl : Tendsto (fun τ : ℍ ↦ u τ * nome τ ^ n) atImInfty (nhds 1)) :
    MeromorphicFunction.order (infinityCusp N) f = (-(n : ℤ) : WithTop ℤ) := by
  have hF (τ : ℍ) : f.finitePart (ofQuotient (Quotient.mk _ τ)) = u τ :=
    MeromorphicFunction.finitePart_of_eq_coe (hf τ)
  have hm := (meromorphicAt_ofCusp_iff (inftyDatum N) hF).mp
    (f.meromorphicAt_finitePart (ofCusp (inftyDatum N).cuspOrbit))
  have hs (g : MulAction.stabilizer ((Gamma1 N).map sl2zToPSL2R) (inftyDatum N).cusp) (τ : ℍ) :
      u (g • τ) = u τ := X13ModelWork.CompactDescent.apply_smul_of_mem_map _ hu
        (g : (Gamma1 N).map sl2zToPSL2R).2 τ
  have hw : (inftyDatum N).width = 1 := rfl
  have hiff (k : ℤ) : (u =O[atImInfty] fun τ ↦ Real.exp (2 * Real.pi * (k : ℝ) * τ.im)) ↔
      ((-k : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order (infinityCusp N) f := by
    rw [infinityCusp_eq N, MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp (inftyDatum N) hF]
    simpa only [inftyDatum_scaling N, inv_one, one_smul, hw, div_one] using
      TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension
        (inftyDatum N) k u hs hm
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
  have hnot : ¬ ((-((n : ℤ) - 1) : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order (infinityCusp N) f := by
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
  generalize he : MeromorphicFunction.order (infinityCusp N) f = o at hlow hnot ⊢
  cases o using WithTop.recTopCoe with
  | top => exact absurd le_top hnot
  | coe k =>
    rw [WithTop.coe_le_coe] at hlow hnot
    change -(n : ℤ) ≤ k at hlow
    have hk : k = -(n : ℤ) := by omega
    exact congrArg (fun z : ℤ ↦ (z : WithTop ℤ)) hk

/-- A meromorphic function decaying like the nome vanishes at the cusp at infinity. -/
theorem order_ge_one_at_infty (N : ℕ) [NeZero N]
    {f : MeromorphicFunction (Paper60.Analytic.Curve (Gamma1 N))} {u : ℍ → ℂ}
    (hf : ∀ τ : ℍ, f.finitePart (ofQuotient (Quotient.mk _ τ)) = u τ)
    (hu : MDiff u) (hb : u =O[atImInfty] nome) :
    (1 : WithTop ℤ) ≤ MeromorphicFunction.order (infinityCusp N) f := by
  rw [infinityCusp_eq N, MeromorphicFunction.order_apply]
  refine natCast_le_meromorphicOrderAt_ofCusp (D := inftyDatum N) (n := 1) hf
    (.of_forall fun τ ↦ hu _) ?_
  have hw : (inftyDatum N).width = 1 := rfl
  simp only [inftyDatum_scaling N, inv_one, one_smul, hw, div_one]
  refine hb.norm_right.congr_right (fun τ ↦ ?_)
  simp only [nome, TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, UpperHalfPlane.coe_im,
    Nat.cast_one, mul_one, neg_mul]

end

end Paper60.IndependentWork.CuspNome
