import CheckHeckeTranspose
import CheckTateMixedTrace
import Theorems.Thm_ModularCurve_exists_diamondCyclotomicSimilitudePairing_rationalTateModule_jH

/-! # Symmetry of the cross traces of two translated Hecke correspondences

The Weil pairing makes every arithmetic curve automorphism adjoint to its
inverse and the two orders of the degeneracy maps adjoint to each other.
Trace equality over the rational Tate module therefore descends to the
integral Tate module and survives arbitrary scalar extension.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open P2MW.S_ModularCurve_exists_diamondCyclotomicSimilitudePairing_rationalTateModule_jH
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "V" => TateModule p (JH N Δ)
local notation "W" => k ⊗[ℤ_[p]] V
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
variable (hg : ¬ ℓ ∣ N)
local notation "B" => act (D (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace k W


local notation "R" => ℚ_[p] ⊗[ℤ_[p]] V
local notation "actQ" => intermediateJacobianAutTate N Δ p ℚ_[p]
local notation "TQ" => intermediateHeckeTate N Δ p ℚ_[p] ⟨ℓ, Fact.out⟩
local notation "BQ" => actQ (D (primeDiamond hg)) * TQ

/-- Rational Tate Weil pairing for the two orders of the Hecke correspondence.
The construction uses FLT's compatible finite Weil pairings, without inserting
the Fricke involution in the second argument. -/
theorem exists_intermediateTate_weil_adjoint :
    ∃ e : LinearMap.BilinForm ℚ_[p] R, e.SeparatingLeft ∧
      (∀ (a : Ga) (x y : R), e (actQ a x) y = e x (actQ a⁻¹ y)) ∧
      (∀ x y : R, e (TQ x) y = e x (BQ y)) ∧
      (∀ x y : R, e (BQ x) y = e x (TQ y)) := by
  have hfg := KSimJH.presentation_bot N Δ
  let : IsCurveOver ℚbar Fa := by
    obtain ⟨x, hx, hfd⟩ := hfg
    exact AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField hx hfd
  obtain ⟨e, he1, he2, he3, he4, -, he6, he7, he8, -⟩ :=
    Pic0.exists_antisymmWeilPairing.{0,0,0} ℚbar Fa hfg
  have hp : p.Prime := Fact.out
  have hpk (i : ℕ) := pow_pos hp.pos i
  have hdiv : ∀ u : JH N Δ, ∃ v : JH N Δ, (p : ℤ) • v = u := by
    intro u
    obtain ⟨v,hv⟩ := Pic0.exists_nsmul_eq ℚbar Fa hfg p hp.ne_zero u
    exact ⟨v, by rw [natCast_zsmul, hv]⟩
  let E : SimilitudeEngineH.LevelPairing ℚbar p (JH N Δ) :=
    { e := fun i ↦ e (p ^ i)
      pow_eq_one := fun i u v ↦ he1 _ u v (hpk i)
      add_left := fun i u u' v ↦ he2 _ u u' v (hpk i)
      add_right := fun i u v v' ↦ he3 _ u v v' (hpk i)
      compat := fun i u v hu hv ↦ by
        rw [pow_succ p i] at hu hv ⊢
        exact he6 _ _ _ _ (hpk i) hp.pos hu hv }
  refine ⟨E.form, E.form_nondeg_left (E.pair_nondeg_left hdiv
    (fun i u ↦ he4 _ u (hpk i))), ?_, ?_⟩
  · intro a
    rw [show actQ a⁻¹ = (JH.tateEnd N Δ p
      (DistribSMul.toAddMonoidHom (JH N Δ) a)).baseChange ℚ_[p] by
        rw [intermediateJacobianAutTate, inv_inv]]
    refine E.form_baseChange_adjoint _ _ ?_
    intro x y
    apply E.pair_eq_of_forall
    intro i
    let u : JH N Δ := (x : ℕ → JH N Δ) i
    let v : JH N Δ := (y : ℕ → JH N Δ) i
    have hv : ((p ^ i : ℕ) : ℤ) • (a • v) = 0 := by
      change ((p ^ i : ℕ) : ℤ) • (DistribSMul.toAddMonoidHom (JH N Δ) a) v = 0
      rw [← map_zsmul, show ((p ^ i : ℕ) : ℤ) • v = 0 from TateModule.torsion y i, map_zero]
    have h := he7 _ (SemilinearAut.ofAlgAut a⁻¹) u (a • v) (hpk i) (TateModule.torsion x i) hv
    change e (p ^ i) (a⁻¹ • u) (a⁻¹ • (a • v)) = e (p ^ i) u (a • v) at h
    rw [inv_smul_smul] at h
    exact h
  let α := heckeAlphaHBar ℚbar N Δ ℓ
  let β := heckeBetaHBar ℚbar N Δ ℓ
  obtain ⟨h0, hα, hβ, hPD, hfinα, hFIβ, hNα⟩ :=
    (heckeDiamondInputsHAll N Δ).heckeInputsHAlong ℓ Fact.out
  let := hPD
  let := KSimJH.charZero_bot N Δ
  have hfinβ := KSimJH.finiteAlong_of_hom N Δ ℓ β
  have hFIα := AlgebraicCurve.fundamentalIdentityAlong α hα hfinα
    (AlgebraicCurve.separableAlong_of_charZero α hα)
  have hNβ := AlgebraicCurve.normFormulaAlong β hfinβ (AlgebraicCurve.separableAlong_of_charZero β hβ)
  have hmain : TQ = (JH.tateEnd N Δ p (heckePic0HBar hα hβ hFIβ hfinα hNα)).baseChange ℚ_[p] := by
    rw [← heckeOperatorHAlong_eq h0 hα hβ hFIβ hfinα hNα]
    rfl
  have hswap : BQ =
      (JH.tateEnd N Δ p (heckePic0HBarTranspose hα hβ hFIα hfinβ hNβ)).baseChange ℚ_[p] := by
    rw [heckePic0HBarTranspose_eq_inverseDiamondHecke Δ hg hα hβ hFIα hfinβ hNβ, act_diamond]
    let d : AddMonoid.End (JH N Δ) := diamondHBar N Δ (primeDiamond hg)⁻¹
    let t : AddMonoid.End (JH N Δ) := heckeOperatorHAlong ℚbar N Δ ℓ
    change _ = (JH.tateEnd N Δ p (d * t)).baseChange ℚ_[p]
    rw [map_mul, LinearMap.baseChange_mul]
    rfl
  rw [hswap, hmain]
  constructor
  · refine E.form_baseChange_adjoint _ _ ?_
    intro x y
    exact E.pair_eq_of_forall fun i ↦ he8 _ β α hβ hα hFIβ hfinα hNα hFIα hfinβ hNβ
      _ _ _ (hpk i) (TateModule.torsion x i) (TateModule.torsion y i)
  · refine E.form_baseChange_adjoint _ _ ?_
    intro x y
    exact E.pair_eq_of_forall fun i ↦ he8 _ α β hα hβ hFIα hfinβ hNβ hFIβ hfinα hNα
      _ _ _ (hpk i) (TateModule.torsion x i) (TateModule.torsion y i)

#print axioms exists_intermediateTate_weil_adjoint

private theorem trace_eq_of_adjoint {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (e : LinearMap.BilinForm K X) (he : e.SeparatingLeft)
    (F G : Module.End K X) (ha : ∀ x y, e (F x) y = e x (G y)) :
    LinearMap.trace K X F = LinearMap.trace K X G := by
  let φ := e.toDual (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft he)
  have hc : φ.conj F = Module.Dual.transpose G := by
    refine LinearMap.ext fun l ↦ LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := φ.surjective l
    change φ (F (φ.symm (φ x))) y = φ x (G y)
    rw [φ.symm_apply_apply]
    exact ha x y
  rw [← LinearMap.trace_conj' F φ, hc, LinearMap.trace_transpose']

/-- The two cross terms are equal in the order used by `mixedHeckeTrace`.
We first compare rational traces using the Weil pairing. Traces commute
with base change from the finite free integral Tate module, so this holds
also over coefficient fields of positive characteristic. -/
theorem tateMixedTrace_cross_eq (a b : Ga) :
    tr ((act a⁻¹ * T) * (act b * B)) = tr ((T * act b⁻¹) * (B * act a)) := by
  obtain ⟨hfin, hfree⟩ := moduleFinite_and_free_padicInt_tateModule_jH N p Δ
  let trQ := LinearMap.trace ℚ_[p] R
  have h : trQ ((actQ a⁻¹ * TQ) * (actQ b * BQ)) =
      trQ ((TQ * actQ b⁻¹) * (BQ * actQ a)) := by
    obtain ⟨e, he, ha, hT, hB⟩ := exists_intermediateTate_weil_adjoint N Δ p ℓ hg
    apply trace_eq_of_adjoint e he
    intro x y
    change e (actQ a⁻¹ (TQ (actQ b (BQ x)))) y =
      e x (TQ (actQ b⁻¹ (BQ (actQ a y))))
    rw [ha, inv_inv, hT, ha, hB]
  let t := JH.tateEnd N Δ p (heckeOperatorHAlong ℚbar N Δ ℓ)
  simp only [trQ, show TQ = t.baseChange ℚ_[p] by rfl, show T = t.baseChange k by rfl,
    intermediateJacobianAutTate, ← LinearMap.baseChange_mul, LinearMap.trace_baseChange] at h ⊢
  exact congrArg (algebraMap ℤ_[p] k) (IsFractionRing.injective ℤ_[p] ℚ_[p] h)

/-- The mixed trace is twice one cross trace. -/
theorem tateMixedTrace_eq_two_mul (a b : Ga) :
    mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹) =
      2 * tr ((act a⁻¹ * T) * (act b * B)) := by
  rw [mixedHeckeTrace, ← tateMixedTrace_cross_eq N Δ p k ℓ hg a b, two_mul]

#print axioms tateMixedTrace_cross_eq
#print axioms tateMixedTrace_eq_two_mul

end
end Paper60.OggPort
