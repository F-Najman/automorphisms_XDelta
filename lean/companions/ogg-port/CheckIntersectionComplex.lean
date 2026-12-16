import CheckIntersectionTate
import CheckIntersectionWeil
import CheckTwistedHecke

/-! # The single cross trace on the complex intermediate Jacobian

We use the Weil pairing to keep only the first cross term. Its two
factors are the bare correspondence followed by v, and the same bare
correspondence followed by the positive diamond and then the inverse
of u. Both therefore act through the same two function fields.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped TensorProduct Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "Ja" => JH N Δ
local notation "Jx" => AnalyticPicZero X
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "B" => act (D (primeDiamond hg)) * T
local notation "act₀" => fun a : Ga => JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom Ja a⁻¹)
local notation "T₀" => JH.tateEnd N Δ p (heckeOperatorHAlong ℚbar N Δ ℓ)
local notation "B₀" => JH.tateEnd N Δ p (inverseDiamondHecke Δ hg)
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "Jc" => Pic0 ℂ Fc
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The order of composition reflects the native Hecke normalization. -/
def transposeTarget (u : Aut) : Aut :=
  (analyticDiamond N Δ (goodPrimeDiamondRepresentative N ℓ hg)).trans u.symm

def translatedProjection (v : Aut) : Fc →ₐ[ℂ] Lc :=
  (β).comp (analyticAutComplex N Δ v).toAlgHom

def translatedPicard (v : Aut) : AddMonoid.End Jc :=
  complexHeckePicardFor N Δ ℓ α (translatedProjection N Δ ℓ v)

def heckeCrossPicard (u v : Aut) : AddMonoid.End Jc :=
  translatedPicard N Δ ℓ (transposeTarget N Δ ℓ hg u) * translatedPicard N Δ ℓ v

variable (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : Analytic.Curve (gammaDelta N Δ))
local notation "cmp" => analyticArithmeticPicard N Δ ι x₀
local notation "e" => analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
local notation "aut" => analyticBiholomorphPicZero

theorem transposeTarget_on_arithmetic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {u : Aut} {a : Ga} (hu : AnalyticAutDescends N Δ ι u a) (y : Ja) :
    aut (transposeTarget N Δ ℓ hg u) (picardAction N ℓ Δ hg (cmp y)) =
      cmp ((a⁻¹)⁻¹ • (heckeOperatorHAlong ℚbar N Δ ℓ y)) := by
  unfold transposeTarget
  rw [analyticAutPicard_comp, AddMonoidHom.comp_apply,
    analyticHecke_on_arithmetic N Δ ℓ hg hs,
    analyticDiamond_on_arithmetic N Δ _ _ (goodPrimeDiamondRepresentative_label N ℓ hg)]
  unfold inverseDiamondHecke
  rw [AddMonoidHom.comp_apply, ← diamondHBar_mul, mul_inv_cancel,
    diamondHBar_apply, (diamondAutHBar_mul_and_diamondAutHBar_one N Δ).2, map_one, one_smul]
  exact analyticAutPicard_on_arithmetic N Δ ι x₀ u.symm a⁻¹ (analyticAutDescends_symm N Δ ι hu) _

/-- Both arithmetic pullbacks are transported at once, with the input
of the second action the output of the first on the same Jacobian. -/
theorem heckeCrossPicard_on_arithmetic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {u v : Aut} {a b : Ga} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v b) (y : Ja) :
    heckeCrossPicard N Δ ℓ hg u v (e (cmp y)) =
      e (cmp ((a⁻¹)⁻¹ • (heckeOperatorHAlong ℚbar N Δ ℓ (b⁻¹ • inverseDiamondHecke Δ hg y)))) := by
  let w := transposeTarget N Δ ℓ hg u
  have h (z : Aut) (x : Jx) : translatedPicard N Δ ℓ z (e x) =
      e (aut z (picardAction N ℓ Δ hg x)) :=
    (analyticHecke_postcompose_on_complexPicard N Δ ℓ hg hs x₀ z x).symm
  change translatedPicard N Δ ℓ w (translatedPicard N Δ ℓ v (e (cmp y))) = _
  rw [h, analyticHecke_on_arithmetic N Δ ℓ hg hs, analyticAutPicard_on_arithmetic N Δ ι x₀ v b hv,
    h, show w = transposeTarget N Δ ℓ hg u from rfl, transposeTarget_on_arithmetic N Δ ℓ hg ι x₀ hs hu]

def heckeCrossTateTrace (u v : Aut) : ℤ_[p] :=
  LinearMap.trace ℤ_[p] (TateModule p Jc)
    (TateModule.rep p Jc (AddMonoid.End Jc) (heckeCrossPicard N Δ ℓ hg u v))

theorem mixedHeckeTrace_eq_crossTateTrace (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {u v : Aut} {a b : Ga} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v b) :
    mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹) =
      2 * algebraMap ℤ_[p] k (heckeCrossTateTrace N Δ p ℓ hg u v) := by
  let _ := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).1
  let _ := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  let x : X := Classical.arbitrary X
  let f := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x
  let i : TateModule p Jx ≃ₗ[ℤ_[p]] TateModule p Jc :=
    PeriodTate.tateEquivOfInjective f.toAddMonoidHom f.injective
      (fun z _ => ⟨f.symm z, f.apply_symm_apply z⟩)
  let c := (analyticArithmeticTateEquiv N Δ p ι x).trans i
  rw [tateMixedTrace_eq_two_mul, bareHeckeTate_eq_baseChange, standardHeckeTate_eq_baseChange]
  unfold intermediateJacobianAutTate heckeCrossTateTrace
  simp only [← LinearMap.baseChange_mul]
  congr 1
  apply trace_baseChange_of_intertwines c
  intro y
  apply Subtype.ext
  funext j
  exact heckeCrossPicard_on_arithmetic N Δ ℓ hg ι x hs hu hv ((y : ℕ → Ja) j)

#print axioms transposeTarget_on_arithmetic
#print axioms heckeCrossPicard_on_arithmetic
#print axioms mixedHeckeTrace_eq_crossTateTrace

end
end Paper60.OggPort
