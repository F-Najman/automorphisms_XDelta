import CheckIntersectionDerivativeHecke
import CheckIntersectionEvaluationPairs

/-! # Ratios of the derivatives of the two projections

The coordinate of the initial projection serves as the parameter.
For a path of length two, the product of the two resulting derivatives
is precisely the coordinate factor in the evaluation sum.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve ModularCurve Paper60.OggHecke KaehlerDifferential
open Paper60.GonalityBridge Paper60.Hecke Filter TauCeti.RiemannSurface
open scoped Manifold Topology

noncomputable section

private theorem hasDerivAt_ratio {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {y : Y} {f g : Y → ℂ} {p : ℂ → Y} {s d u v c : ℂ}
    (hp : ContinuousAt p s) (hpy : p s = y) (hd : HasDerivAt (f ∘ p) d s)
    (hu : u ≠ 0) (hc : c ≠ 0)
    (hf : HasDerivAt (f ∘ (chartAt ℂ y).symm) (u * c) (chartAt ℂ y y))
    (hg : HasDerivAt (g ∘ (chartAt ℂ y).symm) (v * c) (chartAt ℂ y y)) :
    HasDerivAt (g ∘ p) (v / u * d) s := by
  let e := chartAt ℂ y
  have he : y ∈ e.source := mem_chart_source ℂ y
  have h' : (e ∘ p) s = e y := congrArg e hpy
  have he' : ContinuousAt (e ∘ p) s :=
    (e.continuousAt (show p s ∈ e.source by rwa [hpy])).comp hp
  have h (r : Y → ℂ) : (r ∘ e.symm) ∘ (e ∘ p) =ᶠ[𝓝 s] r ∘ p := by
    filter_upwards [hp.eventually (e.open_source.mem_nhds (show p s ∈ e.source by rwa [hpy]))]
      with z hz
    simp only [Function.comp_apply, e.left_inv hz]
  have hw : HasDerivAt (f ∘ e.symm) (u * c) ((e ∘ p) s) := by rw [h']; exact hf
  have hv := HasDerivAt.of_comp_left he' hw hd (mul_ne_zero hu hc) (h f)
  rw [show v / u * d = v * c * (d / (u * c)) by field_simp]
  exact (hg.comp_of_eq s hv h'.symm).congr_of_eventuallyEq (h g).symm

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} {ℓ : ℕ} [Fact ℓ.Prime]
   {hg : ¬ ℓ ∣ N}

local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "I" => complexHecke_isIntegral N Δ ℓ
local notation "P" => heckeSourcePoint N Δ ℓ hg
local notation "C" => heckeBaseCoord N Δ
local notation "topPt" => Place ℂ Lc
local notation "basePt" => Place ℂ Fc

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

theorem HeckeDerivative.ratio {w : topPt} {φ ψ : Fc →ₐ[ℂ] Lc} {r k : Y → X}
    (hr : HeckeDerivative N Δ ℓ hg w φ r) (hk : HeckeDerivative N Δ ℓ hg w ψ k)
    (hw : w ∈ heckeSourceInterior N Δ ℓ) (hu : Place.ramificationIndexAlong φ w = 1)
    {x : basePt} (hx : Place.restrictAlong φ (I φ) w = x)
    {p : ℂ → Y} {s d : ℂ} (hp : ContinuousAt p s) (hpw : p s = P w)
    (hd : HasDerivAt (C x ∘ r ∘ p) d s) :
    let y := Place.restrictAlong ψ (I ψ) w
    HasDerivAt (C y ∘ k ∘ p)
      (value w (Differential.pullbackAlong ψ y.dCoord) /
       value w (Differential.pullbackAlong φ x.dCoord) * d) s := by
  subst x
  have hne := (unramified_dCoord (intermediateFourierFieldGenerators N Δ).2
    φ (I φ) (complexHecke_finiteAlong N Δ ℓ φ) _ w rfl hu).2.2.2
  obtain ⟨ha, _, hc⟩ := heckeSourceCoord_simple N Δ ℓ hg w hw
  have he := mem_chart_source ℂ (P w)
  have he₁ := (chartAt ℂ (P w)).continuousAt_symm ((chartAt ℂ (P w)).map_source he)
  have he₂ := (chartAt ℂ (P w)).left_inv he
  have h := ha.differentiableAt.hasDerivAt
  exact hasDerivAt_ratio (f := C _ ∘ r) (g := C _ ∘ k) hp hpw hd hne hc
    (hr he₁ he₂ h) (hk he₁ he₂ h)

theorem pairTerm_of_branches {w z : topPt} {φ ψ η θ : Fc →ₐ[ℂ] Lc} {r k m n : Y → X}
    (hr : HeckeDerivative N Δ ℓ hg w φ r) (hk : HeckeDerivative N Δ ℓ hg w ψ k)
    (hm : HeckeDerivative N Δ ℓ hg z η m) (hn : HeckeDerivative N Δ ℓ hg z θ n)
    (hw : w ∈ heckeSourceInterior N Δ ℓ) (hz : z ∈ heckeSourceInterior N Δ ℓ)
    (hu : Place.ramificationIndexAlong φ w = 1) (hv : Place.ramificationIndexAlong η z = 1)
    {x : basePt} (hx : Place.restrictAlong φ (I φ) w = x)
    (hy : Place.restrictAlong η (I η) z = Place.restrictAlong ψ (I ψ) w)
    {p q : ℂ → Y} {s : ℂ} (hp : ContinuousAt p s) (hpw : p s = P w)
    (hq : ContinuousAt q s) (hqz : q s = P z)
    (hd : HasDerivAt (C x ∘ r ∘ p) 1 s) (he : m ∘ q =ᶠ[𝓝 s] k ∘ p) (ω : Ω[Fc⁄ℂ]) :
    let t := Place.restrictAlong θ (I θ) z
    pairTerm φ ψ (I ψ) η θ (I θ) x w z ω = value t ω * deriv (C t ∘ n ∘ q) s := by
  have h₁ := hr.ratio hk hw hu hx hp hpw hd
  dsimp only at h₁
  rw [mul_one] at h₁
  have h₂ := hm.ratio hn hz hv hy hq hqz (h₁.congr_of_eventuallyEq (he.fun_comp _))
  dsimp only [pairTerm]
  rw [h₂.deriv, mul_assoc]

theorem pairTerm_of_lift {w z : topPt} {φ ψ η θ : Fc →ₐ[ℂ] Lc} {r k m n : Y → X}
    (hr : HeckeDerivative N Δ ℓ hg w φ r) (hk : HeckeDerivative N Δ ℓ hg w ψ k)
    (hm : HeckeDerivative N Δ ℓ hg z η m) (hn : HeckeDerivative N Δ ℓ hg z θ n)
    (hw : w ∈ heckeSourceInterior N Δ ℓ) (hz : z ∈ heckeSourceInterior N Δ ℓ)
    {x : basePt} (hu : UnramifiedPair φ ψ (I φ) (I ψ) η θ (I η) x)
    (hx : w ∈ Place.fiberAlong φ (I φ) x)
    (hy : z ∈ Place.fiberAlong η (I η) (Place.restrictAlong ψ (I ψ) w))
    {p : ℂ → Y} (hp : ContinuousAt p (chartAt ℂ (P z) (P z)))
    (hpw : p (chartAt ℂ (P z) (P z)) = P w)
    (he : k ∘ p =ᶠ[𝓝 (chartAt ℂ (P z) (P z))] m ∘ (chartAt ℂ (P z)).symm) (ω : Ω[Fc⁄ℂ]) :
    let t := Place.restrictAlong θ (I θ) z
    let s := chartAt ℂ (P z) (P z)
    let den := deriv (C x ∘ r ∘ p) s
    let num := deriv (C t ∘ n ∘ (chartAt ℂ (P z)).symm) s
    den ≠ 0 ∧ num ≠ 0 ∧
      pairTerm φ ψ (I ψ) η θ (I θ) x w z ω = value t ω * num / den := by
  have h₁ := Place.mem_fiberAlong.mp hx
  have h₂ := Place.mem_fiberAlong.mp hy
  subst x
  have hne (δ : Fc →ₐ[ℂ] Lc) (W : topPt) (e : Place.ramificationIndexAlong δ W = 1) :
      value W (Differential.pullbackAlong δ (Place.restrictAlong δ (I δ) W).dCoord) ≠ 0 :=
    (unramified_dCoord (intermediateFourierFieldGenerators N Δ).2
      δ (I δ) (complexHecke_finiteAlong N Δ ℓ δ) _ W rfl e).2.2.2
  have hφ := hne φ w (hu.first w hx)
  have hψ := hne ψ w (hu.second w hx)
  have hη := hne η z (hu.third w hx z hy)
  have hθ := hne θ z (hu.fourth w hx z hy)
  obtain ⟨ha, _, hc⟩ := heckeSourceCoord_simple N Δ ℓ hg z hz
  have he₁ := mem_chart_source ℂ (P z)
  have hq := (chartAt ℂ (P z)).continuousAt_symm ((chartAt ℂ (P z)).map_source he₁)
  have hqz := (chartAt ℂ (P z)).left_inv he₁
  have hd := ha.differentiableAt.hasDerivAt
  have hm' := hm hq hqz hd
  have hn' := hn hq hqz hd
  dsimp only at hm' hn'
  rw [h₂] at hm' hη
  have hr' := hk.ratio hr hw (hu.second w hx) rfl hp hpw
    (hm'.congr_of_eventuallyEq (he.fun_comp _))
  dsimp only at hr'
  dsimp only [pairTerm]
  rw [hr'.deriv, hn'.deriv]
  refine ⟨mul_ne_zero (div_ne_zero hφ hψ) (mul_ne_zero hη hc), mul_ne_zero hθ hc, ?_⟩
  field_simp

#print axioms pairTerm_of_lift
#print axioms HeckeDerivative.ratio
#print axioms pairTerm_of_branches

end
end Paper60.OggPort.Cauchy
