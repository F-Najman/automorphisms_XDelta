import CheckIntersectionComplete

/-! # The single-trace version of Proposition 4.1

Cancel the factor two over the rational Tate module before passing
back to the integral module. This also handles coefficient fields of
characteristic two, and preserves the actual local orders throughout.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open TauCeti Paper60.GonalityBridge Paper60.Hecke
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
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Aut" => Analytic.Aut (gammaDelta N Δ)
local notation "pt" => pointDivisor N ℓ Δ hg
variable (ι : ℚbar →ₐ[ℚ] ℂ)

/-- The undoubled formula for the two Hecke translates, with the
geometric intersection number on the Hecke cover. -/
theorem heckeIntersectionNumber_add_crossTrace (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {u v : Aut} {a b : Ga} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v b)
    (hfin : {x : X | ∃ y, y ∈ (pt x).support ∧ v y ∈ (pt (u x)).support}.Finite) :
    (heckeIntersectionNumber N Δ ℓ hg u v : k) +
      tr ((act a⁻¹ * T) * (act b * B)) = 2 * ((ℓ : k) + 1)^2 := by
  obtain ⟨z,hz,he⟩ := mixedHeckeTrace_eq_projection_traces N Δ ℓ hg ι p ℚ_[p] hu hv
  have hc := congrArg Complex.re
    (heckeIntersectionNumber_add_differentialTrace N Δ ℓ hg hs u v hfin)
  have hc' : (heckeIntersectionNumber N Δ ℓ hg u v : ℝ) +
      (intersectionDifferentialSum N Δ ℓ u v).re = 2 * ((ℓ : ℝ) + 1)^2 := by
    rw [Complex.add_re, Complex.natCast_re] at hc
    convert hc using 1
    norm_cast
  have hr : 2 * (heckeIntersectionNumber N Δ ℓ hg u v : ℝ) + (z : ℝ) =
      4 * ((ℓ : ℝ) + 1)^2 := by rw [hz]; linear_combination 2 * hc'
  have hi : 2 * (heckeIntersectionNumber N Δ ℓ hg u v : ℤ) + z =
      4 * ((ℓ : ℤ) + 1)^2 := by exact_mod_cast hr
  have hq := congrArg (Int.castRingHom ℚ_[p]) hi
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, map_natCast,
    Int.coe_castRingHom] at hq
  rw [← he, tateMixedTrace_eq_two_mul] at hq
  obtain ⟨hfinV,hfree⟩ := moduleFinite_and_free_padicInt_tateModule_jH N p Δ
  let t := JH.tateEnd N Δ p (heckeOperatorHAlong ℚbar N Δ ℓ)
  simp only [show intermediateHeckeTate N Δ p ℚ_[p] ⟨ℓ, Fact.out⟩ = t.baseChange ℚ_[p] by rfl,
    show T = t.baseChange k by rfl, intermediateJacobianAutTate, ← LinearMap.baseChange_mul,
    LinearMap.trace_baseChange] at hq ⊢
  let r := fun c : Ga => JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom (JH N Δ) c⁻¹)
  let d := LinearMap.trace ℤ_[p] V
    ((r a⁻¹ * t) * (r b * (r (D (primeDiamond hg)) * t)))
  have ht : (heckeIntersectionNumber N Δ ℓ hg u v : ℤ_[p]) + d = 2 * ((ℓ : ℤ_[p]) + 1)^2 := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    simp only [map_add, map_mul, map_ofNat, map_natCast, map_one, map_pow]
    change 2 * _ + 2 * (algebraMap ℤ_[p] ℚ_[p] d) = _ at hq
    linear_combination hq / 2
  have ht' := congrArg (algebraMap ℤ_[p] k) ht
  simp only [map_add, map_mul, map_ofNat, map_natCast, map_one, map_pow] at ht'
  exact ht'

/-- The arithmetic comparison for the exact sum, even in characteristic two. -/
theorem heckeIntersectionTraceIdentity (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    HeckeIntersectionTraceIdentity N Δ p k ℓ hg ι := by
  intro u v a b hu hv hfin
  dsimp only
  rw [tateMixedTrace_eq_two_mul]
  linear_combination 2 * heckeIntersectionNumber_add_crossTrace N Δ p k ℓ hg ι hs hu hv hfin

#print axioms heckeIntersectionNumber_add_crossTrace
#print axioms heckeIntersectionTraceIdentity

end
end Paper60.OggPort
