import CheckCorrespondenceWeights
import CheckInvariantTateTrace
import CheckFullNormEigen
import CheckMarkedCorrespondence

/-! # The trace tests as identities of Hecke divisors

Keep the target automorphism fixed through the common-component argument.
The first trace criterion uses a single-prime eigenbasis of the whole cusp
space. The second uses the restriction of the norm to the strong part.
Both require an intersection comparison, and the second also uses adjoints.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.Hecke Paper60.GonalityBridge IndependentWork.HeckeInclusion
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold TensorProduct Matrix

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "B" => act (arithmeticDiamond N Δ (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace k W
local notation "conj" => arithmeticAutGaloisConj N Δ
local notation "mix" => fun a b : Ga =>
  mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹)
local notation "mark" => markedAnalyticHeckePointDivisor N Δ ℓ hg
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ι : ℚbar →ₐ[ℚ] ℂ) (τ : k →+* ℂ) (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)

/-- The marked correspondence identity on the compact curve, with the
specific arithmetic pullback of the target in the paper's normalization. -/
def MarkedHeckeIdentity (σ : Gal) (u : Aut) (a : Ga) : Prop :=
  ∃ v : Aut, AnalyticAutDescends N Δ ι v (cyclotomicDiamondConj N Δ κ σ a) ∧
    ∀ P : X, mark (u P) = WeilDivisor.pushforward v (mark P)

theorem markedHeckeIdentity_of_large_mixed_trace
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Aut) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a)
    (hbig : 4 * ((ℓ : ℝ) + 1)^2 < (τ (mix a (conj σ a))).re) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨v, hv⟩ := exists_analyticAutDescends N Δ ι (conj σ a)
  have hi := infinite_of_large_mixed_trace N Δ p k ℓ hg ι τ hint hu hv hbig
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  let : CompactSpace (Analytic.Curve (sourceGroup N ℓ Δ)) :=
    (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let γ := goodPrimeDiamondRepresentative N ℓ hg
  let δ := analyticDiamond N Δ γ
  let w := (δ.symm.trans v).trans δ
  refine ⟨w, ?_, ?_⟩
  · rw [cyclotomicDiamondConj, hσ]
    have hd := goodPrimeDiamondRepresentative_label N ℓ hg
    exact analyticAutDescends_trans N Δ ι
      (analyticAutDescends_trans N Δ ι (analyticInverseDiamond_descends N Δ ι γ _ hd) hv)
      (analyticDiamond_descends N Δ ι γ _ hd)
  intro P
  have he : pointDivisor N ℓ Δ hg (u P) = WeilDivisor.pushforward v (pointDivisor N ℓ Δ hg P) :=
    correspondence_divisor_of_infinite (firstProjection N ℓ Δ) (secondProjection N ℓ Δ hg) u v hi P
  have hw : v.trans δ = δ.trans w := by
    apply Diffeomorph.ext
    intro x
    change δ (v x) = δ (v (δ.symm (δ x)))
    rw [δ.symm_apply_apply]
  unfold markedAnalyticHeckePointDivisor
  rw [he, ← AddMonoidHom.comp_apply, ← WeilDivisor.pushforward_comp,
    ← AddMonoidHom.comp_apply (WeilDivisor.pushforward w), ← WeilDivisor.pushforward_comp]
  exact congrArg (fun f : Aut => WeilDivisor.pushforward f (pointDivisor N ℓ Δ hg P)) hw

variable [IsAlgClosed k]
variable {I C : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
variable (R : PrimitiveJacobianRealization N Δ p k κ I V C)
variable (hne : ℓ ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ)

include τ R hne hA hs in
/-- Proposition 4.1(a) for a Frobenius lift, counting all old copies. -/
theorem markedHeckeIdentity_of_sum_norm_sq [CharZero k] [Fintype C]
    (hsmall : Fintype.card C < Analytic.genus Γ - 1)
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    {L : Type*} [Fintype L] (b : Module.Basis L ℂ (SH Γ)) (eigen : L → ℂ)
    (hb : ∀ i, heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ (b i) = eigen i • b i)
    (hbig : ((ℓ : ℝ) + 1)^2 < ∑ i, ‖eigen i‖ ^ 2)
    (u : Aut) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ s u a := by
  apply markedHeckeIdentity_of_large_mixed_trace N Δ p k ℓ hg ι τ κ hint s
    (levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA s hs) u a hu
  have he := tateMixedTrace_of_small N Δ p k ℓ hg κ R hne A hA s hs hsmall a
  dsimp only at he ⊢
  rw [he, map_mul, map_ofNat, heckeNorm_trace_eq_sum_norm_sq N Δ p k ℓ hg τ b eigen hb]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.ofReal_re]
  linarith

include hne in
/-- Move from a Frobenius element to any lift in Proposition 3.2(c).
The two conjugates need agree only on the strong subspace, even when the
quotient by that subspace is large. -/
theorem inverseDiamondHecke_on_strong_range_of_lift
    (U : NonCMJacobianRealization N Δ p k κ I V C)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (a : Ga) (x : W) (hx : x ∈ LinearMap.range U.embedding) :
    (B) (act a x) = act (conj σ a) ((B) x) := by
  obtain ⟨A₀, t, hA₀, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  have htℓ := levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A₀ hA₀ t ht
  have hker : levelCyclotomicCharacter N κ (σ * t⁻¹) = 1 := by
    rw [map_mul, map_inv, hσ, htℓ, mul_inv_cancel]
  have h := (tate_invariance_and_diamond_on_nonCM N Δ p k κ U (conj t a)).1 _ hker
  rw [show (B) (act a x) = act (conj t a) ((B) x) from inverseDiamondHecke_on_strong_range
    N Δ p k ℓ κ U.toPrimitiveJacobianRealization hg hne A₀ hA₀ t ht a x hx]
  obtain ⟨y, hy⟩ := inverseDiamondHecke_mem_strong_range N Δ p k ℓ κ
    U.toPrimitiveJacobianRealization hg hne A₀ hA₀ t ht x hx
  have he := h y
  rw [arithmeticAutGaloisConj_comp, inv_mul_cancel_right, hy] at he
  exact he.symm

include hne R in
omit [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)] in
/-- Proposition 4.1(b) in terms of the norm difference, for any target
satisfying the strong intertwining relation. -/
theorem markedHeckeIdentity_of_trace_difference
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    (E : Module.End k W) (hE : ∀ x, E x ∈ LinearMap.range R.embedding)
    (hfix : ∀ x ∈ LinearMap.range R.embedding, E x = x)
    {J : Type*} [Fintype J] [DecidableEq J] (ρ : Module.End k W →+* Matrix J J ℂ)
    (htr : ∀ G, (ρ G).trace = τ (tr G))
    (hT : (ρ B)ᴴ = ρ T) (hact : ∀ c : Ga, (ρ (act c))ᴴ = ρ (act c⁻¹))
    (hbig : 2 * ((ℓ : ℝ) + 1)^2 < 2 * (τ (tr (T * B * E))).re - (τ (tr (T * B))).re)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Aut) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a)
    (hcomm : ∀ x ∈ LinearMap.range R.embedding, (B) (act a x) = act (conj σ a) ((B) x)) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨A₀, t, hA₀, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  apply markedHeckeIdentity_of_large_mixed_trace N Δ p k ℓ hg ι τ κ hint σ hσ u a hu
  exact lt_of_lt_of_le (by linarith)
    (tateMixedTrace_bound_of_intertwining N Δ p k ℓ hg τ κ R hne A₀ hA₀ t ht E hE hfix
      ρ htr hT hact a (conj σ a) hcomm)

#print axioms markedHeckeIdentity_of_large_mixed_trace
#print axioms markedHeckeIdentity_of_sum_norm_sq
#print axioms inverseDiamondHecke_on_strong_range_of_lift
#print axioms markedHeckeIdentity_of_trace_difference

end
end Paper60.OggPort
