import CheckTateMixedTrace
import CheckTracePositivity
import CheckHeckeCommonComponent
import CheckLevel63HeckeComparison

/-! # The trace branches of the modularity criterion

The arithmetic identities use the actual Hecke and automorphism actions.
The two inputs left on the geometric side are the finite-intersection trace
formula and, only in part (b), a compatible Hermitian realization.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.Hecke
open scoped TensorProduct Matrix

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "conj" => arithmeticAutGaloisConj N Δ


variable (hg : ¬ ℓ ∣ N)
local notation "B" => act (D (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace k W


local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "pt" => pointDivisor N ℓ Δ hg
local notation "mix" => fun a b : Ga =>
  mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹)

variable (ι : ℚbar →ₐ[ℚ] ℂ)

/-- The finite-intersection comparison in the bare convention. Multiplicities
are grouped by their input point. Both traces occur, so the intersection
number is doubled. This is a geometric hypothesis. -/
def FiniteHeckeIntersectionFormula : Prop :=
  ∀ (u v : Aut) (a b : Ga), AnalyticAutDescends N Δ ι u a → AnalyticAutDescends N Δ ι v b →
    ∀ h : {P : X | ∃ Q, Q ∈ (pt P).support ∧ v Q ∈ (pt (u P)).support}.Finite,
      ∃ m : X → ℕ, (∀ P ∈ h.toFinset, 0 < m P) ∧
        mix a b + 2 * ((∑ P ∈ h.toFinset, m P : ℕ) : k) = 4 * ((ℓ : k) + 1)^2

variable (τ : k →+* ℂ)

/-- The finite intersection formula gives an infinite set for the specified pair,
so that the target of the correspondence remains fixed. -/
theorem infinite_of_large_mixed_trace
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    {u v : Aut} {a b : Ga} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v b)
    (hb : 4 * ((ℓ : ℝ) + 1)^2 < (τ (mix a b)).re) :
    {P : X | ∃ Q, Q ∈ (pt P).support ∧ v Q ∈ (pt (u P)).support}.Infinite := by
  intro h
  obtain ⟨m, _, hm⟩ := hint u v a b hu hv h
  let n := ∑ P ∈ h.toFinset, m P
  have he := congrArg (fun z => (τ z).re) hm
  change (τ (mix a b + 2 * (n : k))).re = (τ (4 * ((ℓ : k) + 1)^2)).re at he
  simp only [map_add, map_mul, map_natCast, map_ofNat, pow_two, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im,
    zero_mul, mul_zero, sub_zero, add_zero, map_one] at he
  linarith [show (0 : ℝ) ≤ n by positivity]

theorem analyticAut_modular_of_large_mixed_trace (hsign : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hgen : 2 ≤ Analytic.genus Γ)
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    (hbig : ∀ a : Ga, ∃ b : Ga, 4 * ((ℓ : ℝ) + 1)^2 < (τ (mix a b)).re) :
    ∀ u : Aut, Analytic.IsModular u := by
  apply analyticAut_modular_of_infinite_hecke_intersection N ℓ Δ hg hsign
  intro u
  obtain ⟨a, hu, _⟩ := existsUnique_arithmeticAutDescends N Δ ι hgen u
  obtain ⟨b, hb⟩ := hbig a
  obtain ⟨v, hv⟩ := exists_analyticAutDescends N Δ ι b
  exact ⟨v, infinite_of_large_mixed_trace N Δ p k ℓ hg ι τ hint hu hv hb⟩

variable [IsAlgClosed k]
variable {I C : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
variable (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
local notation "S" => LinearMap.range R.embedding

variable (hne : ℓ ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ)


include R hne hA hs in
/-- Part (a) of the trace argument. The trace of the Tate norm is twice
the sum in the paper. No Rosati positivity is needed here. -/
theorem analyticAut_modular_of_tate_trace [CharZero k] [Fintype C]
    (hsign : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hsmall : Fintype.card C < Analytic.genus Γ - 1)
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    (hbig : 2 * ((ℓ : ℝ) + 1)^2 < (τ (tr (T * B))).re) :
    ∀ u : Aut, Analytic.IsModular u := by
  refine analyticAut_modular_of_large_mixed_trace N Δ p k ℓ hg ι τ hsign (by omega) hint ?_
  intro a
  refine ⟨conj s a, ?_⟩
  have he := tateMixedTrace_of_small N Δ p k ℓ hg κ R hne A hA s hs hsmall a
  dsimp only at he ⊢
  rw [he, map_mul, map_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
  linarith

include R hne hA hs in
/-- Part (b) uses the norm trace on the strong subspace minus that on
the quotient. There is no assumption on the genus contribution of the
quotient. The self-adjoint projector and the adjoints are explicit. -/
theorem analyticAut_modular_of_tate_trace_difference
    (hsign : (-1 : (ZMod N)ˣ) ∈ Δ) (hgen : 2 ≤ Analytic.genus Γ)
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    (E : Module.End k W) (hE : ∀ x, E x ∈ S) (hfix : ∀ x ∈ S, E x = x)
    {J : Type*} [Fintype J] [DecidableEq J] (ρ : Module.End k W →+* Matrix J J ℂ)
    (htr : ∀ F, (ρ F).trace = τ (tr F))
    (hproj : (ρ E)ᴴ = ρ E) (hT : (ρ B)ᴴ = ρ T) (hu : ∀ a : Ga, (ρ (act a))ᴴ = ρ (act a⁻¹))
    (hbig : 2 * ((ℓ : ℝ) + 1)^2 < 2 * (τ (tr (T * B * E))).re - (τ (tr (T * B))).re) :
    ∀ u : Aut, Analytic.IsModular u := by
  refine analyticAut_modular_of_large_mixed_trace N Δ p k ℓ hg ι τ hsign hgen hint ?_
  intro a
  refine ⟨conj s a, ?_⟩
  have he := tateMixedTrace_identity N Δ p k ℓ hg κ R hne A hA s hs E hE hfix a
  have hid : E * E = E := LinearMap.ext fun x => hfix _ (hE x)
  exact lt_of_lt_of_le (by linarith)
    (mixedHeckeTrace_bound τ ρ htr E B T _ _ _ _ hid hproj hT (hu a) (hu (conj s a)) he)

#print axioms infinite_of_large_mixed_trace
#print axioms analyticAut_modular_of_large_mixed_trace
#print axioms analyticAut_modular_of_tate_trace
#print axioms analyticAut_modular_of_tate_trace_difference

end
end Paper60.OggPort
