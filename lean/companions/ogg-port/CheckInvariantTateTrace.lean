import CheckInvariantTrace
import CheckTraceModularity

/-! # The trace difference criterion without a Hermitian projector

Both the bare Hecke operator and its transpose preserve the strong subspace,
as do all automorphisms. Proposition 4.1(b) therefore uses only the adjoint
relations for these operators. The numerical criterion can be stated either
with an arbitrary projector, as in the packet formulas, or with a restriction.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.Hecke
open scoped TensorProduct Matrix

noncomputable section

theorem exists_projection_to_subspace {K Z : Type*} [Field K] [AddCommGroup Z]
    [Module K Z] (L : Submodule K Z) :
    ∃ E : Module.End K Z, (∀ x, E x ∈ L) ∧ (∀ x ∈ L, E x = x) := by
  obtain ⟨r, hr⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  exact ⟨L.subtype.comp r, fun x => (r x).property,
    fun x hx => congrArg L.subtype (LinearMap.congr_fun hr ⟨x, hx⟩)⟩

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
local notation "Aut" => Analytic.Aut Γ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)

variable (ι : ℚbar →ₐ[ℚ] ℂ) (τ : k →+* ℂ)
variable [IsAlgClosed k]
variable {I C : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
variable (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
local notation "S" => LinearMap.range R.embedding

variable (hne : ℓ ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ)

include hg hne hA hs in
omit [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)] in
theorem intermediateHeckeTate_mem_strong_range (x : W) (hx : x ∈ S) : T x ∈ S := by
  have hb := inverseDiamondHecke_mem_strong_range N Δ p k ℓ κ R hg hne A hA s hs x hx
  let d := D (primeDiamond hg)
  have h := tateAut_mem_strong N Δ p k κ R d⁻¹ _ hb
  change (act d⁻¹ * act d) (T x) ∈ S at h
  rw [show act d⁻¹ * act d = 1 from
    by simpa only [inv_inv] using tateAut_mul_inv N Δ p k d⁻¹] at h
  exact h

include hne hA hs in
omit [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)] in
theorem heckeNorm_mem_strong (x : W) (hx : x ∈ S) : (T * B) x ∈ S :=
  intermediateHeckeTate_mem_strong_range N Δ p k ℓ hg κ R hne A hA s hs _
    (inverseDiamondHecke_mem_strong_range N Δ p k ℓ κ R hg hne A hA s hs x hx)

include hne hA hs in
omit [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)] in
/-- The arithmetic estimate only needs intertwining on the strong subspace. -/
theorem tateMixedTrace_bound_of_intertwining
    (E : Module.End k W) (hE : ∀ x, E x ∈ S) (hfix : ∀ x ∈ S, E x = x)
    {J : Type*} [Fintype J] [DecidableEq J] (ρ : Module.End k W →+* Matrix J J ℂ)
    (htr : ∀ F, (ρ F).trace = τ (tr F))
    (hT : (ρ B)ᴴ = ρ T) (hu : ∀ a : Ga, (ρ (act a))ᴴ = ρ (act a⁻¹))
    (a b : Ga) (hcomm : ∀ x ∈ S, (B) (act a x) = act b ((B) x)) :
    2 * (2 * (τ (tr (T * B * E))).re - (τ (tr (T * B))).re) ≤
      (τ (mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹))).re := by
  let X := B * act a + act b * B
  let Y := act a⁻¹ * T + T * act b⁻¹
  have hb := inverseDiamondHecke_mem_strong_range N Δ p k ℓ κ R hg hne A hA s hs
  have ht := intermediateHeckeTate_mem_strong_range N Δ p k ℓ hg κ R hne A hA s hs
  have ha := tateAut_mem_strong N Δ p k κ R
  have hx (x : W) (h : x ∈ S) : X x ∈ S :=
    (S).add_mem (hb _ (ha a _ h)) (ha b _ (hb _ h))
  have hy (x : W) (h : x ∈ S) : Y x ∈ S :=
    (S).add_mem (ha a⁻¹ _ (ht _ h)) (ht _ (ha b⁻¹ _ h))
  have hinv : (1 - E) * (Y * X) * E = 0 := by
    refine LinearMap.ext fun x => ?_
    change Y (X (E x)) - E (Y (X (E x))) = 0
    rw [hfix _ (hy _ (hx _ (hE x))), sub_self]
  exact mixedHeckeTrace_bound_of_invariant τ ρ htr E B T _ _ _ _
    (LinearMap.ext fun x => hfix _ (hE x)) hinv hT (hu a) (hu b)
    (mixedHeckeTrace_identity S E B T _ _ _ _ (tateAut_mul_inv N Δ p k a)
      (by simpa only [inv_inv] using tateAut_mul_inv N Δ p k b⁻¹)
      hE hfix (ha a) (ha a⁻¹) (fun x hx => ht _ (hb x hx)) hcomm)

include hne hA hs in
/-- The arithmetic estimate for the actual Frobenius conjugate. -/
theorem tateMixedTrace_bound
    (E : Module.End k W) (hE : ∀ x, E x ∈ S) (hfix : ∀ x ∈ S, E x = x)
    {J : Type*} [Fintype J] [DecidableEq J] (ρ : Module.End k W →+* Matrix J J ℂ)
    (htr : ∀ F, (ρ F).trace = τ (tr F))
    (hT : (ρ B)ᴴ = ρ T) (hu : ∀ a : Ga, (ρ (act a))ᴴ = ρ (act a⁻¹))
    (a : Ga) :
    let b := conj s a
    2 * (2 * (τ (tr (T * B * E))).re - (τ (tr (T * B))).re) ≤
      (τ (mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹))).re := by
  exact tateMixedTrace_bound_of_intertwining N Δ p k ℓ hg τ κ R hne A hA s hs
    E hE hfix ρ htr hT hu a (conj s a)
    (inverseDiamondHecke_on_strong_range N Δ p k ℓ κ R hg hne A hA s hs a)

include hne hA hs in
/-- Part (b) in the normalization of the packet trace formulas. -/
theorem analyticAut_modular_of_invariant_tate_trace_difference
    (hsign : (-1 : (ZMod N)ˣ) ∈ Δ) (hgen : 2 ≤ Analytic.genus Γ)
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    (E : Module.End k W) (hE : ∀ x, E x ∈ S) (hfix : ∀ x ∈ S, E x = x)
    {J : Type*} [Fintype J] [DecidableEq J] (ρ : Module.End k W →+* Matrix J J ℂ)
    (htr : ∀ F, (ρ F).trace = τ (tr F))
    (hT : (ρ B)ᴴ = ρ T) (hu : ∀ a : Ga, (ρ (act a))ᴴ = ρ (act a⁻¹))
    (hbig : 2 * ((ℓ : ℝ) + 1)^2 < 2 * (τ (tr (T * B * E))).re - (τ (tr (T * B))).re) :
    ∀ u : Aut, Analytic.IsModular u := by
  refine analyticAut_modular_of_large_mixed_trace N Δ p k ℓ hg ι τ hsign hgen hint ?_
  intro a
  exact ⟨conj s a, lt_of_lt_of_le (by linarith)
    (tateMixedTrace_bound N Δ p k ℓ hg τ κ R hne A hA s hs E hE hfix ρ htr hT hu a)⟩

include hne hA hs in
/-- Part (b) stated intrinsically, using the trace of the restriction of
the Hecke norm to the strong subspace. -/
theorem analyticAut_modular_of_restricted_tate_trace_difference
    (hsign : (-1 : (ZMod N)ˣ) ∈ Δ) (hgen : 2 ≤ Analytic.genus Γ)
    (hint : FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι)
    {J : Type*} [Fintype J] [DecidableEq J] (ρ : Module.End k W →+* Matrix J J ℂ)
    (htr : ∀ F, (ρ F).trace = τ (tr F))
    (hT : (ρ B)ᴴ = ρ T) (hu : ∀ a : Ga, (ρ (act a))ᴴ = ρ (act a⁻¹))
    (hbig : 2 * ((ℓ : ℝ) + 1)^2 <
        2 * (τ (LinearMap.trace k S ((T * B : Module.End k W).restrict
          (heckeNorm_mem_strong N Δ p k ℓ hg κ R hne A hA s hs)))).re -
          (τ (tr (T * B))).re) :
    ∀ u : Aut, Analytic.IsModular u := by
  let : Module.Finite k W := finite_arithmeticJacobianTate N Δ p k ι
  obtain ⟨E, hE, hfix⟩ := exists_projection_to_subspace S
  apply analyticAut_modular_of_invariant_tate_trace_difference N Δ p k ℓ hg ι τ κ R hne
    A hA s hs hsign hgen hint E hE hfix ρ htr hT hu
  rw [trace_mul_projector_eq_trace_restrict S _ E hE hfix
    (heckeNorm_mem_strong N Δ p k ℓ hg κ R hne A hA s hs)]
  exact hbig

#print axioms exists_projection_to_subspace
#print axioms intermediateHeckeTate_mem_strong_range
#print axioms heckeNorm_mem_strong
#print axioms tateMixedTrace_bound_of_intertwining
#print axioms tateMixedTrace_bound
#print axioms analyticAut_modular_of_invariant_tate_trace_difference
#print axioms analyticAut_modular_of_restricted_tate_trace_difference

end
end Paper60.OggPort
