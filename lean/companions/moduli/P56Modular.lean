import P56Orbifold

/-! Theorem 5.6 on both sides of the comparison. The proof uses
Proposition 4.1, Lemmas 5.3 and 5.5 and the orbifold lifting criterion. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Criterion

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open Paper60.OneCorrespondence Paper60.SectionThree
open TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Classical

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open NeronModelInfra
variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver Arithmetic.base R.model.toBase

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

variable (ι : Qbar →ₐ[ℚ] ℂ)
local notation "r" => Weighted.realize ι R
local notation "Nor" => Subgroup.normalizer (Analytic.projectiveGroup ΓΔ : Set PSL(2, ℝ))

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)

include hs in
/-- A single good-prime correspondence identity suffices, without a genus
hypothesis and independently of the numerical tests that produced it. -/
theorem modular_of_correspondence {ℓ : ℕ} [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
    (u : CurveAut R) (h : Correspondence R ℓ hg (points R u)) : Modular R ι u := by
  obtain ⟨L⟩ := line_nonempty
  obtain ⟨J⟩ := jMap_nonempty N Δ κ R.model L
  exact modular_of_cusps_orders R ι hs J u
    (lemma53 R hg hs J u.val u.property h)
    (lemma55 R hg hs J u.val u.property h ι)

include hs in
/-- Theorem 5.6 on the geometric base change of the marked rational model. -/
theorem theorem56_marked (h : AdmitsPrime Δ) (u : CurveAut R) : Modular R ι u := by
  obtain ⟨ℓ,hl,hg,ht⟩ := h
  let : Fact ℓ.Prime := ⟨hl⟩
  exact modular_of_correspondence R ι hs hg u (proposition41 R hg hs ht u)

include hs in
theorem theorem56_points (h : AdmitsPrime Δ) (u : CurveAut R) :
    ∃ g : Nor, ∀ x : Pt, r (points R u x) = Analytic.normalizerAut g (r x) :=
  (modular_iff_points R ι h.genus u).mp (theorem56_marked R ι hs h u)

include hs in
/-- Theorem 5.6 on the complex curve. All model choices and the
genus bound are discharged internally. -/
theorem theorem56 (h : AdmitsPrime Δ) (v : Analytic.Aut ΓΔ) : Analytic.IsModular v := by
  let i : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨S⟩ := rationalCurve_nonempty N Δ (Weber.cyclotomicEmbedding N)
  obtain ⟨u,rfl⟩ := (analyticEquiv S i h.genus).surjective v
  obtain ⟨g,hg⟩ := theorem56_marked S i hs h u
  exact ⟨g, analyticAut_eq_of_common_descent N Δ i hg (analyticEquiv_descends S i h.genus u)⟩

include hs in
theorem theorem56_statement : Theorem56 R :=
  fun h => ⟨fun i => theorem56_marked R i hs h, theorem56 hs h⟩

end
end Paper60.Criterion
