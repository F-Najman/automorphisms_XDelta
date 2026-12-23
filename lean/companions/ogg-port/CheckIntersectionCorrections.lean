import CheckIntersectionResidue
import CheckIntersectionEvaluationPairs
import CheckIntersectionProjections
import HeckeBidegree

/-! # The correction terms in the Cauchy calculation

At a moving pole passing through an evaluation place, the correction is
the value of a regular differential times two changes of local coordinate.
Their total is computed here, for both directions at once. The result is
independent of how the source points are labelled.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti.RiemannSurface

noncomputable section

section Pairs

variable {F L S : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [Field L] [Algebra ℂ L] [IsCurveOver ℂ L]

/-- The polar parts supported on the two-step paths starting at the frame. -/
def pathPoles {n : ℕ} (f : Frame ℂ F n) (point : Place ℂ L → S)
    (φ ψ : F →ₐ[ℂ] L) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (η θ : F →ₐ[ℂ] L) (hη : η.toRingHom.IsIntegral) (hθ : θ.toRingHom.IsIntegral) :
    S →₀ ℂ :=
  ∑ i, ∑ w ∈ Place.fiberAlong φ hφ (f.point i),
    ∑ z ∈ Place.fiberAlong η hη (Place.restrictAlong ψ hψ w),
      Finsupp.single (point z) (pairTerm φ ψ hψ η θ hθ (f.point i) w z (f.basis i))

theorem total_pathPoles {n : ℕ} (f : Frame ℂ F n) (point : Place ℂ L → S)
    (hfg : ∃ t : F, Transcendental ℂ t ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
    (φ ψ : F →ₐ[ℂ] L) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong ℂ φ) (hfψ : FiniteAlong ℂ ψ)
    (η θ : F →ₐ[ℂ] L) (hη : η.toRingHom.IsIntegral) (hθ : θ.toRingHom.IsIntegral)
    (hfη : FiniteAlong ℂ η) (hfθ : FiniteAlong ℂ θ)
    (hun : ∀ i, UnramifiedPair φ ψ hφ hψ η θ hη (f.point i)) :
    total (pathPoles f point φ ψ hφ hψ η θ hη hθ) =
      LinearMap.trace ℂ _
        (regularDifferentialCorrespondence F L hfg φ ψ hφ hψ hfψ *
          regularDifferentialCorrespondence F L hfg η θ hη hθ hfθ) := by
  rw [f.trace_correspondence_mul_triple hfg φ ψ hφ hψ hfφ hfψ η θ hη hθ hfη hfθ hun]
  simp only [pathPoles, map_sum, total_single]

end Pairs

open TauCeti
open scoped Manifold

local notation "ℚbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "a" => firstProjection N ℓ Δ
local notation "b" => secondProjection N ℓ Δ hg
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ
local notation "A" => firstTranslatedProjection N Δ ℓ
local notation "B" => translatedProjection N Δ ℓ
local notation "I" => complexHecke_isIntegral N Δ ℓ
local notation "fin" => complexHecke_finiteAlong N Δ ℓ
local notation "g" => AlgebraicCurve.genus ℂ Fc
local notation "hfg" => (intermediateFourierFieldGenerators N Δ).2
local notation "topPt" => AlgebraicCurve.Place ℂ Lc
local notation "basePt" => AlgebraicCurve.Place ℂ Fc

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := hfg
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : HasCanonicalDivisor (K := ℂ) (F := Fc) := by
  obtain ⟨x, hx, hfd⟩ := hfg
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  exact hasCanonicalDivisor_of_isCurveOver

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : CompactSpace Y := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  exact (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- All four maps are unramified on the paths needed in either order. -/
def GoodFrame (u v : Aut) (f : Frame ℂ Fc g) : Prop :=
  (∀ i, UnramifiedPair β α (I β) (I α) (A u) (B v) (I (A u)) (f.point i)) ∧
  (∀ i, UnramifiedPair α β (I α) (I β) (B v) (A u) (I (B v)) (f.point i))

theorem exists_goodFrame (u v : Aut) (s : Finset basePt) :
    ∃ f : Frame ℂ Fc g, (∀ i, f.point i ∉ s) ∧ GoodFrame N Δ ℓ u v f := by
  exact exists_frame_unramified_pairs hfg β α (I β) (I α) (fin β) (fin α)
    (A u) (B v) (I (A u)) (I (B v)) (fin (A u)) (fin (B v)) s

/-- The positive corrections at the evaluation points and the two
negative contributions of the fixed pole o. -/
def corrections (u v : Aut) (f : Frame ℂ Fc g) (point : topPt → Y) (o : X) : Y →₀ ℂ :=
  pathPoles f point β α (I β) (I α) (A u) (B v) (I (A u)) (I (B v)) +
  pathPoles f point α β (I α) (I β) (B v) (A u) (I (B v)) (I (A u)) -
  ((ℓ : ℂ) + 1) • (fibrePoles a (u⁻¹ o) + fibrePoles b (v⁻¹ o))

theorem total_corrections (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (u v : Aut) (f : Frame ℂ Fc g) (point : topPt → Y) (o : X)
    (hf : GoodFrame N Δ ℓ u v f) :
    total (corrections N Δ ℓ hg u v f point o) =
      intersectionDifferentialSum N Δ ℓ u v - 2 * ((ℓ : ℂ) + 1)^2 := by
  rw [corrections, map_sub, map_add, map_smul, map_add, total_fibrePoles, total_fibrePoles,
    degree_firstProjection N ℓ Δ hg hs, degree_secondProjection N ℓ Δ hg hs,
    total_pathPoles f point hfg β α (I β) (I α) (fin β) (fin α)
      (A u) (B v) (I (A u)) (I (B v)) (fin (A u)) (fin (B v)) hf.1,
    total_pathPoles f point hfg α β (I α) (I β) (fin α) (fin β)
      (B v) (A u) (I (B v)) (I (A u)) (fin (B v)) (fin (A u)) hf.2]
  congr 1
  push_cast
  rw [smul_eq_mul]
  ring


/-- Local expansions on the Hecke cover suffice for the integral
intersection identity. In particular there is no ℓ-adic hypothesis. -/
theorem heckeIntersectionNumber_of_expansion
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (u v : Aut) (f : Frame ℂ Fc g) (point : topPt → Y) (o : X)
    (hf : GoodFrame N Δ ℓ u v f)
    (hfib : {x : X | ∃ y, y ∈ (pointDivisor N ℓ Δ hg x).support ∧
        v y ∈ (pointDivisor N ℓ Δ hg (u x)).support}.Finite)
    (ω : OneForm Y) (hω : HasIncidenceExpansion a b (u ∘ a) (v ∘ b) ω
      (corrections N Δ ℓ hg u v f point o)) :
    (heckeIntersectionNumber N Δ ℓ hg u v : ℂ) +
        intersectionDifferentialSum N Δ ℓ u v = 2 * ((ℓ : ℂ) + 1)^2 := by
  have hc : {t : Y | ∃ y, a y = u (a t) ∧ b y = v (b t)}.Finite := by
    refine (hfib.preimage' (f := a) (fun x _ => (a).finite_fiber x)).subset ?_
    intro z hz
    exact ⟨b z, (mem_support_correspondencePointDivisor a b _ _).mpr ⟨z, rfl, rfl⟩,
      (mem_support_correspondencePointDivisor a b _ _).mpr hz⟩
  have h := hω.sum (u.mdifferentiable (by simp)) (v.mdifferentiable (by simp)) hc
  rw [total_corrections N Δ ℓ hg hs u v f point o hf, ← add_sub_assoc, sub_eq_zero] at h
  exact h

theorem finiteHeckeIntersectionFormula_of_expansions
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (point : topPt → Y)
    (h : ∀ (u v : Aut), {x : X | ∃ y, y ∈ (pointDivisor N ℓ Δ hg x).support ∧
        v y ∈ (pointDivisor N ℓ Δ hg (u x)).support}.Finite →
      ∃ (f : Frame ℂ Fc g) (o : X) (ω : OneForm Y), GoodFrame N Δ ℓ u v f ∧
        HasIncidenceExpansion a b (u ∘ a) (v ∘ b) ω (corrections N Δ ℓ hg u v f point o))
    (ι : ℚbar →ₐ[ℚ] ℂ) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k] :
    FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι := by
  apply finiteHeckeIntersectionFormula_of_projection_traces
  intro u v hfib
  obtain ⟨f, o, ω, hf, hω⟩ := h u v hfib
  have he := heckeIntersectionNumber_of_expansion N Δ ℓ hg hs u v f point o hf hfib ω hω
  have hr := congrArg Complex.re he
  rw [Complex.add_re, Complex.natCast_re] at hr
  convert hr using 1
  norm_cast

#print axioms heckeIntersectionNumber_of_expansion
#print axioms finiteHeckeIntersectionFormula_of_expansions

#print axioms total_pathPoles
#print axioms exists_goodFrame
#print axioms total_corrections

end
end Paper60.OggPort.Cauchy
