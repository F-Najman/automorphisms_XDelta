import WeightedArithmetic

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weighted

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open NeronModelInfra

local notation "Qbar" => AlgebraicClosure ℚ

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

local notation "X" => Analytic.Curve ΓΔ

local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ι : Qbar →ₐ[ℚ] ℂ)

variable {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

/-- Analytic realization of the geometric points of the descended curve. -/
def realize : Pt → X := arithmeticPoint N Δ ι ∘ R.points.symm

theorem realize_injective : Function.Injective (realize ι R) :=
  (arithmeticPoint_injective N Δ ι).comp R.points.symm.injective

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

theorem finite_iff {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)
    (x : Pt) : ¬R.OverInfinity J x ↔ ∃ z : ℍ, realize ι R x = qG z := by
  obtain ⟨P, rfl⟩ := R.points.surjective x
  rw [R.overInfinity_iff, isArithmeticCusp_iff N Δ ι, realize, Function.comp_apply,
    Equiv.symm_apply_apply]
  cases arithmeticPoint N Δ ι P with
  | ofCusp c => simp
  | ofQuotient p =>
    obtain ⟨z, rfl⟩ := Quotient.exists_rep p
    exact iff_of_true (by simp) ⟨z, rfl⟩

/-- The arithmetic correspondence transported along the point equivalence. -/
def onPoints (ℓ : ℕ) [Fact ℓ.Prime] : (Pt →₀ ℤ) →+ (Pt →₀ ℤ) :=
  (Finsupp.mapDomain.addMonoidHom R.points).comp
    ((native N ℓ Δ).comp (Finsupp.mapDomain.addMonoidHom R.points.symm))

theorem onPoints_analytic (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x : Pt) (z : ℍ) (hz : realize ι R x = qG z) :
    (onPoints R ℓ (Finsupp.single x 1)).mapDomain (realize ι R) =
      markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain R.points
    (native N ℓ Δ (Finsupp.mapDomain R.points.symm (Finsupp.single x 1)))) = _
  rw [Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
  have h : realize ι R ∘ R.points = arithmeticPoint N Δ ι := by
    funext P
    simp [realize]
  rw [h]
  exact native_analytic ι hg hs _ z hz

theorem onPoints_coeff (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x y : Pt) (z w : ℍ) (hz : realize ι R x = qG z) (hw : realize ι R y = qG w) :
    onPoints R ℓ (Finsupp.single x 1) y =
      (Nat.card {C : Cyclic ℓ z // Nonempty (Isogeny Δ C.val w)} : ℤ) := by
  rw [← Finsupp.mapDomain_apply_of_injective (realize_injective ι R),
    onPoints_analytic ι R hg hs x z hz, hw]
  exact quotient_coefficient hg hs z w

theorem quotient_existsUnique (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x : Pt) (z : ℍ) (hz : realize ι R x = qG z) (C : Cyclic ℓ z) :
    ∃! y : Pt, realize ι R y = secondPoint Δ hg z C := by
  have hr : secondPoint Δ hg z C ∈ Set.range (realize ι R) := by
    by_contra hn
    have h := Finsupp.mapDomain_of_notMem_range (onPoints R ℓ (Finsupp.single x 1)) _ hn
    rw [onPoints_analytic ι R hg hs x z hz] at h
    have := cyclic_finite ℓ z
    have : Nonempty {B : Cyclic ℓ z // secondPoint Δ hg z B = secondPoint Δ hg z C} :=
      ⟨C,rfl⟩
    change WeilDivisor.coeff _ (secondPoint Δ hg z C) = 0 at h
    rw [weighted_coefficient hg hs] at h
    exact (ne_of_gt (Nat.cast_pos.mpr Nat.card_pos)) h
  obtain ⟨y, hy⟩ := hr
  exact ⟨y,hy,fun _ h => realize_injective ι R (h.trans hy.symm)⟩

/-- On the rational curve, every noncuspidal point has its full marked
quotient divisor. The repetition of a point in the sum records its weight. -/
theorem onPoints_sum (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x : Pt) (z : ℍ) (hz : realize ι R x = qG z) :
    ∃ y : Cyclic ℓ z → Pt,
      (∀ C w, realize ι R (y C) = qG w ↔ Nonempty (Isogeny Δ C.val w)) ∧
      onPoints R ℓ (Finsupp.single x 1) = ∑ᶠ C, Finsupp.single (y C) 1 := by
  choose y hy using fun C => (quotient_existsUnique ι R hg hs x z hz C).exists
  refine ⟨y, fun C w => by rw [hy, secondPoint_iff hg hs], ?_⟩
  apply Finsupp.mapDomain_injective (realize_injective ι R)
  have := cyclic_finite ℓ z
  let := Fintype.ofFinite (Cyclic ℓ z)
  rw [onPoints_analytic ι R hg hs x z hz, weighted_sum hg hs,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  change _ = (Finsupp.mapDomain.addMonoidHom (realize ι R)) (∑ C, Finsupp.single (y C) (1 : ℤ))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro C _
  change _ = Finsupp.mapDomain _ (Finsupp.single (y C) (1 : ℤ))
  rw [Finsupp.mapDomain_single, hy]
  rfl

end Paper60.Weighted
