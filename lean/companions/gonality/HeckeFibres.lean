import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Basic

/-! Effective point divisors of a finite holomorphic correspondence, including at branch values. -/

namespace Paper60.GonalityBridge

open TauCeti AlgebraicGeometry RiemannSurface
open scoped Manifold

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Pull a point back along the first projection with local multiplicities, then push it
forward along the second projection. -/
def correspondencePointDivisor (a b : FiniteHolomorphicMap Y X) (x : X) : WeilDivisor X :=
  WeilDivisor.pushforward b (divisorPullback a (WeilDivisor.ofPoint x))

theorem correspondencePointDivisor_nonneg (a b : FiniteHolomorphicMap Y X) (x : X) :
    0 ≤ correspondencePointDivisor a b x :=
  WeilDivisor.pushforward_nonneg (divisorPullback_nonneg (WeilDivisor.ofPoint_nonneg x) a) b

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

theorem mem_support_correspondencePointDivisor (a b : FiniteHolomorphicMap Y X) (x z : X) :
    z ∈ (correspondencePointDivisor a b x).support ↔ ∃ y, a y = x ∧ b y = z := by
  classical
  let D := divisorPullback a (WeilDivisor.ofPoint x)
  have hD : 0 ≤ D := divisorPullback_nonneg (WeilDivisor.ofPoint_nonneg x) a
  change z ∈ (WeilDivisor.pushforward b D).support ↔ _
  rw [WeilDivisor.mem_support_iff, WeilDivisor.coeff_pushforward]
  have hs (y : Y) : y ∈ D.support ↔ a y = x := by
    change y ∈ (↑D.support : Set Y) ↔ _
    rw [support_divisorPullback]
    by_cases h : a y = x
    · simp [h]
    · simp [h]
  constructor
  · intro hn
    obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨y, (hs y).mp (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨y, hya, hyb⟩
    have hy := (hs y).mpr hya
    have hpos : 0 < WeilDivisor.coeff D y :=
      lt_of_le_of_ne (WeilDivisor.coeff_nonneg hD y)
        (WeilDivisor.mem_support_iff.mp hy).symm
    exact ne_of_gt (lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := WeilDivisor.coeff D)
        (fun i _ ↦ WeilDivisor.coeff_nonneg hD i) (Finset.mem_filter.mpr ⟨hy, hyb⟩)))

/-- A target point appears only in the point divisors of the images of its second fibre. -/
theorem finite_reverse_support_correspondencePointDivisor
    (a b : FiniteHolomorphicMap Y X) (z : X) :
    {x | z ∈ (correspondencePointDivisor a b x).support}.Finite := by
  refine ((b.finite_fiber z).image a).subset ?_
  intro x hx
  obtain ⟨y, h₁, h₂⟩ := (mem_support_correspondencePointDivisor a b x z).mp hx
  exact ⟨y, h₂, h₁⟩

theorem degree_correspondencePointDivisor
    [CompactSpace Y] [T2Space Y] [T2Space X] [PreconnectedSpace X]
    (a b : FiniteHolomorphicMap Y X) (x : X) :
    WeilDivisor.degree (correspondencePointDivisor a b x) = (RiemannSurface.degree a : ℤ) := by
  rw [correspondencePointDivisor, WeilDivisor.degree_pushforward, degree_divisorPullback_ofPoint]

end

end Paper60.GonalityBridge
