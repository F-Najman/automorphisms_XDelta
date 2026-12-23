import WeightedBranches

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weighted

/-- Integer coefficient of a sum of points, including all collisions. -/
theorem sum_points_coeff {I Z : Type} [Fintype I] (f : I → Z) (y : Z) :
    WeilDivisor.coeff (∑ i, WeilDivisor.ofPoint (f i)) y = (Nat.card {i // f i = y} : ℤ) := by
  change (∑ i, WeilDivisor.ofPoint (f i)) y = _
  rw [Finsupp.finsetSum_apply]
  have h (i : I) : WeilDivisor.ofPoint (f i) y = if f i = y then 1 else 0 := by
    split
    · next he => rw [he]; exact WeilDivisor.coeff_ofPoint_self y
    · next he => exact WeilDivisor.coeff_ofPoint_of_ne (Ne.symm he)
  simp only [h, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

local notation "X" => Analytic.Curve ΓΔ

local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

omit [NeZero N] in
theorem finite_branch (hg : ¬ ℓ ∣ N) : Finite (Branch N ℓ Δ) :=
  (Nat.card_pos_iff.mp (by rw [card_branch hg Fact.out]; omega : 0 < Nat.card (Branch N ℓ Δ))).2

/-- The pullback on the first leg is exactly a sum over integral cosets. -/
theorem first_sum (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ)
    [Fintype (Branch N ℓ Δ)] :
    divisorPullback (firstProjection N ℓ Δ) (WeilDivisor.ofPoint (qG z)) =
      ∑ c : Branch N ℓ Δ, WeilDivisor.ofPoint (branch z c) := by
  apply WeilDivisor.ext
  intro y
  rw [coeff_divisorPullback, sum_points_coeff]
  by_cases hy : firstProjection N ℓ Δ y = qG z
  · rw [hy, WeilDivisor.coeff_ofPoint_self, mul_one]
    obtain ⟨c, rfl⟩ := branch_surj hg z y hy
    rw [multiplicity hs]
  · have : IsEmpty {c : Branch N ℓ Δ // branch z c = y} :=
      ⟨fun ⟨c, hc⟩ => hy (hc ▸ branch_first z c)⟩
    rw [WeilDivisor.coeff_ofPoint_of_ne hy, mul_zero]
    simp [Nat.card_eq_fintype_card]

/-- The marked target of an individual branch, with the positive diamond at ℓ. -/
def target (hg : ¬ ℓ ∣ N) (z : ℍ) (c : Branch N ℓ Δ) : X :=
  analyticDiamond N Δ (goodPrimeDiamondRepresentative N ℓ hg)
    (secondProjection N ℓ Δ hg (branch z c))

theorem target_mk (hg : ¬ ℓ ∣ N) (z : ℍ) (g : ΓΔ) :
    target hg z (g : Branch N ℓ Δ) =
      qG ((goodPrimeDiamondRepresentative N ℓ hg).1 •
        (ModularForm.heckeDiagMatrix ℓ • ((g : SL(2, ℤ))⁻¹ • z))) := by
  rw [target, branch_mk, heckeSecondProjection_interior hg, analyticDiamond_ofQuotient]

theorem marked_sum (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ)
    [Fintype (Branch N ℓ Δ)] :
    markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z) =
      ∑ c : Branch N ℓ Δ, WeilDivisor.ofPoint (target hg z c) := by
  rw [markedAnalyticHeckePointDivisor, pointDivisor, correspondencePointDivisor, first_sum hg hs]
  simp only [map_sum, WeilDivisor.pushforward_ofPoint, target]

end Paper60.Weighted
