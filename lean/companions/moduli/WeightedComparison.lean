import WeightedElliptic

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

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

local notation "X" => Analytic.Curve ΓΔ

local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

/-- An actual order-ℓ subgroup of the elliptic curve in Weierstrass coordinates. -/
abbrev Cyclic (ℓ : ℕ) (z : ℍ) := Lines ℓ (EC z)

omit [NeZero N] in
def branchEquiv (Δ : Subgroup (ZMod N)ˣ) (hg : ¬ ℓ ∣ N) (z : ℍ) :
    Branch N ℓ Δ ≃ Cyclic ℓ z :=
  (kernelEquiv Δ hg z).trans (mapLines (uniformize z) ℓ)

def firstPoint (Δ : Subgroup (ZMod N)ˣ) (hg : ¬ ℓ ∣ N) (z : ℍ) (C : Cyclic ℓ z) :
    Subgroup.CompactifiedQuotient (Analytic.projectiveGroup (sourceGroup N ℓ Δ)) :=
  branch z ((branchEquiv Δ hg z).symm C)

def secondPoint (Δ : Subgroup (ZMod N)ˣ) (hg : ¬ ℓ ∣ N) (z : ℍ) (C : Cyclic ℓ z) :
    Analytic.Curve (gammaDelta N Δ) :=
  target hg z ((branchEquiv Δ hg z).symm C)

/-- Each summand is an elliptic curve quotient by C, with the entire image marking. -/
theorem secondPoint_spec (hg : ¬ ℓ ∣ N) (z : ℍ) (C : Cyclic ℓ z) :
    ∃ w : ℍ, secondPoint Δ hg z C = qG w ∧ Nonempty (Isogeny Δ C.val w) := by
  obtain ⟨c, rfl⟩ := (branchEquiv Δ hg z).surjective C
  rw [secondPoint, Equiv.symm_apply_apply]
  obtain ⟨w, hw, ⟨f⟩⟩ := target_arrow hg z c
  exact ⟨w, hw, ⟨f.toIsogeny (kernelLine z c)⟩⟩

omit [NeZero N] in
theorem cyclic_card (hg : ¬ ℓ ∣ N) (Δ : Subgroup (ZMod N)ˣ) (z : ℍ) :
    Nat.card (Cyclic ℓ z) = ℓ + 1 :=
  (Nat.card_congr (branchEquiv Δ hg z).symm).trans (card_branch hg Fact.out)

omit [NeZero N] in
theorem cyclic_finite (ℓ : ℕ) [Fact ℓ.Prime] (z : ℍ) : Finite (Cyclic ℓ z) :=
  have := (lines_bound (ℓ := ℓ) z).1
  Finite.of_equiv _ (mapLines (uniformize z) ℓ)

omit [NeZero N] in
/-- Local multiplicity counts exactly the subgroups represented by the same arrow. -/
theorem firstPoint_weight (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (z : ℍ) (C : Cyclic ℓ z) :
    firstProjection N ℓ Δ (firstPoint Δ hg z C) = qG z ∧
    localMultiplicity (firstProjection N ℓ Δ) (firstPoint Δ hg z C) =
      Nat.card {B : Cyclic ℓ z // firstPoint Δ hg z B = firstPoint Δ hg z C} := by
  refine ⟨branch_first _ _, ?_⟩
  let e := branchEquiv Δ hg z
  exact (multiplicity hs z (e.symm C)).symm.trans
    (Nat.card_congr (e.subtypeEquiv (fun c => by
      change branch z c = branch z (e.symm C) ↔ branch z (e.symm (e c)) = branch z (e.symm C)
      rw [Equiv.symm_apply_apply])))

/-- The weighted analytic Hecke divisor on any noncuspidal point equals the
sum over all subgroups of order ℓ of its elliptic curve, including at elliptic points. -/
theorem weighted_sum (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) :
    markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z) =
      ∑ᶠ C : Cyclic ℓ z, WeilDivisor.ofPoint (secondPoint Δ hg z C) := by
  have := finite_branch (Δ := Δ) hg
  have := cyclic_finite ℓ z
  let := Fintype.ofFinite (Branch N ℓ Δ)
  let := Fintype.ofFinite (Cyclic ℓ z)
  rw [marked_sum hg hs, finsum_eq_sum_of_fintype]
  apply Fintype.sum_equiv (branchEquiv Δ hg z)
  intro c
  rw [secondPoint, Equiv.symm_apply_apply]

theorem weighted_coefficient (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) (x : X) :
    WeilDivisor.coeff (markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z)) x =
      (Nat.card {C : Cyclic ℓ z // secondPoint Δ hg z C = x} : ℤ) := by
  have := cyclic_finite ℓ z
  let := Fintype.ofFinite (Cyclic ℓ z)
  rw [weighted_sum hg hs, finsum_eq_sum_of_fintype, sum_points_coeff]

end Paper60.Weighted
