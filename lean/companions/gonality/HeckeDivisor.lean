import HeckeScaling
import HeckeFibresAnalytic
import HeckePicard

/-! The good-prime correspondence on the actual compactified analytic XΔ(N). -/

namespace Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface Paper60.GonalityBridge
open CongruenceSubgroup Subgroup Subgroup.CompactifiedQuotient Fuchsian
open scoped MatrixGroups Manifold

noncomputable section
variable (N p : ℕ) [NeZero N] [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)

local notation "Γ" => Analytic.projectiveGroup (gammaDelta N Δ)
local notation "D" => Analytic.projectiveGroup (sourceGroup N p Δ)
local notation "D'" => Analytic.projectiveGroup (targetGroup N p Δ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)

omit [NeZero N] [Fact p.Prime] in
theorem projective_source_le : D ≤ Γ := Subgroup.map_mono (show sourceGroup N p Δ ≤ _ from inf_le_left)

private instance sourceFinite : (D).IsFiniteRelIndex Γ := by
  let hsrc : (sourceGroup N p Δ).IsFiniteRelIndex (gammaDelta N Δ) := by
    constructor
    rw [sourceGroup, inf_comm, Subgroup.inf_relIndex_right]
    let : (Gamma0 p).IsFiniteRelIndex (gammaDelta N Δ) := Subgroup.isFiniteRelIndex_of_finiteIndex
    exact Subgroup.relIndex_ne_zero
  exact hsrc.map sl2zToPSL2R
private instance targetFinite : (D').IsFiniteRelIndex Γ := projective_target_finiteRelIndex N p Δ

private instance sourceGroupFiniteIndex : (sourceGroup N p Δ).FiniteIndex := by
  unfold sourceGroup
  infer_instance

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : CompactSpace (D).CompactifiedQuotient :=
  (sourceGroup N p Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

abbrev firstProjection := compactifiedQuotientFiniteHolomorphicMap (projective_source_le N p Δ)
abbrev secondProjection (hg : ¬ p ∣ N) := doubleCosetSecondMap (projective_target_le N p Δ)
  (projective_scale N p Δ (Fact.out : p.Prime).pos ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg))

/-- The good-prime Hecke correspondence evaluated at a point, including ramification
multiplicities in the source fibre. -/
def pointDivisor (hg : ¬ p ∣ N) (P : X) : WeilDivisor X :=
  correspondencePointDivisor (firstProjection N p Δ) (secondProjection N p Δ hg) P

omit [NeZero N] in
theorem pointDivisor_nonneg (hg : ¬ p ∣ N) (P : X) : 0 ≤ pointDivisor N p Δ hg P :=
  correspondencePointDivisor_nonneg _ _ _

omit [NeZero N] in
theorem pointDivisor_degree (hg : ¬ p ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (P : X) :
    WeilDivisor.degree (pointDivisor N p Δ hg P) = (p+1 : ℕ) := by
  have H := degree_doubleCosetPointDivisor (projective_source_le N p Δ) (projective_target_le N p Δ)
    (projective_scale N p Δ (Fact.out : p.Prime).pos ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg)) P
  exact H.trans (congrArg (fun x : ℕ => (x : ℤ)) (projective_source_relIndex N p Δ hs Fact.out hg))

/-- The induced endomorphism of degree-zero divisor classes is pullback along the
forgetful projection followed by pushforward along the other projection. -/
abbrev picardAction (hg : ¬ p ∣ N) := analyticCorrespondencePicZero
  (firstProjection N p Δ) (secondProjection N p Δ hg)

/-- The geometric implication in Proposition 4.1(c), with u and v acting on the
compactified analytic curve. The arithmetic application takes v to be u^σ. -/
theorem correspondence_identity (hg : ¬ p ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (u v : Analytic.Aut (gammaDelta N Δ))
    (hPic : (picardAction N p Δ hg).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero v).comp (picardAction N p Δ hg))
    (hgon : 2 * (p+1) < gonality ℂ (MeromorphicFunction X)) (P : X) :
    pointDivisor N p Δ hg (u P) = WeilDivisor.pushforward v (pointDivisor N p Δ hg P) := by
  apply twisted_correspondence_eq_of_picZero_comp_eq (firstProjection N p Δ) (secondProjection N p Δ hg) u v hPic _ P
  have hdeg := degree_compactifiedQuotientMap (projective_source_le N p Δ)
  change 2 * RiemannSurface.degree (compactifiedQuotientMap (projective_source_le N p Δ)) < _
  rw [hdeg]
  change 2 * (D).relIndex Γ < _
  rwa [projective_source_relIndex N p Δ hs Fact.out hg]

end
end Paper60.Hecke
