import HeckeDivisor

/-! The ordered degrees of the two analytic Hecke projections. -/

namespace Paper60.Hecke

open CongruenceSubgroup Subgroup Subgroup.CompactifiedQuotient
open TauCeti.Fuchsian TauCeti.RiemannSurface
open scoped MatrixGroups Manifold

noncomputable section

variable (N p : ℕ) [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)

theorem degree_firstProjection (hg : ¬ p ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    degree (firstProjection N p Δ) = p + 1 := by
  rw [coe_compactifiedQuotientFiniteHolomorphicMap, degree_compactifiedQuotientMap]
  exact projective_source_relIndex N p Δ hs Fact.out hg

theorem degree_secondProjection [NeZero N] (hg : ¬ p ∣ N)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) : degree (secondProjection N p Δ hg) = p + 1 := by
  let D := Analytic.projectiveGroup (sourceGroup N p Δ)
  let D' := Analytic.projectiveGroup (targetGroup N p Δ)
  let : (sourceGroup N p Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  let : CompactSpace D.CompactifiedQuotient :=
    (sourceGroup N p Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let : D'.IsFiniteRelIndex (Analytic.projectiveGroup (gammaDelta N Δ)) :=
    projective_target_finiteRelIndex N p Δ
  let e := conjBiholomorph (projective_scale N p Δ (Fact.out : p.Prime).pos
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg))
  obtain ⟨x, y, hxy⟩ := (firstProjection N p Δ).nonconstant
  let a : FiniteHolomorphicMap D.CompactifiedQuotient D'.CompactifiedQuotient :=
    FiniteHolomorphicMap.ofMDifferentiable (e.mdifferentiable (by simp))
      ⟨x, y, fun h ↦ hxy (congrArg (firstProjection N p Δ) (e.injective h))⟩
  let b := compactifiedQuotientFiniteHolomorphicMap (projective_target_le N p Δ)
  have ha : degree a = 1 :=
    degree_eq_one_of_injOn a (x := x) Filter.univ_mem e.injective.injOn fun _ h ↦ e.injective h
  change degree (b.comp a) = _
  rw [degree_comp, ha, mul_one]
  change degree (compactifiedQuotientMap (projective_target_le N p Δ)) = _
  rw [degree_compactifiedQuotientMap]
  exact projective_target_relIndex N p Δ hs Fact.out hg

/-- The good-prime correspondence has bidegree `(p + 1, p + 1)` on the
compactified analytic curve. -/
theorem projection_bidegree [NeZero N] (hg : ¬ p ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (degree (firstProjection N p Δ), degree (secondProjection N p Δ hg)) = (p + 1, p + 1) := by
  rw [degree_firstProjection N p Δ hg hs, degree_secondProjection N p Δ hg hs]

end

end Paper60.Hecke
