import WeightedLattice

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

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH image_orb mem_orb_self)
open private modularLatticeScale modularLatticeScale_mul modularLatticeScale_ne_zero
  from CheckPaper60DiamondNormalization

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

/-- A rational isomorphism of marked elliptic curves, represented on complex points. -/
structure MarkedIso (Δ : Subgroup (ZMod N)ˣ) (z w : ℍ) where
  equiv : EC z ≃ₗ[ℤ] EC w
  rational : Rational (z := z) (w := w) equiv.toLinearMap.toAddMonoidHom
  marked : equiv '' (marking Δ z).val = (marking Δ w).val

theorem scalar_ne {z w : ℍ} {f : EC z →+ EC w} (hs : Function.Surjective f)
    {r : ℂ} (h : ∀ x, f (point z x) = point w (r*x)) : r ≠ 0 := by
  intro hr
  obtain ⟨y, hy⟩ := hs (point w (1 / (2 : ℂ)))
  obtain ⟨x, rfl⟩ := point_surj z y
  change f (point z x) = _ at hy
  rw [h, hr, zero_mul] at hy
  have he := point_order w 2
  norm_num only [Nat.cast_ofNat] at he
  rw [← hy, show point w 0 = 0 from (pair w).toPoint_zero _, addOrderOf_zero] at he
  omega

theorem mark_generator_mem (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {z : ℍ} {γ : SL(2, ℤ)} (h : generator N z γ ∈ (marks Δ z).val) :
    γ ∈ ΓΔ := by
  obtain ⟨d,hd,he⟩ := h
  have hd' : d ∈ Δ := (sup_le le_rfl (Subgroup.zpowers_le.mpr hs)) hd
  rw [← natCast_zsmul] at he
  have hc := (generator_horizontal N z γ).mp
    (Submodule.mem_span_singleton.mpr ⟨_, he.symm⟩)
  have he' : (γ 1 1 : ℤ) • normalizedMark N z =
      ((d : ZMod N).val : ℤ) • normalizedMark N z :=
    (modularTorusMap_mark N hc z).symm.trans he
  have hh : (N : ℤ) ∣ γ 1 1 - ((d : ZMod N).val : ℤ) := by
    have hu := addOrderOf_dvd_iff_zsmul_eq_zero.mpr
      (show (γ 1 1 - ((d : ZMod N).val : ℤ)) • normalizedMark N z = 0 by
        rw [sub_zsmul, he', add_neg_cancel])
    rwa [normalizedMark_addOrderOf] at hu
  refine mem_gammaDelta_iff.mpr ⟨hc, d, hd', ?_⟩
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mpr hh

theorem MarkedIso.matrix (hs : (-1 : (ZMod N)ˣ) ∈ Δ) {z w : ℍ} (e : MarkedIso Δ w z) :
    ∃ γ : ΓΔ, γ.val • z = w ∧
      ∀ x, e.equiv (point w x) = point z (((γ.val 1 0 : ℂ)*z + γ.val 1 1)*x) := by
  obtain ⟨r, hr⟩ := scalar_of_rational e.rational
  have hn := scalar_ne (f := e.equiv.toLinearMap.toAddMonoidHom) e.equiv.surjective hr
  have hi (x : ℂ) : x ∈ (pair w).lattice ↔ r * x ∈ (pair z).lattice := by
    rw [← point_zero, ← point_zero, ← hr]
    exact (map_eq_zero_iff _ e.equiv.injective).symm
  obtain ⟨γ, hw, hγ⟩ := lattice_matrix z w r hn hi
  subst w
  have ht : generator N z γ ∈ (marks Δ z).val := by
    have hm : e.equiv (point (γ • z) (1 / (N : ℂ))) ∈ (marking Δ z).val := by
      rw [← e.marked]
      refine ⟨_, mem_orb_self Δ ?_, rfl⟩
      simpa only [point_order] using addOrderOf_nsmul_eq_zero (point (γ • z) (1 / (N : ℂ)))
    have hh : uniformize z (generator N z γ) ∈ (uniformize z '' (marks Δ z).val) := by
      rw [uniformize_marks]
      have he : e.equiv (point (γ • z) (1 / (N : ℂ))) =
          point z (r * (1 / (N : ℂ))) := hr _
      rw [he, hγ] at hm
      change uniformize z (torusPoint z (((γ 1 0 : ℂ)*z+γ 1 1) * (1 / (N : ℂ)))) ∈ _
      rw [uniformize_mk]
      exact hm
    obtain ⟨x, hx, ex⟩ := hh
    exact (uniformize z).injective ex ▸ hx
  exact ⟨⟨γ,mark_generator_mem hs ht⟩, rfl, fun x => by rw [← hγ]; exact hr x⟩

def changeIso (g : ΓΔ) (z : ℍ) : MarkedIso Δ (g.val • z) z := by
  let e := (uniformize (g.val • z)).symm.trans ((modularTorusEquiv g.val z).trans (uniformize z))
  have he (x : normalizedTorus (g.val • z)) :
      e (uniformize _ x) = uniformize z (modularTorusEquiv g.val z x) := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine ⟨e, rational_of_scalar _ (modularLatticeScale g.val z) ?_, ?_⟩
  · intro x
    change e (point (g.val • z) x) = _
    rw [← uniformize_mk, he]
    exact uniformize_mk z _
  · rw [← uniformize_marks, ← uniformize_marks Δ z, ← marks_change g z, Set.image_image,
      Set.image_image]
    simp only [he]

/-- Equality in the analytic interior is precisely isomorphism of the marked pairs.
The criterion also applies to the two exceptional j-values. -/
theorem eq_iff_markedIso (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (w z : ℍ) :
    qG w = qG z ↔ Nonempty (MarkedIso Δ w z) := by
  constructor
  · intro he
    obtain ⟨g, hg, rfl⟩ := (ΓΔ).orbitRel_map_sl2zToPSL2R_iff.mp
      (Quotient.exact (ofQuotient_injective he))
    exact ⟨changeIso ⟨g,hg⟩ z⟩
  · rintro ⟨e⟩
    obtain ⟨g, hg, -⟩ := e.matrix hs
    exact congrArg ofQuotient (Quotient.sound
      ((ΓΔ).orbitRel_map_sl2zToPSL2R_iff.mpr ⟨g.val, g.property, hg⟩))

end Paper60.Weighted
