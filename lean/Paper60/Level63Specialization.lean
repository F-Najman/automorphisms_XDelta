import Paper60.Level63ModularIndex
import Paper60.Level63HurwitzBound
import TauCeti.Algebra.CharP.LocalRing
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Tame specialization of the level-63 automorphism group at 127 -/

namespace Paper60.Specialization
open IsLocalRing IsDiscreteValuationRing
noncomputable section

variable {R G : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Group G]

/-- A finite group acting trivially on the residue field and fixing a uniformizer acts
trivially on the whole discrete valuation ring if its order is invertible there. -/
private theorem action_eq_one_of_trivial_residue [Fintype G] (ρ : G →* RingAut R)
    {π : R} (hπ : Irreducible π) (hfix : ∀ g, ρ g π = π)
    (hu : IsUnit (Fintype.card G : R))
    (htriv : ∀ g x, residue R (ρ g x) = residue R x) (g : G) : ρ g = 1 := by
  classical
  let m := (Fintype.card G : R)
  let T (x : R) := ∑ h : G, ρ h x
  have invariant (x : R) : ρ g (T x) = T x := by
    change ρ g (∑ h : G, ρ h x) = _
    rw [map_sum]
    change ∑ h : G, (ρ g * ρ h) x = _
    simp_rw [← map_mul]
    exact Equiv.sum_comp (.mulLeft g) (fun h ↦ ρ h x)
  have residueTrace (x : R) : residue R (T x) = residue R (m * x) := by
    simp [T, m, map_sum, htriv, nsmul_eq_mul]
  have lift (x : R) : π ∣ m * x - T x := by
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub,
      ← residueTrace, sub_self]
  have hd (n : ℕ) (x : R) : π ^ n ∣ ρ g x - x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, hy⟩ := lift x
      obtain ⟨z, hz⟩ := ih y
      apply hu.dvd_mul_left.mp
      change π ^ (n + 1) ∣ m * (ρ g x - x)
      refine ⟨z, ?_⟩
      have hy' := congrArg (ρ g) hy
      change ρ g (m * x - T x) = ρ g (π * y) at hy'
      rw [map_sub, map_mul, invariant, map_mul, hfix] at hy'
      have hm : ρ g m = m := map_natCast _ _
      rw [hm] at hy'
      linear_combination hy' - hy + π * hz
  ext x
  apply sub_eq_zero.mp
  rw [← addVal_eq_top_iff, ENat.eq_top_iff_forall_ge]
  intro n
  have hh := (addVal_le_iff_dvd (R := R)).mpr (hd n x)
  rwa [hπ.addVal_pow] at hh

/-- Faithful tame actions of a finite group on a DVR specialize faithfully if they fix
a uniformizer. The induced map is the canonical residue-field action. -/
theorem injective_residue_action [Finite G] (ρ : G →* RingAut R)
    (hinj : Function.Injective ρ) {π : R} (hπ : Irreducible π) (hfix : ∀ g, ρ g π = π)
    (htame : ¬ ringChar (ResidueField R) ∣ Nat.card G) :
    Function.Injective (ResidueField.mapAut.comp ρ) := by
  classical
  let φ := ResidueField.mapAut.comp ρ
  let H := φ.ker
  let : Fintype H := Fintype.ofFinite H
  have hu : IsUnit (Fintype.card H : R) := by
    apply isUnit_natCast_iff_not_dvd.mpr
    rw [← Nat.card_eq_fintype_card]
    exact fun h ↦ htame (h.trans H.card_subgroup_dvd_card)
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro g hg
  let g' : H := ⟨g, hg⟩
  have ht (h : H) (x : R) : residue R ((ρ.comp H.subtype) h x) = residue R x := by
    have hh := DFunLike.congr_fun (show φ h.val = 1 from h.property) (residue R x)
    exact hh
  have he := action_eq_one_of_trivial_residue (ρ.comp H.subtype) hπ (fun h ↦ hfix h.val) hu ht g'
  exact hinj (he.trans ρ.map_one.symm)

end
end Paper60.Specialization

namespace Paper60.Level63

open TauCeti.RiemannSurface
open scoped Manifold
noncomputable section

/-- The order of the actual automorphism group is prime to the residue characteristic 127. -/
theorem not_dvd_card_coverAut_127 : ¬ 127 ∣ Nat.card CoverAut := by
  obtain ⟨m, hm⟩ := forty_eight_dvd_card_coverAut
  have hlow := curveAutomorphism_lower_bounds.1
  have hhigh := card_coverAut_le_672
  omega

/-- Upon realizing the full group on a vertical DVR fixing a base uniformizer, specialization
at 127 acts faithfully on the function field of the special fiber. -/
theorem injective_coverAut_residue_action {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharP (IsLocalRing.ResidueField R) 127]
    (ρ : CoverAut →* RingAut R) (hinj : Function.Injective ρ)
    {π : R} (hπ : Irreducible π) (hfix : ∀ g, ρ g π = π) :
    Function.Injective (IsLocalRing.ResidueField.mapAut.comp ρ) :=
  Specialization.injective_residue_action ρ hinj hπ hfix (by
    rw [ringChar.eq (IsLocalRing.ResidueField R) 127]
    exact not_dvd_card_coverAut_127)

/-- The covariant action on the actual field is pullback along the inverse biholomorphism. -/
def coverMeromorphicAction : CoverAut →* (CoverField ≃ₐ[ℂ] CoverField) where
  toFun g := MeromorphicFunction.comapAlgEquiv g.symm
  map_one' := AlgEquiv.ext fun _ ↦ MeromorphicFunction.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ MeromorphicFunction.ext fun _ ↦ rfl

theorem coverMeromorphicAction_injective : Function.Injective coverMeromorphicAction := by
  intro g h e
  have : g.symm = h.symm :=
    (MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)).injective e
  exact congrArg Diffeomorph.symm this

variable (S : Subring CoverField)
  (hs : ∀ (g : CoverAut) (x : CoverField), x ∈ S ↔ coverMeromorphicAction g x ∈ S)

/-- Restriction of the actual pullback action to a common invariant integral model. -/
def coverIntegralAction : CoverAut →* RingAut S where
  toFun g := (coverMeromorphicAction g).toRingEquiv.restrict S S (hs g)
  map_one' := RingEquiv.ext fun x ↦ Subtype.ext (by
    change coverMeromorphicAction 1 (x : CoverField) = _
    rw [map_one]; rfl)
  map_mul' g h := RingEquiv.ext fun x ↦ Subtype.ext (by
    change coverMeromorphicAction (g * h) (x : CoverField) = _
    rw [map_mul]; rfl)

/-- The specialization of the actual automorphisms to a vertical DVR is faithful if its
elements and the complex constants generate the full function field. -/
theorem injective_coverAut_specialization [IsDiscreteValuationRing S]
    [CharP (IsLocalRing.ResidueField S) 127]
    (hgen : IntermediateField.adjoin ℂ (S : Set CoverField) = ⊤)
    {π : S} (hπ : Irreducible π) (hc : ∃ c : ℂ, (π : CoverField) = algebraMap ℂ CoverField c) :
    Function.Injective (IsLocalRing.ResidueField.mapAut.comp (coverIntegralAction S hs)) := by
  have hfaith : Function.Injective (coverIntegralAction S hs) := by
    intro g h he
    apply coverMeromorphicAction_injective
    ext1 x
    have hx : x ∈ IntermediateField.adjoin ℂ (S : Set CoverField) := hgen ▸ trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy => exact congrArg Subtype.val (DFunLike.congr_fun he (⟨y, hy⟩ : S))
    | algebraMap c => rw [AlgEquiv.commutes, AlgEquiv.commutes]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | inv y _ hy => rw [map_inv₀, map_inv₀, hy]
    | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]
  apply injective_coverAut_residue_action _ hfaith hπ
  obtain ⟨c, hc⟩ := hc
  intro g
  apply Subtype.ext
  change coverMeromorphicAction g (π : CoverField) = (π : CoverField)
  rw [hc, AlgEquiv.commutes]

/-- It suffices that each of the nine affine coordinates in one projective chart belongs
to the field generated by the vertical local ring and constants. -/
theorem adjoin_vertical_eq_top_of_ratios (s : Fin 9)
    (hr : ∀ i, projectiveRatios CanonicalQExpansion.ratioCoord s i ∈
      IntermediateField.adjoin ℂ (S : Set CoverField)) :
    IntermediateField.adjoin ℂ (S : Set CoverField) = ⊤ := by
  apply top_unique
  rw [← CanonicalQExpansion.projectiveField_eq_top s]
  exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hr i)

section ResidueConstants
variable [IsLocalRing S] (k : Subfield (IsLocalRing.ResidueField S))
  (hk : ∀ c : k, ∃ t : S, (∃ z : ℂ, (t : CoverField) = algebraMap ℂ CoverField z) ∧
    IsLocalRing.residue S t = c)

/-- The residue action fixes each constant admitting a constant lift in the vertical ring. -/
def coverResidueAlgAction : CoverAut →*
    (IsLocalRing.ResidueField S ≃ₐ[k] IsLocalRing.ResidueField S) where
  toFun g := AlgEquiv.ofRingEquiv (f := (IsLocalRing.ResidueField.mapAut.comp
    (coverIntegralAction S hs)) g) (fun c ↦ by
      obtain ⟨t, ⟨z, hz⟩, ht⟩ := hk c
      have hfix : coverIntegralAction S hs g t = t := by
        apply Subtype.ext
        change coverMeromorphicAction g (t : CoverField) = (t : CoverField)
        rw [hz, AlgEquiv.commutes]
      change (IsLocalRing.ResidueField.mapAut (coverIntegralAction S hs g)) (c : _) = c
      rw [← ht]
      exact congrArg (IsLocalRing.residue S) hfix)
  map_one' := AlgEquiv.ext fun x ↦ DFunLike.congr_fun
    ((IsLocalRing.ResidueField.mapAut.comp (coverIntegralAction S hs)).map_one) x
  map_mul' g h := AlgEquiv.ext fun x ↦ DFunLike.congr_fun
    ((IsLocalRing.ResidueField.mapAut.comp (coverIntegralAction S hs)).map_mul g h) x

end ResidueConstants

theorem injective_coverResidueAlgAction [IsDiscreteValuationRing S]
    [CharP (IsLocalRing.ResidueField S) 127] (k : Subfield (IsLocalRing.ResidueField S))
    (hk : ∀ c : k, ∃ t : S, (∃ z : ℂ, (t : CoverField) = algebraMap ℂ CoverField z) ∧
      IsLocalRing.residue S t = c)
    (hgen : IntermediateField.adjoin ℂ (S : Set CoverField) = ⊤)
    {π : S} (hπ : Irreducible π) (hc : ∃ c : ℂ, (π : CoverField) = algebraMap ℂ CoverField c) :
    Function.Injective (coverResidueAlgAction S hs k hk) := by
  intro g h he
  apply injective_coverAut_specialization S hs hgen hπ hc
  exact congrArg AlgEquiv.toRingEquiv he

end
end Paper60.Level63
