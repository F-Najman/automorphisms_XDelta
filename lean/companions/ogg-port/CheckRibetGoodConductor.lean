import CheckRibetInertia
import TauCeti.FieldTheory.Galois.GaloisClosure

/-! # The finite fields cut out by a CM character are unramified away from Np

Inertia fixes the given field and all its conjugates, since the unramified
condition holds at every extension of the valuation. Restrict inertia to
the normal closure, then descend the discriminant bound to the given field.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.IdealCharacters NumberField TauCeti HeckeRing.GL2
open scoped NumberField Pointwise

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

private theorem mem_inertia_iff (A : ValuationSubring ℚbar) (s : Gal) :
    s ∈ A.inertiaSubgroupIn ℚ ↔
      s • A = A ∧ ∀ x ∈ A, s x - x ∈ A.nonunits := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d.property, fun x hx => ?_⟩
    let a : A := ⟨x,hx⟩
    have hr : d • IsLocalRing.residue A a = IsLocalRing.residue A a :=
      DFunLike.congr_fun (MonoidHom.mem_ker.mp hd) _
    rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff] at hr
    exact hr
  · rintro ⟨hs,h⟩
    let d : A.decompositionSubgroup ℚ := ⟨s,hs⟩
    refine ⟨d, ?_, rfl⟩
    change MulSemiringAction.toRingAut (A.decompositionSubgroup ℚ)
      (IsLocalRing.ResidueField A) d = 1
    ext x
    obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective x
    change d • IsLocalRing.residue A a = IsLocalRing.residue A a
    rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    exact h a a.property

private theorem nonunits_conj (A : ValuationSubring ℚbar) (t : Gal) (x : ℚbar) :
    x ∈ (t • A).nonunits ↔ t⁻¹ x ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
    map_inv₀, map_eq_zero_iff _ (AlgEquiv.injective _)]

private theorem inertia_conj {A : ValuationSubring ℚbar} {s : Gal}
    (hs : s ∈ A.inertiaSubgroupIn ℚ) (t : Gal) :
    t * s * t⁻¹ ∈ (t • A).inertiaSubgroupIn ℚ := by
  obtain ⟨hd,h⟩ := (mem_inertia_iff _ _).mp hs
  refine (mem_inertia_iff _ _).mpr ⟨by rw [mul_smul, inv_smul_smul, mul_smul, hd], ?_⟩
  intro x hx
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def] at hx
  rw [nonunits_conj, map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  rw [← AlgEquiv.mul_apply t⁻¹ t, inv_mul_cancel, AlgEquiv.one_apply]
  exact h (t⁻¹ x) hx

/-- Triviality on the image of the field at all valuations over ℓ suffices,
including when the number field is not Galois over the rationals. -/
theorem not_dvd_discr_of_trivial_absolute_inertia {L : Type} [Field L] [NumberField L]
    (j : L →ₐ[ℚ] ℚbar) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hfix : ∀ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ →
      ∀ s ∈ A.inertiaSubgroupIn ℚ, ∀ z : L, s (j z) = j z) :
    ¬ (ℓ : ℤ) ∣ discr L := by
  let E := j.fieldRange
  let e : L ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField j
  have : FiniteDimensional ℚ E := e.toLinearEquiv.finiteDimensional
  let F := IntermediateField.normalClosure ℚ E ℚbar
  have : FiniteDimensional ℚ F := normalClosure.is_finiteDimensional ℚ E ℚbar
  have : IsGalois ℚ F := IsGalois.normalClosure_of_isSeparable ℚ E ℚbar
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : Algebra L F :=
    ((IntermediateField.inclusion (IntermediateField.le_normalClosure E)).comp
      e.toAlgHom).toRingHom.toAlgebra
  suffices hh : ¬ (ℓ : ℤ) ∣ discr F from fun hd => hh (hd.trans (discr_dvd_discr L F))
  obtain ⟨A,_,hA,_⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ,hℓ⟩
  have hI : A.inertiaSubgroupIn ℚ ≤ F.fixingSubgroup := by
    unfold F
    rw [IntermediateField.fixingSubgroup_normalClosure]
    intro s hs t
    have hAt : (t • A).LiesOverPrime ℓ := by
      rw [ValuationSubring.LiesOverPrime, nonunits_conj, map_natCast]
      exact hA
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    rintro _ ⟨z,rfl⟩
    exact hfix _ hAt _ (inertia_conj hs t) z
  obtain ⟨Q,hQ,_,hℓQ,_,_,he,_⟩ :=
    ValuationSubring.exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom F A hℓ hA
  apply not_dvd_discr_of_trivial_inertia hℓ Q hQ hℓQ
  rw [← he]
  apply bot_unique
  rintro _ ⟨t,ht,rfl⟩
  apply Subgroup.mem_bot.mpr
  apply AlgEquiv.ext
  intro z
  apply (algebraMap F ℚbar).injective
  change algebraMap F ℚbar (t.restrictNormal F z) = _
  rw [AlgEquiv.restrictNormal_commutes]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hI ht) z z.property

variable {N D : ℕ} [NeZero N] {g : Newform N 2}
    {hd : Int.IsFundamentalDiscr (-(D : ℤ))} [NeZero (-(D : ℤ)).natAbs]
    {κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar}
    {p : ℕ} [Fact p.Prime] {ι : ℂ →+* PadicAlgCl p}
    {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}

/-- Any finite quotient of the character is unramified at every good
prime other than the chosen Tate prime. -/
theorem not_dvd_discr_of_cmFrobenius {K : Type} [Field K] [NumberField K]
    [Algebra K ℚbar] (hg : CMFrobenius hd κ g p ι ψ)
    (L : IntermediateField K ℚbar) [NumberField L]
    (hfix : ∀ s : (cmSign hd κ).ker, ψ s = 1 → ∀ z : L, s.val z = z)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hN : ¬ ℓ ∣ N) (hp : ℓ ≠ p) :
    ¬ (ℓ : ℤ) ∣ discr L := by
  apply not_dvd_discr_of_trivial_absolute_inertia (algebraMap L ℚbar).toRatAlgHom hℓ
  intro A hA s hs z
  let t : (cmSign hd κ).ker := ⟨s,hg.sign_unramified ℓ hℓ hN hp A hA hs⟩
  exact hfix t (hg.unramified ℓ hℓ hN hp A hA t hs) z

#print axioms not_dvd_discr_of_trivial_absolute_inertia
#print axioms not_dvd_discr_of_cmFrobenius

end
end Paper60.OggPort.Ribet
