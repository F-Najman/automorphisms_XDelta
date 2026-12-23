import CheckCyclotomicDescent
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

set_option autoImplicit false
set_option linter.style.haveILetI false

/-! Kronecker–Weber for arithmetic Galois characters, with the cyclotomic
normalization used by the Fourier and Tate comparisons in this companion. -/

namespace Paper60.OggPort

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section Kernel

variable {k : Type} [Field k]

/-- A continuous finite-order character to a topological field has an open
kernel in the Krull topology. -/
theorem isOpen_galoisCharacter_ker_of_finiteOrder [TopologicalSpace k] [T1Space k]
    (χ : Gal →* kˣ) (hχ : Continuous (fun s : Gal => (χ s : k)))
    (n : ℕ) (hn : 0 < n) (hpow : ∀ s, χ s ^ n = 1) : IsOpen (χ.ker : Set Gal) := by
  let f : Gal → k := fun s => (χ s : k)
  let p : Polynomial k := Polynomial.X ^ n - Polynomial.C 1
  have hfinite : (Set.range f).Finite := (p.rootSet_finite k).subset (by
    rintro _ ⟨s, rfl⟩
    apply Polynomial.mem_rootSet.mpr
    refine ⟨Polynomial.X_pow_sub_C_ne_zero hn 1, ?_⟩
    have hs := congrArg (fun z : kˣ => (z : k)) (hpow s)
    simpa only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
      Units.val_one, Units.val_pow_eq_pow_val, sub_eq_zero] using hs)
  have hclosed : IsClosed (Set.range f \ {1}) := hfinite.sdiff.isClosed
  have hker : (χ.ker : Set Gal) = f ⁻¹' (Set.range f \ {1})ᶜ := by
    ext s
    change (s ∈ χ.ker) ↔ ¬ (f s ∈ Set.range f ∧ f s ∉ ({1} : Set k))
    rw [MonoidHom.mem_ker, not_and, imp_iff_right ⟨s, rfl⟩]
    simpa only [not_not, Set.mem_singleton_iff, f, ← Units.val_one (α := k)] using
      (Units.val_injective.eq_iff (a := χ s) (b := 1)).symm
  rw [hker]
  exact hclosed.isOpen_compl.preimage hχ

private theorem exists_monoidHom_factor_of_le_ker
    {G U A : Type} [Group G] [Group U] [Group A]
    (f : G →* U) (hf : Function.Surjective f) (χ : G →* A) (hker : f.ker ≤ χ.ker) :
    ∃ η : U →* A, η.comp f = χ := by
  let e := QuotientGroup.liftEquiv f.ker hf rfl
  let g := QuotientGroup.lift f.ker χ hker
  refine ⟨g.comp e.symm.toMonoidHom, MonoidHom.ext fun x => ?_⟩
  change g (e.symm (f x)) = χ x
  have he : e (QuotientGroup.mk x) = f x := QuotientGroup.liftEquiv_mk f.ker hf rfl x
  rw [← he, e.symm_apply_apply]
  exact QuotientGroup.lift_mk' f.ker hker x

end Kernel

section Cyclotomic

variable {A : Type} [CommGroup A]

private theorem exists_cyclotomicEmbedding_extending_fixedField
    (χ : Gal →* A) (hχ : IsOpen (χ.ker : Set Gal)) :
    ∃ (m : ℕ), m ≠ 0 ∧ ∃ κ : CyclotomicField m ℚ →ₐ[ℚ] ℚbar,
      (IntermediateField.fixedField χ.ker : Set ℚbar) ⊆ Set.range κ := by
  let U : ClosedSubgroup Gal := ⟨χ.ker, χ.ker.isClosed_of_isOpen hχ⟩
  let E : IntermediateField ℚ ℚbar := IntermediateField.fixedField χ.ker
  have hFix : E.fixingSubgroup = χ.ker := InfiniteGalois.fixingSubgroup_fixedField U
  have hNorm : E.fixingSubgroup.Normal := hFix.symm ▸ MonoidHom.normal_ker χ
  have hOpen : IsOpen (E.fixingSubgroup : Set Gal) := hFix.symm ▸ hχ
  obtain ⟨hFin, hGal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp ⟨hOpen, hNorm⟩
  have : NumberField E := { to_finiteDimensional := hFin, to_charZero := inferInstance }
  have := hGal
  have : IsAbelianGalois ℚ E := {
    is_comm.comm x y := by
      obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective ℚbar x
      obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective ℚbar y
      let r : Gal →* (E ≃ₐ[ℚ] E) := AlgEquiv.restrictNormalHom E
      have hr : r.ker = χ.ker := E.restrictNormalHom_ker.trans hFix
      change r s * r t = r t * r s
      rw [← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul]
      apply MonoidHom.mem_ker.mp
      rw [hr, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (χ s) (χ t), mul_inv_cancel] }
  obtain ⟨m, hm, ⟨φ⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber E
  letI : NeZero m := ⟨hm⟩
  let F := CyclotomicField m ℚ
  letI : Algebra E F := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let κE : F →ₐ[E] ℚbar := IsAlgClosed.lift
  refine ⟨m, hm, κE.restrictScalars ℚ, fun x hx => ⟨φ ⟨x, hx⟩, ?_⟩⟩
  exact κE.commutes (⟨x, hx⟩ : E)

/-- Every arithmetic Galois character with open kernel is a character of
the units at a finite cyclotomic level. -/
theorem exists_galoisCharacter_factor_levelCyclotomic (χ : Gal →* A)
    (hχ : IsOpen (χ.ker : Set Gal)) :
    ∃ (m : ℕ) (hm : 0 < m) (κ : CyclotomicField m ℚ →ₐ[ℚ] ℚbar) (η : (ZMod m)ˣ →* A),
      letI : NeZero m := ⟨hm.ne'⟩
      η.comp (levelCyclotomicCharacter m κ) = χ := by
  obtain ⟨m, hm, κ, hκ⟩ := exists_cyclotomicEmbedding_extending_fixedField χ hχ
  letI : NeZero m := ⟨hm⟩
  have hker : (levelCyclotomicCharacter m κ).ker ≤ χ.ker := by
    intro s hs
    have hFix := (levelCyclotomicCharacter_eq_one_iff_fixes m κ s).mp (MonoidHom.mem_ker.mp hs)
    have hFix' : s ∈ (IntermediateField.fixedField χ.ker).fixingSubgroup := by
      intro x
      obtain ⟨y, hy⟩ := hκ x.property
      change s x.val = x.val
      rw [← hy]
      exact hFix y
    let U : ClosedSubgroup Gal := ⟨χ.ker, χ.ker.isClosed_of_isOpen hχ⟩
    exact (InfiniteGalois.fixingSubgroup_fixedField U).le hFix'
  obtain ⟨η, hη⟩ := exists_monoidHom_factor_of_le_ker _
    (levelCyclotomicCharacter_surjective m κ) χ hker
  exact ⟨m, Nat.pos_of_ne_zero hm, κ, η, hη⟩

end Cyclotomic

#print axioms isOpen_galoisCharacter_ker_of_finiteOrder
#print axioms exists_galoisCharacter_factor_levelCyclotomic

end
end Paper60.OggPort
