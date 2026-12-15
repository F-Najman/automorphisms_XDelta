import CheckReductionUniqueness
import Theorems.Thm_AlgebraicCurve_RegularProlongation_exists_mem_integers_iff_map_mem_and_residue_eq_of_algEquiv
import Theorems.Thm_AlgebraicCurve_RegularProlongation_exists_algEquiv_residue_eq_of_integers_eq
import Theorems.Thm_AlgebraicCurve_RegularProlongation_placeMap_unique_of_forall_mapDomain_eq_ord
import Theorems.Thm_AlgebraicCurve_ConstantReduction_exists_transcendental_residue_finrank_adjoin_eq_of_isGood
import Theorems.Thm_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental
import Theorems.Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Theorems.Thm_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero

/-!
# Specialization of geometric automorphisms

We transport the valuation by a generic automorphism and compare the two
residue maps. The uniqueness theorem for the specialization of places
then gives equivariance on divisors and on the Jacobian.
-/

namespace Paper60.Specialization

open AlgebraicCurve IsLocalRing ModularCurve

set_option autoImplicit false

section Transport

variable {L : Type} [Field L] {A : ValuationSubring L}
  {F : Type} [Field F] [Algebra L F]
  {Fbar : Type} [Field Fbar] [Algebra (ResidueField A) Fbar]

private theorem finrank_adjoin_algEquiv (σ : F ≃ₐ[L] F) (x : F) :
    Module.finrank (IntermediateField.adjoin L ({σ x} : Set F)) F =
      Module.finrank (IntermediateField.adjoin L ({x} : Set F)) F := by
  have h := IntermediateField.relfinrank_map_map
    (IntermediateField.adjoin L ({x} : Set F)) ⊤ σ.toAlgHom
  rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.map_top,
    AlgEquiv.fieldRange_eq_top, IntermediateField.relfinrank_top_right,
    IntermediateField.relfinrank_top_right] at h
  exact h

/-- Transport the choice of a rational function whose degree survives reduction. -/
theorem exists_transported_prolongation (R : RegularProlongation A F Fbar)
    (hR : ∃ x : R.integers, Transcendental (ResidueField A) (R.residue x) ∧
      Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
        Module.finrank (IntermediateField.adjoin (ResidueField A)
          ({R.residue x} : Set Fbar)) Fbar)
    (σ : F ≃ₐ[L] F) :
    ∃ S : RegularProlongation A F Fbar,
      (∀ f : F, f ∈ S.integers ↔ σ f ∈ R.integers) ∧
      ∃ x : S.integers, Transcendental (ResidueField A) (S.residue x) ∧
        Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
          Module.finrank (IntermediateField.adjoin (ResidueField A)
            ({S.residue x} : Set Fbar)) Fbar := by
  obtain ⟨S, hmem, hres⟩ :=
    RegularProlongation.exists_mem_integers_iff_map_mem_and_residue_eq_of_algEquiv A R σ
  obtain ⟨x, htr, heq⟩ := hR
  have hx : σ.symm x ∈ S.integers := (hmem _).mpr (by
    rw [σ.apply_symm_apply]
    exact x.2)
  have he : S.residue ⟨σ.symm x, hx⟩ = R.residue x :=
    (hres _ hx).trans (congrArg R.residue (Subtype.ext (σ.apply_symm_apply _)))
  refine ⟨S, hmem, ⟨_, hx⟩, ?_, ?_⟩
  · rw [he]
    exact htr
  · rw [he]
    exact (finrank_adjoin_algEquiv σ.symm x).trans heq

/-- The factor on the residue field is forced by its values on integral functions. -/
theorem exists_residue_action (R : RegularProlongation A F Fbar)
    (hstable : ∀ (σ : F ≃ₐ[L] F) (x : F), x ∈ R.integers ↔ σ x ∈ R.integers) :
    ∃ ρ : (F ≃ₐ[L] F) →* (Fbar ≃ₐ[ResidueField A] Fbar),
      ∀ (σ : F ≃ₐ[L] F) (x : R.integers),
        ρ σ (R.residue x) = R.residue ⟨σ x, (hstable σ x).mp x.2⟩ := by
  have h : ∀ σ : F ≃ₐ[L] F, ∃ τ : Fbar ≃ₐ[ResidueField A] Fbar,
      ∀ x : R.integers, τ (R.residue x) = R.residue ⟨σ x, (hstable σ x).mp x.2⟩ := by
    intro σ
    obtain ⟨S, hmem, hres⟩ :=
      RegularProlongation.exists_mem_integers_iff_map_mem_and_residue_eq_of_algEquiv A R σ
    have hint : ∀ f : F, f ∈ R.integers ↔ f ∈ S.integers :=
      fun f => (hstable σ f).trans (hmem f).symm
    obtain ⟨τ, hτ⟩ := RegularProlongation.exists_algEquiv_residue_eq_of_integers_eq R S hint
    exact ⟨τ, fun x => (hτ x x.2).trans (hres _ _)⟩
  choose ρ hρ using h
  have h1 : ρ 1 = 1 := by
    ext z
    obtain ⟨x, rfl⟩ := R.residue_surjective z
    exact hρ 1 x
  have hmul : ∀ σ τ, ρ (σ * τ) = ρ σ * ρ τ := by
    intro σ τ
    ext z
    obtain ⟨x, rfl⟩ := R.residue_surjective z
    rw [AlgEquiv.mul_apply, hρ τ, hρ σ, hρ]
    rfl
  exact ⟨⟨⟨ρ, h1⟩, hmul⟩, hρ⟩

end Transport

section Compatibility

variable {L : Type} [Field L] {A : ValuationSubring L}
  {F : Type} [Field F] [Algebra L F]
  {Fbar : Type} [Field Fbar] [Algebra (ResidueField A) Fbar]

open scoped IntermediateField

/-- Equivariance of a reduction of places follows from its principal-divisor
formula. Apply uniqueness to the conjugate reduction. -/
theorem placeMap_smul [IsAlgClosed L] [IsCurveOver L F]
    [IsCurveOver (ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar)
    (x : R.integers) (hx : 0 < Module.finrank (ResidueField A)⟮R.residue x⟯ Fbar)
    (hxF : 0 < Module.finrank L⟮(x : F)⟯ F)
    (σ : F ≃ₐ[L] F) (τ : Fbar ≃ₐ[ResidueField A] Fbar)
    (hmem : ∀ f : R.integers, σ f ∈ R.integers)
    (hres : ∀ f : R.integers, τ (R.residue f) = R.residue ⟨σ f, hmem f⟩)
    (P : Place L F) :
    R.placeMap (σ • P) = τ • R.placeMap P := by
  let r : Place L F → Place (ResidueField A) Fbar :=
    fun Q => τ⁻¹ • R.placeMap (σ • Q)
  have hmap (D : Divisor L F) :
      Finsupp.mapDomain r D = τ⁻¹ • Finsupp.mapDomain R.placeMap (σ • D) := by
    induction D using Finsupp.induction with
    | zero => rw [Finsupp.mapDomain_zero, smul_zero, Finsupp.mapDomain_zero, smul_zero]
    | single_add Q n D _ _ ih =>
      rw [Finsupp.mapDomain_add, smul_add, Finsupp.mapDomain_add, smul_add, ih,
        Finsupp.mapDomain_single, Divisor.smul_single, Finsupp.mapDomain_single,
        Divisor.smul_single]
  have heq : r = R.placeMap := by
    refine RegularProlongation.placeMap_unique_of_forall_mapDomain_eq_ord A
      R.toRegularProlongation x hx hxF r R.placeMap ?_ R.mapDomain_placeMap
    intro f hf D hD Q
    have hDσ : ∀ W, (σ • D) W = W.ord (σ f) := by
      intro W
      rw [Divisor.smul_apply, hD]
      simpa only [smul_inv_smul] using (Place.ord_smul σ (σ⁻¹ • W) f).symm
    have hn : R.residue ⟨σ f, hmem f⟩ ≠ 0 := by
      rw [← hres]
      exact (map_ne_zero τ).mpr hf
    have h := R.mapDomain_placeMap ⟨σ f, hmem f⟩ hn (σ • D) hDσ (τ • Q)
    rw [← hres, Place.ord_smul] at h
    rw [hmap, Divisor.smul_apply, inv_inv]
    exact h
  exact (inv_smul_eq_iff.mp (show τ⁻¹ • R.placeMap (σ • P) = R.placeMap P from
    congrFun heq P))

/-- The descended automorphism acts compatibly on all degree-zero classes. -/
theorem pic0Map_smul (R : ConstantReduction A F Fbar)
    (σ : F ≃ₐ[L] F) (τ : Fbar ≃ₐ[ResidueField A] Fbar)
    (h : ∀ P, R.placeMap (σ • P) = τ • R.placeMap P)
    (z : Pic0 L F) :
    R.pic0Map (σ • z) = τ • R.pic0Map z := by
  have hD (D : Divisor L F) :
      Finsupp.mapDomain R.placeMap (σ • D) = τ • Finsupp.mapDomain R.placeMap D := by
    induction D using Finsupp.induction with
    | zero => rw [smul_zero, Finsupp.mapDomain_zero, smul_zero]
    | single_add P n D _ _ ih =>
      rw [smul_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add, smul_add, ih,
        Divisor.smul_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Divisor.smul_single, h]
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective z
  rw [Pic0.smul_mk, R.pic0Map_mk, R.pic0Map_mk, Pic0.smul_mk]
  exact congrArg Pic0.mk (Subtype.ext (hD D))

end Compatibility

section GoodReduction

variable {L : Type} [Field L] [IsAlgClosed L] {A : ValuationSubring L}
  [IsAlgClosed (ResidueField A)]
  {F : Type} [Field F] [Algebra L F]
  {Fbar : Type} [Field Fbar] [Algebra (ResidueField A) Fbar]

open scoped IntermediateField

/-- All geometric automorphisms preserve the valuation at the generic
point of the special fibre of a positive-genus curve with good reduction. -/
theorem mem_integers_iff_of_isGood
    (hF : ∃ t : F, Transcendental L t ∧ FiniteDimensional L⟮t⟯ F)
    (hg : 0 < genusFF L F) (R : ConstantReduction A F Fbar) (hgood : R.IsGood)
    (σ : F ≃ₐ[L] F) (f : F) :
    f ∈ R.integers ↔ σ f ∈ R.integers := by
  obtain ⟨x, ht, _, hd⟩ :=
    R.exists_transcendental_residue_finrank_adjoin_eq_of_isGood A F hF Fbar hgood
  obtain ⟨S, hmem, hS⟩ :=
    exists_transported_prolongation R.toRegularProlongation ⟨x, ht, hd⟩ σ
  have heq : R.integers = S.integers :=
    integers_eq hF hg hgood R.toRegularProlongation S ⟨x, ht, hd⟩ hS
  conv_lhs => rw [heq]
  exact hmem f

/-- Specialization at good reduction in positive genus. Its characterization
on integral rational functions determines the homomorphism uniquely.
Both places and degree-zero classes commute with specialization. -/
theorem existsUnique_action_of_isGood
    (hF : ∃ t : F, Transcendental L t ∧ FiniteDimensional L⟮t⟯ F)
    (hg : 0 < genusFF L F) (R : ConstantReduction A F Fbar) (hgood : R.IsGood) :
    ∃! ρ : (F ≃ₐ[L] F) →* (Fbar ≃ₐ[ResidueField A] Fbar),
      (∀ (σ : F ≃ₐ[L] F) (x : R.integers),
        ∃ hx : σ x ∈ R.integers, ρ σ (R.residue x) = R.residue ⟨σ x, hx⟩) ∧
      (∀ σ P, R.placeMap (σ • P) = ρ σ • R.placeMap P) ∧
      (∀ σ z, R.pic0Map (σ • z) = ρ σ • R.pic0Map z) := by
  have hstable := mem_integers_iff_of_isGood hF hg R hgood
  obtain ⟨ρ, hρ⟩ := exists_residue_action R.toRegularProlongation hstable
  obtain ⟨x, ht, hp, hd⟩ :=
    R.exists_transcendental_residue_finrank_adjoin_eq_of_isGood A F hF Fbar hgood
  have : IsCurveOver L F := by
    obtain ⟨t, htr, hfd⟩ := hF
    exact isCurveOver_of_isAlgClosed_of_transcendental t htr
  have : IsCurveOver (ResidueField A) Fbar := by
    have : FiniteDimensional (ResidueField A)⟮R.residue x⟯ Fbar :=
      FiniteDimensional.of_finrank_pos hp
    exact isCurveOver_of_isAlgClosed_of_transcendental _ ht
  have hplace (σ : F ≃ₐ[L] F) := placeMap_smul R x hp (hd.symm ▸ hp)
    σ (ρ σ) (fun f => (hstable σ f).mp f.2) (hρ σ)
  refine ⟨ρ, ⟨fun σ f => ⟨(hstable σ f).mp f.2, hρ σ f⟩, hplace,
    fun σ => pic0Map_smul R σ (ρ σ) (hplace σ)⟩, ?_⟩
  intro ρ' hρ'
  ext σ z
  obtain ⟨f, rfl⟩ := R.residue_surjective z
  exact (hρ'.1 σ f).choose_spec.trans (hρ σ f).symm

end GoodReduction

local notation "ℚbar" => AlgebraicClosure ℚ

/-- Geometric automorphisms of the modular function field specialize away
from the level. This homomorphism intertwines FLT's reduction on the
arithmetic Jacobian with the induced action in characteristic ℓ. -/
theorem exists_reductionAction_places
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (hg : 0 < genusFF ℚbar (xHFunctionFieldBar M H)) :
    ∃ ρ : (xHFunctionFieldBar M H ≃ₐ[ℚbar] xHFunctionFieldBar M H) →*
        (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H) ≃ₐ[ResidueField A]
          qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)),
      (∀ (h : ReductionInputsQExpModL A (CohCarrier.GammaH M H)) σ
        (P : Place ℚbar (xHFunctionFieldBar M H)),
        placeReductionQExpModL h (show Place ℚbar (xHFunctionFieldBar M H) from σ • P) = ρ σ • placeReductionQExpModL h P) ∧
      (∀ σ (z : JH M H), reductionQExpModL A (CohCarrier.GammaH M H) (σ • z) =
        ρ σ • reductionQExpModL A (CohCarrier.GammaH M H) z) := by
  have : IsAlgClosed (ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have : CharP (ResidueField A) ℓ :=
    ValuationSubring.charP_residueField_of_liesOverPrime ℓ A hA
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  have hT := translation_mem_GammaH M H
  have hred :=
    (exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd M H hℓM A hA).2
  obtain ⟨R, hr, hpic, _⟩ :=
    exists_constantReduction_pic0Map_eq_reductionQExpModL (CohCarrier.GammaH M H) hT A hred
  have hF := JOneES.exists_transcendental_finiteDimensional_laurentBaseChange
    ℚbar (CohCarrier.GammaH M H) hT
  have hgood : R.IsGood :=
    genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd M H hℓM (ResidueField A)
  obtain ⟨ρ, ⟨_, hplace, hρ⟩, _⟩ := existsUnique_action_of_isGood hF hg R hgood
  refine ⟨ρ, ?_, ?_⟩
  · intro h σ P
    rw [← hr]
    exact hplace σ P
  · intro σ z
    rw [← hpic]
    exact hρ σ z

/-- The Jacobian comparison for the specialized action. -/
theorem exists_reductionAction
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (hg : 0 < genusFF ℚbar (xHFunctionFieldBar M H)) :
    ∃ ρ : (xHFunctionFieldBar M H ≃ₐ[ℚbar] xHFunctionFieldBar M H) →*
        (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H) ≃ₐ[ResidueField A]
          qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)),
      ∀ σ (z : JH M H), reductionQExpModL A (CohCarrier.GammaH M H) (σ • z) =
        ρ σ • reductionQExpModL A (CohCarrier.GammaH M H) z := by
  obtain ⟨ρ, _, hρ⟩ := exists_reductionAction_places M H hℓM A hA hg
  exact ⟨ρ, hρ⟩

section Specialization

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
  {ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M)
  (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
  (hg : 0 < genusFF ℚbar (xHFunctionFieldBar M H))

/-- The good-prime specialization homomorphism on geometric function-field
automorphisms of the intermediate modular curve. -/
noncomputable def specialization :
    (xHFunctionFieldBar M H ≃ₐ[ℚbar] xHFunctionFieldBar M H) →*
      (qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H) ≃ₐ[ResidueField A]
        qExpFunctionFieldC (ResidueField A) (CohCarrier.GammaH M H)) :=
  (exists_reductionAction_places M H hℓM A hA hg).choose

theorem specialization_place
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M H))
    (σ : xHFunctionFieldBar M H ≃ₐ[ℚbar] xHFunctionFieldBar M H)
    (P : Place ℚbar (xHFunctionFieldBar M H)) :
    placeReductionQExpModL h (show Place ℚbar (xHFunctionFieldBar M H) from σ • P) =
      specialization M H hℓM A hA hg σ • placeReductionQExpModL h P :=
  (exists_reductionAction_places M H hℓM A hA hg).choose_spec.1 h σ P

theorem specialization_pic0
    (σ : xHFunctionFieldBar M H ≃ₐ[ℚbar] xHFunctionFieldBar M H) (z : JH M H) :
    reductionQExpModL A (CohCarrier.GammaH M H) (σ • z) =
      specialization M H hℓM A hA hg σ • reductionQExpModL A (CohCarrier.GammaH M H) z :=
  (exists_reductionAction_places M H hℓM A hA hg).choose_spec.2 σ z

end Specialization

#print axioms exists_transported_prolongation
#print axioms exists_residue_action
#print axioms placeMap_smul
#print axioms pic0Map_smul
#print axioms mem_integers_iff_of_isGood
#print axioms existsUnique_action_of_isGood
#print axioms exists_reductionAction_places
#print axioms exists_reductionAction

#print axioms specialization
#print axioms specialization_place
#print axioms specialization_pic0

end Paper60.Specialization
