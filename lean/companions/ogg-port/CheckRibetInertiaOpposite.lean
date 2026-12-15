import CheckRibetLocal

/-! # The opposite prime and the inertia of the CM character

The inertia at a single prolongation detects ramification in each
abelian character field. Passing through every precision then detects
whether the character itself is trivial on that inertia group.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.IdealCharacters NumberField Ideal TauCeti
open scoped NumberField

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

private theorem inertia_restrict {K L F : Type} [Field K] [Field L] [Field F]
    [NumberField K] [NumberField L] [NumberField F]
    [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K L F]
    [IsGalois K L] [IsGalois K F]
    (W : Ideal (𝓞 L)) (V : Ideal (𝓞 F)) [V.IsPrime] [V.LiesOver W] :
    (V.inertia (F ≃ₐ[K] F)).map (AlgEquiv.restrictNormalHom L) = W.inertia (L ≃ₐ[K] L) := by
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := F) L
  have : IsGalois L F := IsGalois.tower_top_of_isGalois K L F
  have : Algebra.IsInvariant (𝓞 L) (𝓞 F) r.ker := by
    refine ⟨fun x hx ↦ Algebra.IsInvariant.isInvariant (G := F ≃ₐ[L] F) x ?_⟩
    intro g
    have hg : g.restrictScalars K ∈ r.ker := by
      apply MonoidHom.mem_ker.mpr
      refine AlgEquiv.ext fun y ↦ (algebraMap L F).injective ?_
      change algebraMap L F ((g.restrictScalars K).restrictNormal L y) = algebraMap L F y
      rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply, g.commutes]
    exact hx ⟨_,hg⟩
  exact Ideal.map_inertia_of_surjective r r.ker W V
    (AlgEquiv.restrictNormalHom_surjective F) le_rfl NumberField.algebraMap_restrictNormal_smul

attribute [local instance] center_isPrime

variable {K : Type} [Field K] [NumberField K] [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar]
    {p : ℕ} [Fact p.Prime] {A : ValuationSubring ℚbar}

private theorem inertia_center (F : IntermediateField ℚ ℚbar)
    [FiniteDimensional ℚ F] [NumberField F] [IsGalois ℚ F] (ha : A.LiesOverPrime p) :
    (A.inertiaSubgroupIn ℚ).map (AlgEquiv.restrictNormalHom F) =
      (center F A 1).inertia (F ≃ₐ[ℚ] F) := by
  obtain ⟨V,_,_,_,hle,hV,he,_⟩ :=
    ValuationSubring.exists_ideal_ringOfIntegers_inertia_eq_map_restrictNormalHom F A
      (Fact.out (p := p.Prime)) ha
  have hv : V = center F A 1 := by
    ext x
    rw [hV, mem_center, inv_one, AlgEquiv.one_apply]
    let y : A := ⟨_, (A.valuation_le_one_iff _).mp (hle x)⟩
    exact (A.valuation_lt_one_iff y).symm.trans ValuationSubring.coe_mem_nonunits_iff.symm
  exact hv ▸ he

/-- In a finite Galois extension of K, the prime selected by A is
unramified iff the elements of absolute inertia fixing K fix the
extension pointwise. -/
theorem center_unramified_iff (L : IntermediateField K ℚbar)
    [NumberField L] [IsGalois K L] (ha : A.LiesOverPrime p) :
    Algebra.IsUnramifiedAt (𝓞 K) (center L A 1) ↔
      ∀ s ∈ A.inertiaSubgroupIn ℚ, (∀ x : K, s (algebraMap K ℚbar x) = algebraMap K ℚbar x) →
        ∀ z : L, s (z : ℚbar) = z := by
  let E := L.restrictScalars ℚ
  have : FiniteDimensional ℚ E := inferInstanceAs (FiniteDimensional ℚ L)
  let F := IntermediateField.normalClosure ℚ E ℚbar
  have : FiniteDimensional ℚ F := normalClosure.is_finiteDimensional ℚ E ℚbar
  have : IsGalois ℚ F := IsGalois.normalClosure_of_isSeparable ℚ E ℚbar
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : Algebra L F :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure E)).toRingHom.toAlgebra
  have : IsScalarTower L F ℚbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra K F := Algebra.compHom F (algebraMap K L)
  have : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K F ℚbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois K F := IsGalois.tower_top_of_isGalois ℚ K F
  have : (center L A 1).IsPrime := center_isPrime L A 1
  have : (center F A 1).IsPrime := center_isPrime F A 1
  have : (center F A 1).LiesOver (center L A 1) := ⟨(center_under L F A 1).symm⟩
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot, ← inertia_restrict (center L A 1) (center F A 1),
    Subgroup.map_eq_bot_iff]
  constructor
  · intro hu s hs hsK z
    let u : ℚbar ≃ₐ[K] ℚbar := AlgEquiv.ofRingEquiv (f := s.toRingEquiv) hsK
    have ht : u.restrictNormal F ∈ (center F A 1).inertia (F ≃ₐ[K] F) := by
      have hh : (u.restrictNormal F).restrictScalars ℚ ∈
          (center F A 1).inertia (F ≃ₐ[ℚ] F) := by
        rw [← inertia_center F ha]
        refine ⟨s,hs, AlgEquiv.ext fun x ↦ (algebraMap F ℚbar).injective ?_⟩
        exact (s.restrictNormal_commutes F x).trans (u.restrictNormal_commutes F x).symm
      exact hh
    have he := MonoidHom.mem_ker.mp (hu ht)
    have h : (u.restrictNormal F).restrictNormal L z = z := DFunLike.congr_fun he z
    change u (algebraMap L ℚbar z) = algebraMap L ℚbar z
    rw [IsScalarTower.algebraMap_apply L F ℚbar, ← AlgEquiv.restrictNormal_commutes,
      ← AlgEquiv.restrictNormal_commutes, h]
  · intro h t ht
    have ht' : t.restrictScalars ℚ ∈ (center F A 1).inertia (F ≃ₐ[ℚ] F) := ht
    rw [← inertia_center F ha] at ht'
    obtain ⟨s,hs,he⟩ := ht'
    have hst (x : F) : s (algebraMap F ℚbar x) = algebraMap F ℚbar (t x) := by
      rw [← AlgEquiv.restrictNormal_commutes]
      exact congrArg (algebraMap F ℚbar) (DFunLike.congr_fun he x)
    have hsK (x : K) : s (algebraMap K ℚbar x) = algebraMap K ℚbar x := by
      rw [IsScalarTower.algebraMap_apply K F ℚbar, hst, t.commutes]
    apply MonoidHom.mem_ker.mpr
    refine AlgEquiv.ext fun z ↦ (algebraMap L ℚbar).injective ?_
    change algebraMap L ℚbar (t.restrictNormal L z) = algebraMap L ℚbar z
    rw [IsScalarTower.algebraMap_apply L F ℚbar, IsScalarTower.algebraMap_apply L F ℚbar z,
      AlgEquiv.restrictNormal_commutes, ← hst]
    exact h s hs hsK z

variable {D : ℕ} (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ} {Q : Ideal (𝓞 K)}

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

/-- Triviality on one inertia group implies unramifiedness at every
precision, independently of continuity. -/
theorem unramifiedOpposite_of_inertia (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) (ha : A.LiesOverPrime p) (hQ : center K A 1 = Q)
    (hψ : ∀ s : U, s.val ∈ A.inertiaSubgroupIn ℚ → ψ s = 1) :
    UnramifiedOpposite hd κ ψ Q := by
  intro ε hε L _ _ _ hcut W hW hw
  have : (center L A 1).LiesOver Q := ⟨((center_under K L A 1).trans hQ).symm⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) (center L A 1) := by
    refine (center_unramified_iff L ha).mpr fun s hs hsk ↦ ?_
    let u : U := ⟨s, (mem_cmSign_ker_iff_fixes hK hD hd κ s).mpr hsk⟩
    exact hcut.fixed hd κ hε u (hψ u hs)
  exact Ideal.isUnramifiedAt_of_isUnramifiedAt_of_isGaloisGroup Q (center L A 1) W (L ≃ₐ[K] L)

/-- For a continuous CM character, the condition on all the finite
character fields is equivalent to triviality on the inertia over Q. -/
theorem unramifiedOpposite_iff (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) (ha : A.LiesOverPrime p) (hQ : center K A 1 = Q)
    (hψ : Continuous ψ) :
    UnramifiedOpposite hd κ ψ Q ↔ ∀ s : U, s.val ∈ A.inertiaSubgroupIn ℚ → ψ s = 1 := by
  refine ⟨?_, unramifiedOpposite_of_inertia hd κ hK hD ha hQ⟩
  intro hu s hs
  apply Units.ext
  change (ψ s : k) = 1
  by_contra hn
  have he := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨L,hfin,hab,_,_,_,hcut,_⟩ := exists_cm_character_field hd κ hK hD hψ he
  let : NumberField L := NumberField.of_module_finite K L
  have hW : (center L A 1).LiesOver Q := ⟨((center_under K L A 1).trans hQ).symm⟩
  have hfix := (center_unramified_iff L ha).mp (hu _ he L hcut _ (center_isPrime L A 1) hW)
  exact (lt_irrefl _) ((hcut s).mp (hfix s.val hs
    ((mem_cmSign_ker_iff_fixes hK hD hd κ s.val).mp s.property)))

#print axioms center_unramified_iff
#print axioms unramifiedOpposite_of_inertia
#print axioms unramifiedOpposite_iff

end
end Paper60.OggPort.Ribet
