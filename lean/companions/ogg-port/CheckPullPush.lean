import Theorems.Thm_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq
import Theorems.Thm_ModularCurve_heckeDiamondInputsAll
import Theorems.Thm_ModularCurve_isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1

set_option autoImplicit false

namespace Paper60.OggJacobianAudit

open AlgebraicCurve ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

/-- Inclusion of the geometric intermediate Fourier field in the geometric Γ₁ field. -/
noncomputable abbrev intermediateInclusion (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ↥(xHFunctionFieldBar M H) →ₐ[ℚbar] ↥(x1FunctionFieldBar M) :=
  inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)

/-- The least nonnegative residues of the diamond labels in `H`. -/
def diamondRepresentative (M : ℕ) {H : Subgroup (ZMod M)ˣ} (x : H) : ℕ :=
  (x.val : ZMod M).val

noncomputable def diamondRepresentativeFinset (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : Finset ℕ := by
  classical
  exact Finset.univ.image (diamondRepresentative M : H → ℕ)

theorem diamondRepresentative_mem (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (x : H) :
    diamondRepresentative M x ∈ diamondRepresentativeFinset M H := by
  classical
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

/-- The least representatives meet the finite-set hypotheses of the pull–push theorem. -/
theorem diamondRepresentativeFinset_spec (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    let S := diamondRepresentativeFinset M H
    ∃ (hS : ∀ d ∈ S, d.Coprime M),
      (∀ (d : ℕ) (hd : d ∈ S), ZMod.unitOfCoprime d (hS d hd) ∈ H) ∧
      ∀ h ∈ H, ∃! d : ℕ, d ∈ S ∧ (d : ZMod M) = (h : ZMod M) := by
  classical
  let representative := diamondRepresentative M (H := H)
  dsimp only [diamondRepresentativeFinset]
  have hS (d : ℕ) (hd : d ∈ Finset.univ.image representative) : d.Coprime M := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
    exact ZMod.val_coe_unit_coprime x.val
  refine ⟨hS, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
    have he : ZMod.unitOfCoprime (representative x) (hS _ hd) = x.val := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime]
      exact ZMod.natCast_zmod_val _
    rw [he]
    exact x.property
  · intro h hh
    let x : H := ⟨h, hh⟩
    refine ⟨representative x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
      ZMod.natCast_zmod_val _⟩, ?_⟩
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy.1
    have hz : (z.val : ZMod M) = (h : ZMod M) := (ZMod.natCast_zmod_val _).symm.trans hy.2
    exact congrArg ZMod.val hz

/-- Canonical representatives meeting the finite-set hypotheses of the upstream pull–push theorem. -/
theorem exists_diamond_representatives (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∃ (S : Finset ℕ) (hS : ∀ d ∈ S, d.Coprime M),
      (∀ (d : ℕ) (hd : d ∈ S), ZMod.unitOfCoprime d (hS d hd) ∈ H) ∧
      ∀ h ∈ H, ∃! d : ℕ, d ∈ S ∧ (d : ZMod M) = (h : ZMod M) :=
  ⟨diamondRepresentativeFinset M H, diamondRepresentativeFinset_spec M H⟩

local instance geometricPrincipalDivisors (M : ℕ) [NeZero M] :
    HasPrincipalDivisors ℚbar ↥(x1FunctionFieldBar M) :=
  (isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 ℚbar M).toHasPrincipalDivisors

/-- Specialize the exported pull–push theorem with the field inclusion and canonical representatives. -/
theorem exists_intermediate_pull_push (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∃ (S : Finset ℕ) (hS : ∀ d ∈ S, d.Coprime M)
      (pull : JH M H →+ JOne M) (push : JOne M →+ JH M H) (c m : ℕ),
      (∀ (d : ℕ) (hd : d ∈ S), ZMod.unitOfCoprime d (hS d hd) ∈ H) ∧
      (∀ h ∈ H, ∃! d : ℕ, d ∈ S ∧ (d : ZMod M) = (h : ZMod M)) ∧
      0 < c ∧ 0 < m ∧ c * m = S.card ∧
      (∀ (hint : (intermediateInclusion M H).toRingHom.IsIntegral)
          (hFI : FundamentalIdentityAlong ℚbar (intermediateInclusion M H) hint) (x : JH M H),
        pull x = Pic0.pullbackAlongHom (intermediateInclusion M H) hint hFI x) ∧
      (∀ (hint : (intermediateInclusion M H).toRingHom.IsIntegral)
          (hfin : FiniteAlong ℚbar (intermediateInclusion M H))
          (hN : NormFormulaAlong ℚbar (intermediateInclusion M H) hfin) (y : JOne M),
        push y = Pic0.pushforwardAlongHom (intermediateInclusion M H) hint hfin hN y) ∧
      (∀ (σ : ℚbar ≃ₐ[ℚ] ℚbar) (x : JH M H), pull (σ • x) = σ • pull x) ∧
      (∀ (σ : ℚbar ≃ₐ[ℚ] ℚbar) (y : JOne M), push (σ • y) = σ • push y) ∧
      (∀ x : JH M H, push (pull x) = c • x) ∧
      (∀ d ∈ S, ∀ x : JH M H, diamondOneBar M d (pull x) = pull x) ∧
      (∀ y : JOne M, ∑ d ∈ S, diamondOneBar M d y = m • pull (push y)) := by
  obtain ⟨S, hS, hSH, hHS⟩ := exists_diamond_representatives M H
  obtain ⟨pull, push, c, m, h⟩ :=
    JH.exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq M H
      (heckeDiamondInputsAll M) (intermediateInclusion M H)
      (coe_inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)) S hS hSH hHS
  exact ⟨S, hS, pull, push, c, m, hSH, hHS, h⟩

#print axioms ModularCurve.JH.exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq
#print axioms diamondRepresentativeFinset_spec
#print axioms exists_diamond_representatives
#print axioms exists_intermediate_pull_push

end Paper60.OggJacobianAudit
