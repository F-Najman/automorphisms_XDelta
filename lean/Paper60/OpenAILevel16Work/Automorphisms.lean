import Paper60.OpenAILevel16Work.BranchAction
import Paper60.OpenAILevel16Work.ModularCount
import Paper60.ProjectiveMobius
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation

/-! All biholomorphisms of the compact analytic X₁(16) are modular. -/

namespace Paper60.OpenAILevel16Work.Automorphisms

open Model QuadraticModel MobiusAction BranchAction CongruenceSubgroup Paper60.Analytic
open Paper60.IndependentWork.X16Hyperelliptic (projStab)
open TauCeti.RiemannSurface
open scoped IntermediateField MatrixGroups Pointwise

noncomputable section

private theorem mem_fixing_iff {f : F16curve} (hf : Extends16 f x16)
    (σ : F16curve ≃ₐ[ℂ] F16curve) :
    σ ∈ ℂ⟮f⟯.fixingSubgroup ↔ σ f = f := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h ↦ h f (IntermediateField.mem_adjoin_simple_self ℂ f), fun h z hz ↦ ?_⟩
  rw [← fieldRange_ratFuncTo hf] at hz
  obtain ⟨r, rfl⟩ := AlgHom.mem_fieldRange.mp hz
  have he : σ.toAlgHom.comp (ratFuncTo hf) = ratFuncTo hf := by
    apply X13ModelWork.DegreeAndGeneration.ratFunc_algHom_ext
    change σ (ratFuncTo hf RatFunc.X) = ratFuncTo hf RatFunc.X
    rwa [ratFuncTo_X]
  exact AlgHom.congr_fun he r

private theorem card_fixing {f : F16curve} (hf : Extends16 f x16) :
    Nat.card ℂ⟮f⟯.fixingSubgroup = 2 := by
  let E := ℂ⟮f⟯
  have h2 : (2 : E) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : ℂ) ≠ 0)
    apply (algebraMap ℂ E).injective
    rwa [map_ofNat, map_zero]
  have hdeg : Module.finrank E F16curve = 2 := x_function_field_degree hf
  let : FiniteDimensional E F16curve :=
    Module.finite_of_finrank_pos (by rw [hdeg]; decide)
  let : Algebra.IsSeparable E F16curve := TauCeti.Algebra.isSeparable_of_finrank_eq_two h2 hdeg
  exact IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two E hdeg

/-- The four Möbius maps of the branch set and the quadratic kernel give a bound
of eight on the complex field automorphisms. -/
theorem finite_card_fieldAut_le :
    Finite (F16curve ≃ₐ[ℂ] F16curve) ∧ Nat.card (F16curve ≃ₐ[ℂ] F16curve) ≤ 8 := by
  obtain ⟨f, g, hf, hg⟩ := Genus16_CompactCoordinatesExist16
  let N := ℂ⟮f⟯.fixingSubgroup
  have hN : Nat.card N = 2 := card_fixing hf
  have : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; decide)
  have hS : (projStab ℂ).ncard = 4 := IndependentWork.X16Hyperelliptic.result ℂ
  have : Finite (projStab ℂ) :=
    (Set.finite_of_ncard_ne_zero (by rw [hS]; decide)).to_subtype
  let M (σ : F16curve ≃ₐ[ℂ] F16curve) := (exists_branch_map hf hg σ).choose
  let Φ (σ : F16curve ≃ₐ[ℂ] F16curve) : OnePoint ℂ → OnePoint ℂ := fun p ↦ M σ • p
  have hΦ (σ : F16curve ≃ₐ[ℂ] F16curve) : Φ σ ∈ projStab ℂ :=
    ⟨M σ, (exists_branch_map hf hg σ).choose_spec.1, rfl⟩
  have hsame {σ τ : F16curve ≃ₐ[ℂ] F16curve} (h : Φ σ = Φ τ) : σ f = τ f := by
    rw [(exists_branch_map hf hg σ).choose_spec.2, (exists_branch_map hf hg τ).choose_spec.2,
      ProjectiveMobius.mobiusOf_eq_of_smul_eq _ _ (fun p ↦ congrFun h p)]
  let pick := Function.invFun Φ
  have hfib (σ : F16curve ≃ₐ[ℂ] F16curve) : pick (Φ σ) f = σ f :=
    hsame (Function.invFun_eq ⟨σ, rfl⟩)
  let ψ (σ : F16curve ≃ₐ[ℂ] F16curve) : projStab ℂ × N :=
    (⟨Φ σ, hΦ σ⟩, ⟨(pick (Φ σ))⁻¹ * σ, by
      rw [mem_fixing_iff hf]
      change (pick (Φ σ)).symm (σ f) = f
      rw [← hfib σ]
      exact (pick (Φ σ)).symm_apply_apply _⟩)
  have hinj : Function.Injective ψ := by
    intro σ τ h
    have h1 : Φ σ = Φ τ := congrArg (fun q ↦ (q.1 : OnePoint ℂ → OnePoint ℂ)) h
    have h2 : (pick (Φ σ))⁻¹ * σ = (pick (Φ τ))⁻¹ * τ :=
      congrArg (fun q ↦ (q.2 : F16curve ≃ₐ[ℂ] F16curve)) h
    rw [h1] at h2
    exact mul_left_cancel h2
  refine ⟨Finite.of_injective ψ hinj, ?_⟩
  have h := Nat.card_le_card_of_injective ψ hinj
  rwa [Nat.card_prod, Nat.card_coe_set_eq, hS, hN] at h

private theorem comap_injective :
    Function.Injective (MeromorphicFunction.comapAlgEquiv (X := X16) (Y := X16)) := by
  let : CompactSpace X16 := DegreeTwo_DegreeTwo_CompactSpace16
  intro u v huv
  apply Diffeomorph.ext
  intro P
  by_contra h
  obtain ⟨r, hr⟩ := MeromorphicFunction.exists_apply_ne_apply_of_ne h
  apply hr
  simpa only [MeromorphicFunction.comapAlgEquiv_apply] using
    congrArg (fun σ : F16curve ≃ₐ[ℂ] F16curve ↦ σ r P) huv

theorem finite_aut : Finite (Aut (Gamma1 16)) := by
  let : Finite (F16curve ≃ₐ[ℂ] F16curve) := finite_card_fieldAut_le.1
  exact Finite.of_injective _ comap_injective

theorem card_aut_le : Nat.card (Aut (Gamma1 16)) ≤ 8 := by
  let : Finite (F16curve ≃ₐ[ℂ] F16curve) := finite_card_fieldAut_le.1
  exact (Nat.card_le_card_of_injective _ comap_injective).trans finite_card_fieldAut_le.2

/-- Every biholomorphism of the compact analytic `X₁(16)` is modular. -/
theorem isModular (u : Aut (Gamma1 16)) : IsModular u := by
  let : Finite (Aut (Gamma1 16)) := finite_aut
  by_contra hu
  have h := Finite.card_subtype_lt (p := IsModular) hu
  rw [ModularCount.result] at h
  exact (not_lt_of_ge card_aut_le) h

theorem card_aut : Nat.card (Aut (Gamma1 16)) = 8 := by
  let : Finite (Aut (Gamma1 16)) := finite_aut
  exact le_antisymm card_aut_le (ModularCount.result ▸ Finite.card_subtype_le _)

theorem card_fieldAut : Nat.card (F16curve ≃ₐ[ℂ] F16curve) = 8 := by
  let : Finite (F16curve ≃ₐ[ℂ] F16curve) := finite_card_fieldAut_le.1
  refine le_antisymm finite_card_fieldAut_le.2 ?_
  simpa only [card_aut] using Nat.card_le_card_of_injective _ comap_injective

end

end Paper60.OpenAILevel16Work.Automorphisms
