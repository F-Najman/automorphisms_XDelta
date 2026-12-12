import Paper60.X18ModelWork.FunctionField
import Paper60.X18ModelWork.ModularCount
import Paper60.IndependentWork.QuadraticMobius
import Paper60.X13ModelWork.AutomorphismBound.Result

/-! All automorphisms of the compact analytic curve X₁(18) are modular. -/

namespace Paper60.X18ModelWork.Automorphisms

open CongruenceSubgroup Polynomial Paper60.Analytic TauCeti.RiemannSurface
open BranchStabilizer Coordinates CubicIdentity
open IndependentWork.X13BranchStabilizer (mk2 mk2_00 mk2_01 mk2_10 mk2_11 zeroSet coe_mem_zeroSet)
open IndependentWork.DiagonalSextic (stabilizerMaps)
open IndependentWork.QuadraticMobius (Model)
open X13ModelWork.SexticExtension (ratFuncEmb ratFuncEmb_X)
open scoped IntermediateField MatrixGroups Pointwise

noncomputable section

private theorem squarefree : Squarefree (f18Poly ℂ) := f18Poly_separable.squarefree

private theorem degree_ge : 5 ≤ (f18Poly ℂ).natDegree := by rw [f18Poly_natDegree]; decide

private theorem map_f18 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : R) :
    φ (f18 u) = f18 (φ u) := by
  simp [f18, map_ofNat]

private theorem map_F18 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u z : R) :
    φ (F18 u z) = F18 (φ u) (φ z) := by
  simp [F18, map_ofNat]

private theorem aeval_f18Poly {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (x : A) :
    aeval x (f18Poly K) = f18 x := by
  simp only [f18Poly, f18, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat, aeval_X]

private theorem branchPoints_finite : (branchPoints ℂ).Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot squarefree.ne_zero).image
    (fun r : ℂ ↦ (r : OnePoint ℂ))).subset ?_
  rintro _ ⟨ρ, rfl, hρ⟩
  exact ⟨ρ, by simpa [Polynomial.IsRoot, eval_f18Poly] using hρ, rfl⟩

private theorem smul_branchPoints_of_root {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hroot : ∀ ρ, f18 ρ = 0 → F18 (a * ρ + b) (c * ρ + d) = 0) :
    mk2 a b c d hdet • branchPoints ℂ = branchPoints ℂ := by
  have hsub : mk2 a b c d hdet • branchPoints ℂ ⊆ branchPoints ℂ := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Set.mem_smul_set.mp hq
    obtain ⟨ρ, rfl, hρ⟩ := hp
    have h0 := hroot ρ hρ
    rw [OnePoint.smul_some_eq_ite]
    change (if c * ρ + d = 0 then OnePoint.infty
      else (((a * ρ + b) / (c * ρ + d) : ℂ) : OnePoint ℂ)) ∈ _
    split_ifs with hcd
    · exfalso
      rw [hcd] at h0
      have hab : a * ρ + b = 0 := by simpa [F18] using h0
      apply hdet
      linear_combination a * hcd - c * hab
    · change _ ∈ zeroSet _
      rw [coe_mem_zeroSet]
      have h := F18_div (a * ρ + b) (c * ρ + d) hcd
      rw [h0] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hcd)
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_smul_set]) branchPoints_finite

variable {x y : F18curve} (m : Model (f18Poly ℂ) x y)

include m in
/-- Each complex field automorphism induces a Möbius map preserving the sextic branch set. -/
theorem exists_branch_map (σ : F18curve ≃ₐ[ℂ] F18curve) :
    ∃ M : GL (Fin 2) ℂ, M • branchPoints ℂ = branchPoints ℂ ∧
      σ x = ratFuncEmb x m.transcendental (RatFunc.mobiusOf (M 0 0) (M 0 1) (M 1 0) (M 1 1)) := by
  obtain ⟨a, b, c, d, hdet, hσ⟩ := m.exists_mobius squarefree degree_ge σ
  obtain ⟨v, hv⟩ := m.exists_apply_y squarefree degree_ge σ
  have hy : y ^ 2 = f18 x := m.square.trans (aeval_f18Poly x)
  let e := ratFuncEmb x m.transcendental
  have hs : f18 (RatFunc.mobiusOf a b c d) = v ^ 2 * f18 (RatFunc.X : RatFunc ℂ) := by
    apply e.toRingHom.injective
    change e _ = e _
    have hσf : σ (f18 x) = f18 (σ x) := map_f18 σ.toRingHom _
    have hx : e (f18 RatFunc.X) = f18 x :=
      (map_f18 e.toRingHom _).trans (congrArg f18 (ratFuncEmb_X m.transcendental))
    calc
      e (f18 (RatFunc.mobiusOf a b c d)) = f18 (σ x) :=
        (map_f18 e.toRingHom _).trans (congrArg f18 hσ.symm)
      _ = (σ y) ^ 2 := by rw [← hσf, ← hy, map_pow]
      _ = e (v ^ 2 * f18 RatFunc.X) := by
        rw [hv, map_mul, map_pow, hx, ← hy]
        ring
  let den : RatFunc ℂ := RatFunc.C c * RatFunc.X + RatFunc.C d
  let G := F18 (C a * X + C b) (C c * X + C d)
  have hg : algebraMap ℂ[X] (RatFunc ℂ) G =
      (den ^ 3 * v) ^ 2 * algebraMap ℂ[X] (RatFunc ℂ) (f18Poly ℂ) := by
    rw [show G = F18 (C a * X + C b) (C c * X + C d) from rfl, map_F18, f18Poly, map_f18]
    simp only [map_mul, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    change F18 (RatFunc.C a * RatFunc.X + RatFunc.C b) den = (den ^ 3 * v) ^ 2 * f18 RatFunc.X
    rw [F18_div _ _ (RatFunc.mobiusOf_den_ne_zero hdet), ← RatFunc.mobiusOf_def, hs]
    ring
  obtain ⟨q, hq⟩ := X13ModelWork.AutomorphismBound.dvd_of_eq_sq_mul squarefree hg
  have hroot (ρ : ℂ) (hρ : f18 ρ = 0) : F18 (a * ρ + b) (c * ρ + d) = 0 := by
    have h := congrArg (evalRingHom ρ) hq
    change evalRingHom ρ (F18 (C a * X + C b) (C c * X + C d)) =
      evalRingHom ρ (f18Poly ℂ * q) at h
    rw [map_F18, map_mul, show evalRingHom ρ (f18Poly ℂ) = f18 ρ from eval_f18Poly ρ,
      hρ, zero_mul] at h
    simpa using h
  refine ⟨mk2 a b c d hdet, smul_branchPoints_of_root hdet hroot, ?_⟩
  simpa only [mk2_00, mk2_01, mk2_10, mk2_11] using hσ

private theorem model_exists : ∃ x y : F18curve, Model (f18Poly ℂ) x y := by
  obtain ⟨x, y, hx, hxy, hgen⟩ := FunctionField.exists_sextic_generators
  exact ⟨x, y, hx, hxy.trans (aeval_f18Poly x).symm, hgen⟩

include m in
private theorem mem_fixing_iff (σ : F18curve ≃ₐ[ℂ] F18curve) :
    σ ∈ ℂ⟮x⟯.fixingSubgroup ↔ σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h ↦ h x (IntermediateField.mem_adjoin_simple_self ℂ x), fun h z hz ↦ ?_⟩
  rw [← m.fieldRange] at hz
  obtain ⟨r, rfl⟩ := AlgHom.mem_fieldRange.mp hz
  let e := ratFuncEmb x m.transcendental
  have he : σ.toAlgHom.comp e = e := by
    apply X13ModelWork.AutomorphismBound.ratFunc_algHom_ext
    change σ (e RatFunc.X) = e RatFunc.X
    rwa [show e RatFunc.X = x from ratFuncEmb_X m.transcendental]
  exact AlgHom.congr_fun he r

/-- The projective stabilizer has six elements and the subgroup fixing the rational subfield
has two, so the full field automorphism group has at most twelve elements. -/
theorem finite_card_fieldAut_le :
    Finite (F18curve ≃ₐ[ℂ] F18curve) ∧ Nat.card (F18curve ≃ₐ[ℂ] F18curve) ≤ 12 := by
  classical
  obtain ⟨x, y, m⟩ := model_exists
  let N := ℂ⟮x⟯.fixingSubgroup
  let S := stabilizerMaps (branchPoints ℂ)
  have hN : Nat.card N = 2 := m.card_fixing squarefree (by have := degree_ge; omega)
  have : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; decide)
  have hS : S.ncard = 6 := ncard_branch_stabilizer
  have : Finite S := (Set.finite_of_ncard_ne_zero (by rw [hS]; decide)).to_subtype
  let M (σ : F18curve ≃ₐ[ℂ] F18curve) := (exists_branch_map m σ).choose
  let Φ (σ : F18curve ≃ₐ[ℂ] F18curve) : OnePoint ℂ → OnePoint ℂ := fun p ↦ M σ • p
  have hΦ (σ : F18curve ≃ₐ[ℂ] F18curve) : Φ σ ∈ S :=
    ⟨M σ, (exists_branch_map m σ).choose_spec.1, rfl⟩
  have hsame {σ τ : F18curve ≃ₐ[ℂ] F18curve} (h : Φ σ = Φ τ) : σ x = τ x := by
    rw [(exists_branch_map m σ).choose_spec.2, (exists_branch_map m τ).choose_spec.2,
      ProjectiveMobius.mobiusOf_eq_of_smul_eq _ _ (fun p ↦ congrFun h p)]
  let pick := Function.invFun Φ
  have hfib (σ : F18curve ≃ₐ[ℂ] F18curve) : pick (Φ σ) x = σ x :=
    hsame (Function.invFun_eq ⟨σ, rfl⟩)
  let ψ (σ : F18curve ≃ₐ[ℂ] F18curve) : S × N :=
    (⟨Φ σ, hΦ σ⟩, ⟨(pick (Φ σ))⁻¹ * σ, by
      rw [mem_fixing_iff m]
      change (pick (Φ σ)).symm (σ x) = x
      rw [← hfib σ]
      exact (pick (Φ σ)).symm_apply_apply _⟩)
  have hinj : Function.Injective ψ := by
    intro σ τ h
    have h1 : Φ σ = Φ τ := congrArg (fun q ↦ (q.1 : OnePoint ℂ → OnePoint ℂ)) h
    have h2 : (pick (Φ σ))⁻¹ * σ = (pick (Φ τ))⁻¹ * τ :=
      congrArg (fun q ↦ (q.2 : F18curve ≃ₐ[ℂ] F18curve)) h
    rw [h1] at h2
    exact mul_left_cancel h2
  refine ⟨Finite.of_injective ψ hinj, ?_⟩
  have h := Nat.card_le_card_of_injective ψ hinj
  rwa [Nat.card_prod, Nat.card_coe_set_eq, hS, hN] at h

private theorem comap_injective :
    Function.Injective (MeromorphicFunction.comapAlgEquiv (X := X18) (Y := X18)) := by
  let : CompactSpace X18 := (Gamma1 18).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  intro u v huv
  apply Diffeomorph.ext
  intro P
  by_contra h
  obtain ⟨r, hr⟩ := MeromorphicFunction.exists_apply_ne_apply_of_ne h
  apply hr
  simpa only [MeromorphicFunction.comapAlgEquiv_apply] using
    congrArg (fun σ : F18curve ≃ₐ[ℂ] F18curve ↦ σ r P) huv

theorem finite_aut : Finite (Aut (Gamma1 18)) := by
  let : Finite (F18curve ≃ₐ[ℂ] F18curve) := finite_card_fieldAut_le.1
  exact Finite.of_injective _ comap_injective

theorem card_aut_le : Nat.card (Aut (Gamma1 18)) ≤ 12 := by
  let : Finite (F18curve ≃ₐ[ℂ] F18curve) := finite_card_fieldAut_le.1
  exact (Nat.card_le_card_of_injective _ comap_injective).trans finite_card_fieldAut_le.2

/-- The modular automorphisms exhaust all biholomorphisms of compact analytic X₁(18). -/
theorem isModular (u : Aut (Gamma1 18)) : IsModular u := by
  let : Finite (Aut (Gamma1 18)) := finite_aut
  by_contra hu
  have h := Finite.card_subtype_lt (p := IsModular) hu
  rw [ModularCount.card_modularAut_gamma1] at h
  exact (not_lt_of_ge card_aut_le) h

theorem card_aut : Nat.card (Aut (Gamma1 18)) = 12 := by
  let : Finite (Aut (Gamma1 18)) := finite_aut
  exact le_antisymm card_aut_le (ModularCount.card_modularAut_gamma1 ▸ Finite.card_subtype_le _)

theorem card_fieldAut : Nat.card (F18curve ≃ₐ[ℂ] F18curve) = 12 := by
  let : Finite (F18curve ≃ₐ[ℂ] F18curve) := finite_card_fieldAut_le.1
  refine le_antisymm finite_card_fieldAut_le.2 ?_
  simpa only [card_aut] using Nat.card_le_card_of_injective _ comap_injective

end

end Paper60.X18ModelWork.Automorphisms
