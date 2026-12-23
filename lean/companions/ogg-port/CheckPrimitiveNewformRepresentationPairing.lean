import CheckIntermediateTateEigenforms
import CheckFrobenius
import Theorems.Thm_ModularCurve_exists_diamondCyclotomicSimilitudePairing_rationalTateModule_jH
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # The Frobenius pairing on actual intermediate Tate eigenspaces -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

section Pairing

variable {R K V : Type*} [Field R] [Field K] [CharZero K] [Algebra R K]
  [AddCommGroup V] [Module R V]

omit [CharZero K] in
private theorem baseChange_bilin_relation
    (B C : LinearMap.BilinForm R V) (f g f' g' : Module.End R V) (c : R)
    (h : ∀ x y, B (f x) (g y) = c * C (f' x) (g' y)) :
    ∀ x y, B.baseChange K (f.baseChange K x) (g.baseChange K y) =
      algebraMap R K c * C.baseChange K (f'.baseChange K x) (g'.baseChange K y) := by
  let L : LinearMap.BilinForm K (K ⊗[R] V) :=
    (B.baseChange K).compl₁₂ (f.baseChange K) (g.baseChange K)
  let L' : LinearMap.BilinForm K (K ⊗[R] V) :=
    algebraMap R K c • (C.baseChange K).compl₁₂ (f'.baseChange K) (g'.baseChange K)
  have he : L = L' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    apply TensorProduct.AlgebraTensorModule.ext
    intro b y
    simp [L, L', Algebra.smul_def, h, mul_assoc]
  intro x y
  exact congrArg (fun L : LinearMap.BilinForm K (K ⊗[R] V) => L x y) he

private theorem baseChange_bilin_alt (B : LinearMap.BilinForm R V) (hB : B.IsAlt) :
    (B.baseChange K).IsAlt := by
  have he : (B.baseChange K).flip = B.flip.baseChange K := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    apply TensorProduct.AlgebraTensorModule.ext
    intro b y
    simp [mul_comm a b]
  have h := baseChange_bilin_relation (K := K) B B.flip 1 1 1 1 (-1) (fun x y => by
    simp [← hB.neg_eq x y])
  intro x
  have hx := h x x
  rw [← he] at hx
  simp only [map_neg, map_one, LinearMap.baseChange_one, one_apply_eq_self,
    neg_mul, one_mul] at hx
  change B.baseChange K x x = -B.baseChange K x x at hx
  linear_combination hx / 2

omit [CharZero K] in
private theorem baseChange_bilin_nondegenerate [FiniteDimensional R V]
    (B : LinearMap.BilinForm R V) (hB : B.Nondegenerate) :
    (B.baseChange K).Nondegenerate := by
  classical
  let b := Module.finBasis R V
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange K)).mpr
  have hm : LinearMap.BilinForm.toMatrix (b.baseChange K) (B.baseChange K) =
      (LinearMap.BilinForm.toMatrix b B).map (algebraMap R K) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Algebra.algebraMap_eq_smul_one]
  rw [hm]
  change ((algebraMap R K).mapMatrix (LinearMap.BilinForm.toMatrix b B)).det ≠ 0
  rw [← RingHom.map_det, ← map_zero (algebraMap R K)]
  exact (algebraMap R K).injective.ne ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB)

/-- A nondegenerate pairing that makes each Hecke generator self-adjoint
stays nondegenerate on every simultaneous eigenspace when the eigenspaces span. -/
private theorem separatingLeft_restrict_heckeEigenspace
    {J : Type*} (T : J → Module.End R V) (B : LinearMap.BilinForm R V)
    (hB : B.SeparatingLeft) (hT : ∀ j x y, B (T j x) y = B x (T j y))
    (hspan : (⨆ b : J → R, heckeEigenspace T b) = ⊤) (a : J → R) :
    (B.compl₁₂ (heckeEigenspace T a).subtype (heckeEigenspace T a).subtype).SeparatingLeft := by
  intro x hx
  apply Subtype.ext
  apply hB x.val
  have hall : ∀ b : J → R, heckeEigenspace T b ≤ (B x.val).ker := by
    intro b y hy
    rcases eq_or_ne b a with rfl | hne
    · exact hx ⟨y, hy⟩
    · obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
        by_contra! h
        exact hne (funext h).symm
      have h := hT j x.val y
      rw [mem_heckeEigenspace_iff.mp x.property j, mem_heckeEigenspace_iff.mp hy j,
        map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
      apply LinearMap.mem_ker.mpr
      by_contra hz
      exact hj (mul_right_cancel₀ hz h)
  intro y
  exact LinearMap.mem_ker.mp (iSup_le hall (hspan.symm ▸ Submodule.mem_top))

end Pairing

section Intermediate

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "V" => TateModule p (JH M H)
local notation "W" => k ⊗[ℤ_[p]] V
local notation "T" => intermediateGoodTateOperator M H S p k
local notation "ρ" => intermediateTateRepresentation M H p k
omit [NeZero M] [CharZero k] in
private theorem cancelBaseChange_intertwines (f : Module.End ℤ_[p] V) (x : W) :
    let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] k k V
    e.symm (f.baseChange k x) = (f.baseChange ℚ_[p]).baseChange k (e.symm x) := by
  dsimp only
  rw [LinearMap.baseChange_baseChange]
  simp

/-- After extending scalars, the arithmetic Tate module has an alternating
pairing for which the good Hecke and diamond operators are self-adjoint.
Arithmetic Frobenius scales it by `ℓ` after applying the native diamond in
the first argument. -/
theorem exists_intermediateTate_frobeniusPairing :
    ∃ B : LinearMap.BilinForm k W, B.IsAlt ∧ B.Nondegenerate ∧
      (∀ j x y, B (T j x) y = B x (T j y)) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M), ℓ ≠ p →
        ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
          ∀ σ : Gal, A.IsFrobeniusAt σ ℓ → ∀ x y,
            B (T (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM))) (ρ σ x)) (ρ σ y) = (ℓ : k) * B x y) ∧
      ∀ (σ : Gal) (c : ℕ) (hc : c.Coprime M),
        (∀ ζ : AlgebraicClosure ℚ, ζ ^ M = 1 → σ ζ = ζ ^ c) →
          ∀ x y, B (T (.inr (ZMod.unitOfCoprime c hc)) (ρ σ x)) (ρ σ y) =
            algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv) : ℤ_[p]) *
              B x y := by
  obtain ⟨B, hT, hD, hAlt, hNd, hF, hC⟩ :=
    ModularCurve.exists_diamondCyclotomicSimilitudePairing_rationalTateModule_jH M p H
      (heckeDiamondInputsHAll M H)
  let : Module.Finite ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] k k V
  let Bk := LinearMap.BilinForm.baseChange k B
  refine ⟨Bk.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact baseChange_bilin_alt B hAlt (e.symm x)
  · apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    apply e.symm.injective
    rw [map_zero]
    apply (baseChange_bilin_nondegenerate (K := k) B
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hNd)).1
    intro y
    obtain ⟨y, rfl⟩ := e.symm.surjective y
    exact hx y
  · intro j x y
    let u := tateGenOpH M H S p (TateComparison.toGen M S j)
    change Bk (e.symm (u.baseChange k x)) (e.symm y) =
      Bk (e.symm x) (e.symm (u.baseChange k y))
    rw [cancelBaseChange_intertwines, cancelBaseChange_intertwines]
    have h : ∀ x y, B (u.baseChange ℚ_[p] x) y = B x (u.baseChange ℚ_[p] y) := by
      rcases j with ℓ | d
      · exact hT ℓ.val ℓ.property.1
      · exact hD d
    simpa only [map_one, LinearMap.baseChange_one, one_apply_eq_self, one_mul] using
      baseChange_bilin_relation (K := k) B B (u.baseChange ℚ_[p]) 1 1 (u.baseChange ℚ_[p]) 1
        (by simpa using h) (e.symm x) (e.symm y)
  · intro ℓ hℓ hℓM hℓp A hA σ hσ x y
    let D := tateGenOpH M H S p (CohCarrier.Gen.dia (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
    let F := JH.tateGaloisRep M H p σ
    change Bk (e.symm (D.baseChange k (F.baseChange k x))) (e.symm (F.baseChange k y)) =
      (ℓ : k) * Bk (e.symm x) (e.symm y)
    rw [cancelBaseChange_intertwines, cancelBaseChange_intertwines,
      cancelBaseChange_intertwines]
    simpa only [map_natCast, LinearMap.baseChange_mul, LinearMap.baseChange_one,
      one_apply_eq_self, mul_apply_eq_comp] using
      baseChange_bilin_relation (K := k) B B (D.baseChange ℚ_[p] * F.baseChange ℚ_[p])
        (F.baseChange ℚ_[p]) 1 1 (ℓ : ℚ_[p]) (hF ℓ hℓ hℓM hℓp A hA σ hσ)
        (e.symm x) (e.symm y)
  · intro σ c hc hσ x y
    let D := tateGenOpH M H S p (CohCarrier.Gen.dia (ZMod.unitOfCoprime c hc))
    let F := JH.tateGaloisRep M H p σ
    let z : ℤ_[p] := ↑(cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv)
    change Bk (e.symm (D.baseChange k (F.baseChange k x))) (e.symm (F.baseChange k y)) =
      algebraMap ℤ_[p] k z * Bk (e.symm x) (e.symm y)
    rw [cancelBaseChange_intertwines, cancelBaseChange_intertwines,
      cancelBaseChange_intertwines]
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] k]
    simpa only [LinearMap.baseChange_mul, LinearMap.baseChange_one, one_apply_eq_self,
      mul_apply_eq_comp] using
      baseChange_bilin_relation (K := k) B B (D.baseChange ℚ_[p] * F.baseChange ℚ_[p])
        (F.baseChange ℚ_[p]) 1 1 (algebraMap ℤ_[p] ℚ_[p] z) (hC σ c hc hσ)
        (e.symm x) (e.symm y)

/-- Every actual simultaneous eigenspace inherits a nondegenerate alternating pairing.
The similitude multiplier is the residue characteristic divided by the native
diamond eigenvalue. The multiplicative statement also exposes that convention. -/
theorem exists_intermediateTateEigenrepresentation_frobeniusPairing [IsAlgClosed k]
    (a : IntermediateTateEigencharacters M H S p k) :
    ∃ B : LinearMap.BilinForm k (heckeEigenspace T a.val), B.IsAlt ∧ B.Nondegenerate ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M), ℓ ≠ p →
        ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
          ∀ σ : Gal, A.IsFrobeniusAt σ ℓ → ∀ x y,
            a.val (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM))) *
              B (intermediateTateEigenrepresentation M H S p k a σ x)
                (intermediateTateEigenrepresentation M H S p k a σ y) =
              (ℓ : k) * B x y) ∧
      ∀ (σ : Gal) (c : ℕ) (hc : c.Coprime M),
        (∀ ζ : AlgebraicClosure ℚ, ζ ^ M = 1 → σ ζ = ζ ^ c) →
          ∀ x y, a.val (.inr (ZMod.unitOfCoprime c hc)) *
            B (intermediateTateEigenrepresentation M H S p k a σ x)
              (intermediateTateEigenrepresentation M H S p k a σ y) =
            algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv) : ℤ_[p]) *
              B x y := by
  let : Module.Finite ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  obtain ⟨B, hAlt, hNd, hT, hF, hC⟩ := exists_intermediateTate_frobeniusPairing M H S p k
  let E := heckeEigenspace T a.val
  let BE : LinearMap.BilinForm k E := B.compl₁₂ E.subtype E.subtype
  have hspan : (⨆ b : GoodHeckeGen M S → k, heckeEigenspace T b) = ⊤ :=
    heckeEigenspace_iSup_eq_top_of_isSemisimple T
      (fun i j _ => intermediateGoodTate_commute M H S p k i j)
      (intermediateGoodTate_isSemisimple M H S p k)
  have hBE : BE.SeparatingLeft :=
    separatingLeft_restrict_heckeEigenspace T B hNd.1 hT hspan a.val
  have haltE : BE.IsAlt := fun x => hAlt x.val
  have hndE : BE.Nondegenerate := by
    refine ⟨hBE, fun x hx => hBE x ?_⟩
    intro y
    simpa [hx y] using haltE.neg_eq x y
  refine ⟨BE, haltE, hndE, ?_, ?_⟩
  · intro ℓ hℓ hℓM hℓp A hA σ hσ x y
    let F := intermediateTateEigenrepresentation M H S p k a σ
    have h := hF ℓ hℓ hℓM hℓp A hA σ hσ x.val y.val
    change B (T _ (F x).val) (F y).val = (ℓ : k) * B x.val y.val at h
    rw [mem_heckeEigenspace_iff.mp (F x).property, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact h
  · intro σ c hc hσ x y
    let F := intermediateTateEigenrepresentation M H S p k a σ
    have h := hC σ c hc hσ x.val y.val
    change B (T _ (F x).val) (F y).val = _ at h
    rw [mem_heckeEigenspace_iff.mp (F x).property, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact h


omit [CharZero k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
/-- The arithmetic Frobenius quadratic on an actual good Hecke and diamond
eigenspace. The coefficient of the square is the native diamond eigenvalue. -/
theorem intermediateTateEigenrepresentation_frobeniusQuadratic
    (a : IntermediateTateEigencharacters M H S p k)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ) :
    let F := intermediateTateEigenrepresentation M H S p k a σ
    let d := ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)
    ∀ x, a.val (.inr d) • F (F x) - a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩) • F x + ℓ • x = 0 := by
  let d := ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)
  let t : GoodHeckeGen M S := .inl ⟨ℓ, hℓ, hℓM, hℓS⟩
  let D := tateGenOpH M H S p (CohCarrier.Gen.dia d)
  let U := tateGenOpH M H S p (CohCarrier.Gen.T ℓ hℓ hℓS hℓM)
  let F₀ := JH.tateGaloisRep M H p σ
  have h₀ : D * F₀ ^ 2 + ℓ • 1 = U * F₀ := by
    apply LinearMap.ext
    intro x
    rw [pow_two]
    change D (F₀ (F₀ x)) + ℓ • x = U (F₀ x)
    have h := frobeniusQuadratic_tateModule_jH M p H S hℓ hℓS hℓM hℓp A hA σ hσ x
    calc
      _ = (D (F₀ (F₀ x)) - U (F₀ x) + ℓ • x) + U (F₀ x) := by abel
      _ = _ := by
        change D (F₀ (F₀ x)) - U (F₀ x) + ℓ • x = 0 at h
        rw [h, zero_add]
  have h₁ : T (.inr d) * ρ σ ^ 2 + ℓ • 1 = T t * ρ σ := by
    let φ := (Module.End.baseChangeHom ℤ_[p] k V).toRingHom
    have hD : φ D = T (.inr d) := rfl
    have hU : φ U = T t := rfl
    have hF : φ F₀ = ρ σ := rfl
    have h := congrArg φ h₀
    simpa only [map_add, map_mul, map_pow, map_nsmul, map_one, hD, hU, hF] using h
  let F := intermediateTateEigenrepresentation M H S p k a σ
  change ∀ x, a.val (.inr d) • F (F x) - a.val t • F x + ℓ • x = 0
  intro x
  apply Subtype.ext
  rw [pow_two] at h₁
  have h := LinearMap.congr_fun h₁ x.val
  change T (.inr d) (F (F x)).val + ℓ • x.val = T t (F x).val at h
  rw [mem_heckeEigenspace_iff.mp (F (F x)).property (.inr d),
    mem_heckeEigenspace_iff.mp (F x).property t] at h
  change a.val (.inr d) • (F (F x)).val - a.val t • (F x).val + ℓ • x.val = 0
  calc
    _ = (a.val (.inr d) • (F (F x)).val + ℓ • x.val) - a.val t • (F x).val := by abel
    _ = 0 := by rw [h, sub_self]

end Intermediate

#print axioms exists_intermediateTate_frobeniusPairing
#print axioms exists_intermediateTateEigenrepresentation_frobeniusPairing
#print axioms intermediateTateEigenrepresentation_frobeniusQuadratic

end

end Paper60.OggPort
