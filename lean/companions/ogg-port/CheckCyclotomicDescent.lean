import CheckAnalyticGaloisConjugation
import Mathlib.NumberTheory.Cyclotomic.Gal
import Theorems.Thm_ModularCurve_exists_algEquiv_laurentBaseChange_coeffMap_eq_of_arithmeticGalois_comm
import Theorems.Thm_ValuationSubring_IsFrobeniusAt_apply_eq_pow_of_pow_eq_one

set_option autoImplicit false

/-! Cyclotomic restriction and effective descent of Fourier-field automorphisms. -/

namespace Paper60.OggPort

open ModularCurve AlgebraicCurve Paper60.OggHecke
open scoped Pointwise

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (N : ℕ) [NeZero N] (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)

local notation "K" => CyclotomicField N ℚ

local instance : IsCyclotomicExtension {N} ℚ K :=
  CyclotomicField.isCyclotomicExtension N ℚ

/-- The chosen primitive root generating the cyclotomic field. -/
def levelCyclotomicRoot : K := IsCyclotomicExtension.zeta N ℚ K

private theorem levelRoot_isPrimitive : IsPrimitiveRoot (levelCyclotomicRoot N) N :=
  IsCyclotomicExtension.zeta_spec N ℚ K

private theorem levelRoot_image_isPrimitive : IsPrimitiveRoot (κ (levelCyclotomicRoot N)) N :=
  (levelRoot_isPrimitive N).map_of_injective κ.injective

/-- Cyclotomic restriction, with a lift of `d` sending the chosen root to its `d)-th power. -/
def levelCyclotomicCharacter : Gal →* (ZMod N)ˣ :=
  (levelRoot_image_isPrimitive N κ).autToPow ℚ

private theorem levelRoot_pow_mod (m : ℕ) : κ (levelCyclotomicRoot N) ^ (m % N) = κ (levelCyclotomicRoot N) ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m N]
  rw [pow_add, pow_mul, (levelRoot_image_isPrimitive N κ).pow_eq_one, one_pow, mul_one]

/-- Equality of finite cyclotomic characters is characterized by the action on the
particular primitive root generating the embedded cyclotomic field. -/
theorem levelCyclotomicCharacter_eq_iff (s : Gal) (d : (ZMod N)ˣ) :
    levelCyclotomicCharacter N κ s = d ↔
      s (κ (levelCyclotomicRoot N)) = κ (levelCyclotomicRoot N) ^ (d : ZMod N).val := by
  have hs := (levelRoot_image_isPrimitive N κ).autToPow_spec ℚ s
  change κ (levelCyclotomicRoot N) ^ ((levelCyclotomicCharacter N κ s : (ZMod N)ˣ) : ZMod N).val =
    s (κ (levelCyclotomicRoot N)) at hs
  constructor
  · intro h
    simpa only [h] using hs.symm
  · intro h
    apply Units.ext
    apply ZMod.val_injective
    exact (levelRoot_image_isPrimitive N κ).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hs.trans h)

/-- Every automorphism of the cyclotomic constants lifts to the chosen algebraic closure. -/
theorem levelCyclotomicCharacter_surjective :
    Function.Surjective (levelCyclotomicCharacter N κ) := by
  intro d
  let : Algebra K ℚbar := κ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℚbar := IsScalarTower.of_algebraMap_eq fun r => (κ.commutes r).symm
  let e := IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))
  let t : K ≃ₐ[ℚ] K := e.symm d
  let s : Gal := t.liftNormal ℚbar
  refine ⟨s, (levelCyclotomicCharacter_eq_iff N κ s d).mpr ?_⟩
  have hc : s (κ (levelCyclotomicRoot N)) = κ (t (levelCyclotomicRoot N)) :=
    AlgEquiv.liftNormal_commutes t ℚbar (levelCyclotomicRoot N)
  have ht : t (levelCyclotomicRoot N) = (levelCyclotomicRoot N) ^ (d : ZMod N).val :=
    IsCyclotomicExtension.autEquivPow_symm_apply_zeta K
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)) d
  rw [hc, ht, map_pow]

/-- The kernel fixes exactly the image of the specified embedding of the cyclotomic field. -/
theorem levelCyclotomicCharacter_eq_one_iff_fixes (s : Gal) :
    levelCyclotomicCharacter N κ s = 1 ↔ ∀ x : K, s (κ x) = κ x := by
  rw [levelCyclotomicCharacter_eq_iff, Units.val_one, ZMod.val_one_eq_one_mod,
    levelRoot_pow_mod, pow_one]
  constructor
  · intro hs
    have hc : s.toAlgHom.comp κ = κ := by
      apply AlgHom.ext_of_adjoin_eq_top
        (IsCyclotomicExtension.adjoin_primitive_root_eq_top (levelRoot_isPrimitive N))
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hs
    exact DFunLike.congr_fun hc
  · exact fun h => h _

theorem levelCyclotomicCharacter_eq_one_of_fixes_root (s : Gal)
    (hs : s (κ (levelCyclotomicRoot N)) = κ (levelCyclotomicRoot N)) :
    levelCyclotomicCharacter N κ s = 1 := by
  rwa [levelCyclotomicCharacter_eq_iff, Units.val_one, ZMod.val_one_eq_one_mod,
    levelRoot_pow_mod, pow_one]

/-- An arithmetic Frobenius at a good prime is a lift of the paper's `σ_ℓ`. -/
theorem levelCyclotomicCharacter_of_isFrobeniusAt
    {ℓ : ℕ} [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ) :
    levelCyclotomicCharacter N κ s = primeDiamond hg := by
  apply (levelCyclotomicCharacter_eq_iff N κ s (primeDiamond hg)).mpr
  change s (κ (levelCyclotomicRoot N)) = κ (levelCyclotomicRoot N) ^ (ℓ : ZMod N).val
  rw [ZMod.val_natCast, levelRoot_pow_mod]
  exact ValuationSubring.IsFrobeniusAt.apply_eq_pow_of_pow_eq_one A s ℓ N hA hs
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).mpr hg).symm
    (κ (levelCyclotomicRoot N)) (levelRoot_image_isPrimitive N κ).pow_eq_one

variable (Δ : Subgroup (ZMod N)ˣ)

local notation "F" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ

open P2MW.S_ModularCurve_exists_algEquiv_laurentBaseChange_coeffMap_eq_of_arithmeticGalois_comm.W0A in
/-- Coefficient embedding of the cyclotomic Fourier field into the geometric field. -/
def cyclotomicFourierEmbedding : laurentBaseChange K F →+* Fa :=
  emb F κ.toRingHom

/-- An actual automorphism of the Fourier curve over the embedded cyclotomic field whose
scalar extension is the given arithmetic pullback. -/
def FourierAutDescendsToCyclotomic (a : Fa ≃ₐ[ℚbar] Fa) : Prop :=
  ∃ b : laurentBaseChange K F ≃ₐ[K] laurentBaseChange K F,
    ∀ f, a (cyclotomicFourierEmbedding N κ Δ f) = cyclotomicFourierEmbedding N κ Δ (b f)

omit [NeZero N] in
private theorem autorestriction_comm_of_conj_eq (s : Gal) (a : Fa ≃ₐ[ℚbar] Fa)
    (ha : arithmeticAutGaloisConj N Δ s a = a) (x : Fa) :
    a (arithmeticGalois F s • x) = arithmeticGalois F s • a x := by
  let G := arithmeticGalois F s
  have h := arithmeticAutGaloisConj_semilinear N Δ s a
  rw [ha] at h
  change SemilinearAut.ofAlgAut a = G * SemilinearAut.ofAlgAut a * G⁻¹ at h
  have hcomm : SemilinearAut.ofAlgAut a * G = G * SemilinearAut.ofAlgAut a := by
    calc
      SemilinearAut.ofAlgAut a * G = (G * SemilinearAut.ofAlgAut a * G⁻¹) * G :=
        congrArg (· * G) h
      _ = G * SemilinearAut.ofAlgAut a := by rw [mul_assoc, inv_mul_cancel, mul_one]
  exact congrArg (fun t : SemilinearAut ℚbar Fa => t • x) hcomm

/-- Invariance under the cyclotomic kernel gives an actual descended automorphism,
with agreement after extension of constants given by coefficient embedding. -/
theorem fourierAut_descendsToCyclotomic_of_invariant (a : Fa ≃ₐ[ℚbar] Fa)
    (hfix : ∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → arithmeticAutGaloisConj N Δ s a = a) :
    FourierAutDescendsToCyclotomic N κ Δ a := by
  obtain ⟨b, hb⟩ := ModularCurve.exists_algEquiv_laurentBaseChange_coeffMap_eq_of_arithmeticGalois_comm
    F K κ.toRingHom a (fun s hs x => autorestriction_comm_of_conj_eq N Δ s a
      (hfix s ((levelCyclotomicCharacter_eq_one_iff_fixes N κ s).mpr hs)) x)
  exact ⟨b, fun f => Subtype.ext (hb f (cyclotomicFourierEmbedding N κ Δ f) rfl)⟩

#print axioms levelCyclotomicCharacter_eq_iff
#print axioms levelCyclotomicCharacter_surjective
#print axioms levelCyclotomicCharacter_eq_one_iff_fixes
#print axioms levelCyclotomicCharacter_of_isFrobeniusAt
#print axioms fourierAut_descendsToCyclotomic_of_invariant

end
end Paper60.OggPort
