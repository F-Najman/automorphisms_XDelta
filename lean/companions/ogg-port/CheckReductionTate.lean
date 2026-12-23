import CheckReductionTateTorsion
import CheckSpecializationInjective
import Theorems.Thm_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Theorems.Thm_ModularCurve_qExpFrobeniusPushforwardModL_eq_qExpArithFrobC_smul

/-!
# Reduction and the Tate module of an intermediate modular curve

Reduction at a good prime ℓ identifies the p-adic Tate modules for p ≠ ℓ.
The identification is coordinatewise reduction of Picard classes. It transports
arithmetic Frobenius to the power map on coefficients, and geometric
automorphisms to their specializations, using the field action throughout.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.Specialization

open AlgebraicCurve ModularCurve IsLocalRing
open Paper60.OggHecke.PeriodTate
open scoped TensorProduct

noncomputable section

/-- Bijections on each p-power torsion subgroup suffice, even when f has
a kernel. The lifts at consecutive levels are compatible by uniqueness. -/
theorem tateMap_bijective_of_torsion {M M' : Type} [AddCommGroup M] [AddCommGroup M']
    (p : ℕ) [Fact p.Prime] (f : M →+ M')
    (h : ∀ n : ℕ, Set.BijOn f {x : M | p ^ n • x = 0} {y : M' | p ^ n • y = 0}) :
    Function.Bijective (tateMap p f) := by
  have ht {B : Type} [AddCommGroup B] (x : TateModule p B) (n : ℕ) :
      p ^ n • (x : ℕ → B) n = 0 := by
    rw [← natCast_zsmul]
    exact TateModule.torsion x n
  constructor
  · intro x y he
    refine Subtype.ext (funext fun n => (h n).injOn (ht x n) (ht y n) ?_)
    exact congrArg (fun z : TateModule p M' => (z : ℕ → M') n) he
  intro y
  have hpre (n : ℕ) : ∃ x : M, p ^ n • x = 0 ∧ f x = (y : ℕ → M') n :=
    (h n).surjOn (ht y n)
  choose x hx he using hpre
  have hc (n : ℕ) : (p : ℤ) • x (n + 1) = x n := by
    rw [natCast_zsmul]
    apply (h n).injOn _ (hx n)
    · rw [map_nsmul, he, he, ← natCast_zsmul]
      exact TateModule.compat y n
    · change p ^ n • p • x (n + 1) = 0
      rw [← mul_nsmul, ← pow_succ', hx]
  exact ⟨⟨x, fun n => ⟨by rw [natCast_zsmul, hx], hc n⟩⟩, Subtype.ext (funext he)⟩

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => ℚbar ≃ₐ[ℚ] ℚbar

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N)
  (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
  (p : ℕ) [Fact p.Prime] (hpℓ : p ≠ ℓ)

local notation "Γ" => CohCarrier.GammaH N Δ
local notation "k" => ResidueField A
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fs" => qExpFunctionFieldC k Γ
local notation "Jₛ" => Pic0 k Fs
local notation "Ga" => SemilinearAut ℚbar Fa
local notation "Gs" => SemilinearAut k Fs

/-- The good-prime integral Tate comparison. -/
def reductionTateEquiv : TateModule p (JH N Δ) ≃ₗ[ℤ_[p]] TateModule p Jₛ :=
  LinearEquiv.ofBijective (tateMap p (reductionQExpModL A Γ))
    (tateMap_bijective_of_torsion p _ fun n =>
      reduction_bijOn_torsion N Δ hℓ A hA (p ^ n) (fun hd =>
        hpℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mp
          ((Fact.out : ℓ.Prime).dvd_of_dvd_pow hd)).symm))

local notation "rT" => reductionTateEquiv N Δ hℓ A hA p hpℓ

theorem reductionTateEquiv_apply (x : TateModule p (JH N Δ)) (n : ℕ) :
    (rT x : ℕ → Jₛ) n = reductionQExpModL A Γ ((x : ℕ → JH N Δ) n) := rfl

/-- Reduction after extending scalars to the p-adics. -/
abbrev reductionRationalTateEquiv :
    RationalTateModule p (JH N Δ) ≃ₗ[ℚ_[p]] RationalTateModule p Jₛ :=
  LinearEquiv.baseChange ℤ_[p] ℚ_[p] _ _ rT

local notation "rV" => reductionRationalTateEquiv N Δ hℓ A hA p hpℓ

section Frobenius

variable [CharP (ResidueField A) ℓ] [IsAlgClosed (ResidueField A)]
local notation "Fr" => qExpArithFrobC ℓ k Γ

/-- Arithmetic Frobenius acts on the special Picard group by raising
Laurent coefficients to the ℓth power. -/
theorem reductionTateEquiv_frobenius (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ)
    (x : TateModule p (JH N Δ)) :
    rT (JH.tateGaloisRep N Δ p σ x) = TateModule.rep p Jₛ Gs Fr (rT x) := by
  obtain ⟨hx, hred⟩ := exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
    N Δ hℓ A hA
  refine Subtype.ext (funext fun n => ?_)
  rw [reductionTateEquiv_apply, JH.tateGaloisRep_apply_coe,
    TateModule.rep_apply, reductionTateEquiv_apply,
    reductionQExpModL_gammaH_smul_of_isFrobeniusAt N Δ hℓ A hA hred σ hσ,
    qExpFrobeniusPushforwardModL_eq_qExpArithFrobC_smul k ℓ Γ hx]

theorem reductionTateEquiv_baseChange_frobenius (E : Type) [Field E] [Algebra ℤ_[p] E]
    (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ) (x : E ⊗[ℤ_[p]] TateModule p (JH N Δ)) :
    (LinearEquiv.baseChange ℤ_[p] E _ _ rT) ((JH.tateGaloisRep N Δ p σ).baseChange E x) =
      (TateModule.rep p Jₛ Gs Fr).baseChange E ((LinearEquiv.baseChange ℤ_[p] E _ _ rT) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
      LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul,
      reductionTateEquiv_frobenius N Δ hℓ A hA p hpℓ σ hσ]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem reductionRationalTateEquiv_frobenius (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ)
    (x : RationalTateModule p (JH N Δ)) :
    rV (rationalGaloisRep p (JH N Δ) Gal σ x) = rationalGaloisRep p Jₛ Gs Fr (rV x) :=
  reductionTateEquiv_baseChange_frobenius N Δ hℓ A hA p hpℓ ℚ_[p] σ hσ x

end Frobenius

section Automorphisms

variable (hg : 0 < genusFF ℚbar (xHFunctionFieldBar N Δ))
local notation "sp" => specialization N Δ hℓ A hA hg

theorem reductionTateEquiv_specialization (τ : Fa ≃ₐ[ℚbar] Fa)
    (x : TateModule p (JH N Δ)) :
    rT (TateModule.rep p (JH N Δ) Ga (SemilinearAut.ofAlgAut τ) x) =
      TateModule.rep p Jₛ Gs (SemilinearAut.ofAlgAut (sp τ)) (rT x) :=
  Subtype.ext (funext fun n => specialization_pic0 N Δ hℓ A hA hg τ ((x : ℕ → JH N Δ) n))

theorem reductionTateEquiv_baseChange_specialization (E : Type) [Field E] [Algebra ℤ_[p] E]
    (τ : Fa ≃ₐ[ℚbar] Fa) (x : E ⊗[ℤ_[p]] TateModule p (JH N Δ)) :
    (LinearEquiv.baseChange ℤ_[p] E _ _ rT)
      ((TateModule.rep p (JH N Δ) Ga (SemilinearAut.ofAlgAut τ)).baseChange E x) =
      (TateModule.rep p Jₛ Gs (SemilinearAut.ofAlgAut (sp τ))).baseChange E
        ((LinearEquiv.baseChange ℤ_[p] E _ _ rT) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
      LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul,
      reductionTateEquiv_specialization N Δ hℓ A hA p hpℓ hg τ]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem reductionRationalTateEquiv_specialization (τ : Fa ≃ₐ[ℚbar] Fa)
    (x : RationalTateModule p (JH N Δ)) :
    rV (rationalGaloisRep p (JH N Δ) Ga (SemilinearAut.ofAlgAut τ) x) =
      rationalGaloisRep p Jₛ Gs (SemilinearAut.ofAlgAut (sp τ)) (rV x) :=
  reductionTateEquiv_baseChange_specialization N Δ hℓ A hA p hpℓ hg ℚ_[p] τ x

end Automorphisms

#print axioms tateMap_bijective_of_torsion
#print axioms reductionTateEquiv
#print axioms reductionTateEquiv_apply
#print axioms reductionRationalTateEquiv
#print axioms reductionTateEquiv_frobenius
#print axioms reductionTateEquiv_baseChange_frobenius
#print axioms reductionRationalTateEquiv_frobenius
#print axioms reductionTateEquiv_specialization
#print axioms reductionTateEquiv_baseChange_specialization
#print axioms reductionRationalTateEquiv_specialization

end

end Paper60.Specialization
