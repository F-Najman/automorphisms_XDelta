import Paper60.CMBridgeWork.RibetRay
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-! # From finite arithmetic Frobenius values to ray congruences

The prime-ideal hypothesis only concerns Frobenius elements in a finite
abelian extension. Tau Ceti's ray-class reciprocity law gives a common
Artin symbol for congruent principal generators. The lifts to the group
of the original character need not be unique. -/

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open UniqueFactorizationMonoid
open scoped NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] {U k : Type} [Group U] [NormedField k]
    {π : U →* (L ≃ₐ[K] L)} {ψ : U →* kˣ} {ι : ℂ ≃+* k} {v : Ideal (𝓞 K) → ℂˣ}
    {b f P : Ideal (𝓞 K)}

/-- At each prime of K outside b, the indicated weight has a lift whose
image in the finite Galois group is an arithmetic Frobenius. -/
def FrobeniusLifts (b : Ideal (𝓞 K)) (π : U →* (L ≃ₐ[K] L))
    (ψ : U →* kˣ) (ι : ℂ ≃+* k) (v : Ideal (𝓞 K) → ℂˣ) : Prop :=
  ∀ R : Ideal (𝓞 K), R.IsPrime → R ≠ ⊥ → R ⊔ b = ⊤ →
    ∃ s : U, (ψ s : k) = ι (v R : ℂ) ∧
      ∃ W : Ideal (𝓞 L), W.IsPrime ∧ W.LiesOver R ∧ IsArithFrobAt (𝓞 K) (π s) W

/-- The arithmetic Frobenius lifts multiply to a lift of the Artin symbol.
In particular no presentation of a general ideal by chosen generators
enters the Frobenius hypothesis. -/
theorem FrobeniusLifts.product (h : FrobeniusLifts b π ψ ι v)
    {𝔪 : Modulus K} (ha : IsAdmissibleModulus K L 𝔪)
    (hb : ∀ I : Ideal (𝓞 K), I ∈ good b → I ∈ integralIdealsPrimeTo 𝔪)
    (I : Ideal (𝓞 K)) (hi : I ∈ good b) :
    ∃ s : U, (ψ s : k) = ι (primeProduct v I : ℂ) ∧
      π s = rayClassArtinMap 𝔪 ha (TauCeti.GlobalNumberFields.idealClass 𝔪 ⟨I, hb I hi⟩) := by
  let A := (rayClassArtinMap 𝔪 ha).comp (TauCeti.GlobalNumberFields.idealClass 𝔪)
  change ∃ s : U, (ψ s : k) = _ ∧ π s = A ⟨I, hb I hi⟩
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact ((mem_good.mp hi).1 rfl).elim
  | h₂ I hu =>
    have e : I = 1 := (Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm
    subst I
    refine ⟨1, ?_, ?_⟩
    · simp only [primeProduct, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero,
        map_one, Units.val_one]
    · exact (map_one π).trans (map_one A).symm
  | h₃ I R hI hR ih =>
    have hc := Ideal.isCoprime_iff_sup_eq.mpr (mem_good.mp hi).2
    have hr : R ∈ good b := mem_good.mpr ⟨hR.ne_zero,
      Ideal.isCoprime_iff_sup_eq.mp hc.of_mul_left_left⟩
    have hi' : I ∈ good b := mem_good.mpr ⟨hI,
      Ideal.isCoprime_iff_sup_eq.mp hc.of_mul_left_right⟩
    have hRp := Ideal.isPrime_of_prime hR
    obtain ⟨s, hs, W, hW, hWR, hw⟩ := h R hRp hR.ne_zero (mem_good.mp hr).2
    obtain ⟨t, ht, ht'⟩ := ih hi'
    let R' : integralIdealsPrimeTo 𝔪 := ⟨R, hb R hr⟩
    have : W.LiesOver (R' : Ideal (𝓞 K)) := hWR
    have := ha.isUnramifiedAt_of_integralIdealsPrimeTo R' W
    have hs' : π s = A R' := NumberField.isArithFrobAt_eq_of_isUnramifiedAt hw
      (isArithFrobAt_rayClassArtinMap_idealClass ha R' W)
    refine ⟨s*t, ?_, ?_⟩
    · have hprod : primeProduct v (R * I) = primeProduct v R * primeProduct v I :=
        by simp [primeProduct, normalizedFactors_mul hR.ne_zero hI]
      rw [map_mul, Units.val_mul, hs, ht, hprod, primeProduct_prime _ hR.ne_zero hRp,
        Units.val_mul, map_mul]
    · rw [map_mul, hs', ht', ← map_mul]
      rfl

/-- Finite reciprocity at one precision. The kernel comparison is a
condition on the finite quotient of the character, independent of ideals. -/
theorem FrobeniusLifts.congr (h : FrobeniusLifts b π ψ ι v)
    (hf : b ≤ f) (hp : b ≤ P) {m : ℕ} (hm : f * P ^ m ≠ ⊥)
    (ha : IsAdmissibleModulus K L (Modulus.ofIdeal (f * P ^ m) hm))
    {ε : ℝ} (hε : ∀ s t, π s = π t → ‖(ψ s : k) - (ψ t : k)‖ ≤ ε)
    (a c : 𝓞 K) (ha0 : a ≠ 0) (hab : span {a} ⊔ b = ⊤) (hc0 : c ≠ 0)
    (hcb : span {c} ⊔ b = ⊤) (hac : a - c ∈ f * P ^ m) :
    ‖ι (primeProduct v (span {a}) : ℂ) - ι (primeProduct v (span {c}) : ℂ)‖ ≤ ε := by
  let 𝔪 := Modulus.ofIdeal (f * P ^ m) hm
  have hb (I : Ideal (𝓞 K)) (hi : I ∈ good b) : I ∈ integralIdealsPrimeTo 𝔪 := by
    obtain ⟨hi0, hsup⟩ := mem_good.mp hi
    have hcop := Ideal.isCoprime_iff_sup_eq.mpr hsup
    refine Modulus.mem_integralIdealsPrimeTo.mpr
      (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨hi0, Ideal.isCoprime_iff_sup_eq.mp ?_⟩)
    exact (hcop.of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.mpr hf)).mul_right
      (hcop.of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.mpr hp)).pow_right
  have ha' := mem_good.mpr ⟨span_singleton_eq_bot.not.mpr ha0, hab⟩
  have hc' := mem_good.mpr ⟨span_singleton_eq_bot.not.mpr hc0, hcb⟩
  obtain ⟨s, hs, he⟩ := h.product ha hb _ ha'
  obtain ⟨t, ht, he'⟩ := h.product ha hb _ hc'
  rw [← hs, ← ht]
  apply hε
  rw [he, he']
  exact congrArg (rayClassArtinMap 𝔪 ha) (idealClass_span_eq_of_sub_mem
    (hb _ hc') (hb _ ha') hac (fun _ hw ↦ (Finset.notMem_empty _ hw).elim))

#print axioms FrobeniusLifts.product
#print axioms FrobeniusLifts.congr

end
end Paper60.CMBridgeWork.IdealCharacters
