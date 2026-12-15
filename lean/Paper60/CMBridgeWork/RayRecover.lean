import Paper60.CMBridgeWork.RibetRay

/-! # Recovering the ray relation from prime values

A Hecke character determines the products of its prime values on ideals
away from the exceptional primes. On principal ideals, its defining law
then recovers the ray relation with the original modulus. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms UniqueFactorizationMonoid
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

/-- Agreement at the primes away from an ideal extends to every nonzero
ideal coprime to it. -/
theorem primeProduct_eq_of_away (ξ : HeckeChar K σ f) (v : Ideal (𝓞 K) → ℂˣ)
    (b : Ideal (𝓞 K))
    (hv : ∀ R : Ideal (𝓞 K), R.IsPrime → R ≠ ⊥ → R ⊔ b = ⊤ → ξ.toFun R = (v R : ℂ))
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hi : I ⊔ b = ⊤) :
    (primeProduct v I : ℂ) = ξ.toFun I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hI rfl).elim
  | h₂ I hu =>
    have e : I = 1 := (Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm
    subst I
    have e1 : ξ.toFun 1 = 1 := by rw [Ideal.one_eq_top, ξ.map_top]
    simp only [primeProduct, normalizedFactors_one, Multiset.map_zero,
      Multiset.prod_zero, Units.val_one, e1]
  | h₃ I R hI0 hR ih =>
    have hc := Ideal.isCoprime_iff_sup_eq.mpr hi
    have hRp := Ideal.isPrime_of_prime hR
    have hprod : primeProduct v (R * I) = primeProduct v R * primeProduct v I := by
      simp [primeProduct, normalizedFactors_mul hR.ne_zero hI0]
    rw [hprod, primeProduct_prime _ hR.ne_zero hRp, Units.val_mul, ξ.map_mul,
      hv R hRp hR.ne_zero (Ideal.isCoprime_iff_sup_eq.mp hc.of_mul_left_left),
      ih hI0 (Ideal.isCoprime_iff_sup_eq.mp hc.of_mul_left_right)]

/-- Use the auxiliary ideal `f * (n)` to exclude the exceptional primes
while keeping the ray congruence modulo `f`. -/
theorem rayRelation_of_away (ξ : HeckeChar K σ f) (hf : f ≠ ⊥)
    (v : Ideal (𝓞 K) → ℂˣ) (n : ℕ) (hn : n ≠ 0) (hn' : 1 < n)
    (hv : ∀ R : Ideal (𝓞 K), R.IsPrime → R ≠ ⊥ → R ⊔ span {(n : 𝓞 K)} = ⊤ →
      ξ.toFun R = (v R : ℂ)) :
    ∃ b : Ideal (𝓞 K), b ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≤ f ∧ RayRelation σ b f v := by
  let c := span {(n : 𝓞 K)}
  have hc : c ≠ ⊥ := span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn)
  have ht : c ≠ ⊤ := by
    rw [ne_eq, ← absNorm_eq_one_iff, show c = span {(n : 𝓞 K)} from rfl,
      Ideal.absNorm_span_natCast, RingOfIntegers.rank]
    exact (one_lt_pow₀ hn' Module.finrank_pos.ne').ne'
  refine ⟨f * c, mul_ne_zero hf hc, fun he ↦ ht (top_unique (he.ge.trans Ideal.mul_le_right)),
    Ideal.mul_le_left, ?_⟩
  intro a ha hab haf
  have ha0 : span {a} ≠ ⊥ := span_singleton_eq_bot.not.mpr ha
  have hac : span {a} ⊔ c = ⊤ :=
    top_unique (hab.ge.trans (sup_le_sup le_rfl Ideal.mul_le_right))
  exact (primeProduct_eq_of_away ξ v c hv _ ha0 hac).trans (ξ.map_span a ha haf)

end Paper60.CMBridgeWork.IdealCharacters
