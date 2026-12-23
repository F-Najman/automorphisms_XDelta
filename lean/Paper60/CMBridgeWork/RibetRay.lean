import Paper60.CMBridgeWork.RibetModulus

/-! # From products at prime ideals to a Hecke character

One can discard a finite set of primes *before* testing the ray relation.
Here b includes the discarded primes and f is the candidate conductor
multiple. Only f contributes to the level bound. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms UniqueFactorizationMonoid
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
    {b f : Ideal (𝓞 K)}

/-- An arbitrary assignment of nonzero complex values to prime ideals.
Values on non-primes never enter the product of a nonzero ideal. -/
def primeProduct (v : Ideal (𝓞 K) → ℂˣ) (I : Ideal (𝓞 K)) : ℂˣ :=
  ((normalizedFactors I).map v).prod

theorem primeProduct_prime (v : Ideal (𝓞 K) → ℂˣ)
    {P : Ideal (𝓞 K)} (hP : P ≠ ⊥) (hp : P.IsPrime) : primeProduct v P = v P := by
  simp [primeProduct, normalizedFactors_irreducible (prime_of_isPrime hP hp).irreducible,
    normalize_eq]

def primeProductHom (v : Ideal (𝓞 K) → ℂˣ) (b : Ideal (𝓞 K)) : good b →* ℂˣ where
  toFun I := primeProduct v I.val
  map_one' := by change primeProduct v 1 = 1; simp only [primeProduct, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  map_mul' I J := by
    have hi : I.val ≠ 0 := (mem_good.mp I.property).1
    have hj : J.val ≠ 0 := (mem_good.mp J.property).1
    change primeProduct v (I.val * J.val) = primeProduct v I.val * primeProduct v J.val
    simp [primeProduct, normalizedFactors_mul hi hj]

/-- A ray relation only on integral generators coprime to b, without any
prescribed value at primes dividing b. -/
def RayRelation (σ : K →+* ℂ) (b f : Ideal (𝓞 K)) (v : Ideal (𝓞 K) → ℂˣ) : Prop :=
  ∀ a : 𝓞 K, a ≠ 0 → span {a} ⊔ b = ⊤ → a - 1 ∈ f →
    (primeProduct v (span {a}) : ℂ) = σ a

/-- Descend from the test away from b to the announced ray modulus f.
The auxiliary primes, including the residue characteristic of the
Galois representation, need not divide f. -/
theorem RayRelation.realize {v : Ideal (𝓞 K) → ℂˣ} (hv : RayRelation σ b f v)
    (hb : b ≠ ⊥) (ht : b ≠ ⊤) (hle : b ≤ f) :
    ∃ ξ : HeckeChar K σ f, ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ →
      P ⊔ b = ⊤ → ξ.toFun P = v P := by
  let F := primeProductHom v b
  let redf := (reduce hle).comp (residue b)
  let χ := infinity σ b / F.comp (principal b)
  have he (a : elements b) (ha : redf a = 1) : χ a = 1 := by
    have e : Ideal.Quotient.mk f a.val = 1 := by
      rw [← Ideal.Quotient.factor_mk hle a.val]
      exact congrArg Units.val ha
    have h := mem_good.mp (principal b a).property
    change infinity σ b a / F (principal b a) = 1
    apply div_eq_one.mpr
    apply Units.ext
    exact (hv a.val (mem_elements.mp a.property).1 h.2
      (Ideal.Quotient.eq.mp (e.trans (map_one _).symm))).symm
  have hw (a a' : elements b) (h : redf a = redf a') : χ a = χ a' := by
    obtain ⟨c,hc⟩ := residue_surjective ht (residue b a)⁻¹
    have hc' : redf c = (redf a)⁻¹ := by simp [redf,hc]
    apply mul_right_cancel (b := χ c)
    rw [← map_mul,← map_mul, he _ (by rw [map_mul,hc',mul_inv_cancel]),
      he _ (by rw [map_mul,← h,hc',mul_inv_cancel])]
  obtain ⟨τ,hτ⟩ := CharacterExtension.extend redf χ hw
  have ep (a : elements b) : F (principal b a) = prescription σ (τ.comp (reduce hle)) a := by
    change _ = infinity σ b a / τ (redf a)
    rw [hτ]
    exact (div_div_cancel _ _).symm
  obtain ⟨η,hη,hpart⟩ := IdealCharacters.realize F ep
  obtain ⟨ξ,heq⟩ := (descends_iff hb η hle).mpr ⟨τ,hpart⟩
  refine ⟨ξ, fun P hp hn hg ↦ ?_⟩
  rw [heq P hg, ← primeProduct_prime v hn hp]
  exact congrArg Units.val (DFunLike.congr_fun hη ⟨P,mem_good.mpr ⟨hn,hg⟩⟩)

theorem prime_away_of_norm {P : Ideal (𝓞 K)}
    (hc : Nat.Coprime (absNorm P) (absNorm b)) : P ⊔ b = ⊤ := by
  apply absNorm_eq_one_iff.mp
  have hl : absNorm (P ⊔ b) ∣ absNorm P := absNorm_dvd_absNorm_of_le le_sup_left
  have hr : absNorm (P ⊔ b) ∣ absNorm b := absNorm_dvd_absNorm_of_le le_sup_right
  exact (hc.coprime_dvd_left hl).eq_one_of_dvd hr

end
end Paper60.CMBridgeWork.IdealCharacters
