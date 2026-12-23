import Paper60.CMBridgeWork.HeckeCharCount

/-! # Lemma 6.2 for an arbitrary odd character at a fixed ideal

We inflate ω to N = N(f), since N(f) belongs to f. The CRT factors of the
residue unit group are those modulo f + (p ^ v_p(N)). Each local character is
required to have exact conductor and to restrict to the *inverse* of ωₚ.
The inequality also holds for odd characters which fail the conductor test:
then the relevant character sets are empty. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open DimensionBridge
variable {N D : ℕ}


open EvenCharacterTypes (localChar)

/-- The principal-ideal condition of Lemma 6.2, on the integers prime to N. -/
def OnIntegers (ξ : HeckeChar K σ f) (ω : (ZMod N)ˣ →* ℂˣ) : Prop :=
  ∀ (u : (ZMod N)ˣ) (z : ℤ), (z : ZMod N) = u.val →
    ξ.toFun (span {(z : 𝓞 K)}) = (z : ℂ) * (ω u : ℂ)

theorem onIntegers_iff [NeZero N] (ξ : HeckeChar K σ f) (h : absNorm f ∣ N)
    (ω : (ZMod N)ˣ →* ℂˣ) : OnIntegers ξ ω ↔ (part ξ).comp (integers h) = ω⁻¹ := by
  constructor
  · intro hn
    apply MonoidHom.ext
    intro u
    let z : ℤ := ((u : ZMod N).val : ℤ) + N
    have hz : (z : ZMod N) = u.val := by simp [z]
    have h0 : (z : ℂ) ≠ 0 := by
      have hp : 0 < z := by unfold z; have := NeZero.pos N; omega
      exact_mod_cast hp.ne'
    have he := part_mul_span ξ h u z hz
    rw [hn u z hz,mul_left_comm] at he
    rw [MonoidHom.inv_apply,eq_inv_iff_mul_eq_one]
    apply Units.ext
    rw [Units.val_mul,Units.val_one,MonoidHom.comp_apply]
    exact mul_left_cancel₀ h0 (he.trans (mul_one _).symm)
  · intro hr u z hz
    have he := part_mul_span ξ h u z hz
    have eq := DFunLike.congr_fun hr u
    rw [MonoidHom.comp_apply,MonoidHom.inv_apply] at eq
    rw [eq,Units.val_inv_eq_inv_val] at he
    rw [← he,mul_comm _ (ω u : ℂ),mul_inv_cancel_left₀ (ω u).ne_zero]

/-- The p-component of an integral ideal in the finite residue ring. -/
def piece (f : Ideal (𝓞 K)) (p : PF N) := f ⊔ rationalPart K p

theorem piece_dvd [NeZero N] (h : absNorm f ∣ N) (p : PF N) :
    absNorm (piece f p) ∣ (p : ℕ) ^ N.factorization p := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hc : absNorm (piece f p) ∣ N := (absNorm_dvd_absNorm_of_le le_sup_left).trans h
  have hd : absNorm (piece f p) ∣ absNorm (rationalPart K p) :=
    absNorm_dvd_absNorm_of_le le_sup_right
  have he : absNorm (rationalPart K p) =
      (p : ℕ) ^ (Module.finrank ℚ K * N.factorization p) := by
    rw [rationalPart,← span_singleton_pow,map_pow,absNorm_span_singleton]
    have e : ((p : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [e,Algebra.norm_algebraMap,RingOfIntegers.rank,pow_mul]
    simp
  rw [he] at hd
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  rw [hi] at hc ⊢
  exact pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mp hc)

/-- Restriction to the finite p-part of the rational integers, with
exact conductor in the p-part of the ring of integers. -/
abbrev LocalParts [NeZero N] (h : absNorm f ∣ N) (ω : (ZMod N)ˣ →* ℂˣ) (p : PF N) :=
  LocalAllowed (piece_dvd h p) (localChar N ω⁻¹ p)

theorem odd_product [NeZero N] (h : absNorm f ∣ N) (ω : (ZMod N)ˣ →* ℂˣ) :
    Nat.card {ρ : FinPart f // Exact ρ ∧ ρ.comp (integers h) = ω⁻¹} =
      ∏ p : PF N, Nat.card (LocalParts h ω p) := by
  let F : PF N → Ideal (𝓞 K) := piece f
  have hc : Pairwise fun i j ↦ IsCoprime (F i) (F j) := pairwise_over fun _ ↦ le_sup_right
  have hf : f = ⨅ p, F p := parts_reassemble h
  have e := residue_product F hc hf h (piece_dvd h) (MulChar.ofUnitHom ω⁻¹)
  unfold LocalAllowed at e
  rw [show (MulChar.ofUnitHom ω⁻¹).toUnitHom = ω⁻¹ by ext; simp] at e
  exact e

theorem count_odd [NeZero N] (σ : K →+* ℂ) (h : absNorm f ∣ N)
    (ω : (ZMod N)ˣ →* ℂˣ) :
    Nat.card {ξ : HeckeChar K σ f // ξ.IsPrimitive ∧ OnIntegers ξ ω} = classNumber K *
      Nat.card {ρ : FinPart f // Exact ρ ∧ ρ.comp (integers h) = ω⁻¹ ∧ Compatible σ ρ} := by
  have hf : f ≠ ⊥ := fun e ↦ NeZero.ne N
    (Nat.eq_zero_of_zero_dvd (by simpa only [e,absNorm_bot] using h))
  exact count_via_parts hf (fun ρ ↦ ρ.comp (integers h) = ω⁻¹)
    (fun ξ ↦ OnIntegers ξ ω) (fun ξ ↦ onIntegers_iff ξ h ω)

/-- **Lemma 6.2**, indexed by precisely the primes of N(f). The level N here
is the norm, and an odd ω may already be inflated from any divisor. -/
theorem lemma62_odd (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) [NeZero N] (hn : absNorm f = N)
    (ω : (ZMod N)ˣ →* ℂˣ) (hodd : ω (-1) = -1) :
    Nat.card {ξ : HeckeChar K σ f // ξ.IsPrimitive ∧ OnIntegers ξ ω} ≤
      classNum D * ∏ p : PF N, Nat.card (LocalParts (dvd_of_eq hn) ω p) ∧
    (4 < D → Nat.card {ξ : HeckeChar K σ f // ξ.IsPrimitive ∧ OnIntegers ξ ω} =
      classNum D * ∏ p : PF N, Nat.card (LocalParts (dvd_of_eq hn) ω p)) := by
  have hf : f ≠ ⊥ := fun e ↦ NeZero.ne N (hn.symm.trans (absNorm_eq_zero_iff.mpr e))
  have := Ring.HasFiniteQuotients.finiteQuotient hf
  have hnum : classNumber K = classNum D :=
    TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hd
  let h := dvd_of_eq hn
  rw [count_odd σ h ω,hnum,← odd_product]
  let q : {ρ : FinPart f // Exact ρ ∧ ρ.comp (integers h) = ω⁻¹ ∧ Compatible σ ρ} →
      {ρ : FinPart f // Exact ρ ∧ ρ.comp (integers h) = ω⁻¹} :=
    fun ρ ↦ ⟨ρ.val,ρ.property.1,ρ.property.2.1⟩
  have hi : Function.Injective q := fun _ _ e ↦ by
    have he := congrArg Subtype.val e
    exact Subtype.ext he
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective q hi)
  · intro h4
    refine congrArg (classNum D * ·) (Nat.card_eq_of_bijective q ⟨hi,?_⟩)
    intro ρ
    refine ⟨⟨ρ.val,ρ.property.1,ρ.property.2,?_⟩,rfl⟩
    intro u
    rcases units_pm hK hd h4 u with rfl | rfl
    · simp
    have e := DFunLike.congr_fun ρ.property.2 (-1)
    have er : integers h (-1) = red f (-1) := Units.ext (by
      change ZMod.castHom _ (𝓞 K ⧸ f) (-1) = Ideal.Quotient.mk f (-1)
      rw [map_neg,map_one,map_neg,map_one])
    rw [MonoidHom.comp_apply,er,MonoidHom.inv_apply,hodd] at e
    rw [e]
    apply Units.ext
    change ((↑((-1 : ℂˣ)⁻¹)) : ℂ) = (σ.comp (algebraMap (𝓞 K) K)) (-1)
    simp

end
end Paper60.CMBridgeWork.IdealCharacters
