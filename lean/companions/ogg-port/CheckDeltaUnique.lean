import Paper60.CMBridgeWork.EvenCharacterTypes.Result

/-! # Multiplicities of local character types in the subgroup scan -/

namespace Paper60.OggPort.Scan

open CMBridgeWork.EvenCharacterTypes

/-- CRT determines a character from all its local components. -/
theorem eq_of_localChar_eq {N : ℕ} [NeZero N] (χ ψ : (ZMod N)ˣ →* ℂˣ)
    (h : ∀ p ∈ N.primeFactors, localChar N χ p = localChar N ψ p) : χ = ψ := by
  apply MonoidHom.ext
  intro u
  have prod : ∏ p : N.primeFactors, localEmb N p (unitsEquivPi N u p) = u := by
    simp only [localEmb, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MonoidHom.mulSingle_apply]
    rw [← map_prod, Finset.univ_prod_mulSingle, MulEquiv.symm_apply_apply]
  conv_lhs => rw [← prod, map_prod]
  conv_rhs => rw [← prod, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hi := h p p.2
  simp only [localChar, dite_eq_left p.2] at hi
  apply Units.ext
  simpa only [MulChar.ofUnitHom_coe, MonoidHom.comp_apply] using
    congrArg (fun φ : DirichletCharacter ℂ ((p : ℕ) ^ N.factorization p) ↦
      φ (unitsEquivPi N u p)) hi

/-- At 2, the four types through conductor 8 are distinguished by the parity bit
and the conductor of the even twist. -/
theorem unique_localCode_two {e : ℕ} (χ ψ : DirichletCharacter ℂ (2 ^ e))
    (h : localCode 2 e χ = localCode 2 e ψ) (hc : localCode 2 e χ ≤ 3) : χ = ψ := by
  rw [localCode_two, localCode_two] at h
  rw [localCode_two] at hc
  have hu := uOf_le χ
  have hv := uOf_le ψ
  have bit : uOf χ = uOf ψ := by omega
  suffices he : χ * chiM4 2 e ^ uOf χ = ψ * chiM4 2 e ^ uOf ψ by
    rw [bit] at he
    exact mul_right_cancel he
  by_cases hsmall : cexp 2 (χ * chiM4 2 e ^ uOf χ) ≤ 2
  · rw [eq_one_of_even_of_cexp_le_two _ (twisted_even χ) hsmall,
        eq_one_of_even_of_cexp_le_two _ (twisted_even ψ) (by omega)]
  have he := (conductor_eq_pow Nat.prime_two (χ * chiM4 2 e ^ uOf χ)).2
  have h8 : ∀ φ : DirichletCharacter ℂ (2 ^ e), φ (-1) = 1 → cexp 2 φ = 3 →
      φ = chi8 2 e := by
    intro φ hev hf
    refine (even_cexp_le_three (by omega) φ hev hf.le).resolve_left ?_
    rw [← cexp_eq_zero_iff Nat.prime_two, hf]
    decide
  exact (h8 _ (twisted_even χ) (by omega)).trans (h8 _ (twisted_even ψ) (by omega)).symm

/-- Trivial and quadratic types at odd primes, and types 0 through 3 at 2,
each determine a single local character. -/
theorem unique_localCode {p e : ℕ} (hp : p.Prime) (χ ψ : DirichletCharacter ℂ (p ^ e))
    (h : localCode p e χ = localCode p e ψ)
    (hu : localCode p e χ = 0 ∨ (p = 2 ∧ localCode p e χ ≤ 3) ∨
      (p ≠ 2 ∧ localCode p e χ = 3)) : χ = ψ := by
  by_cases h2 : p = 2
  · subst p
    exact unique_localCode_two χ ψ h (by omega)
  have hc : localCode p e χ = 0 ∨ localCode p e χ = 3 := by omega
  rcases hc with h0 | h3
  · have aux : ∀ φ : DirichletCharacter ℂ (p ^ e), localCode p e φ = 0 → φ = 1 := by
      intro φ hφ
      rw [← cexp_eq_zero_iff hp]
      simp only [localCode, ite_eq_right h2] at hφ
      omega
    exact (aux χ h0).trans (aux ψ (h.symm.trans h0)).symm
  · have aux : ∀ φ : DirichletCharacter ℂ (p ^ e), localCode p e φ = 3 → φ = quadLocal p e := by
      intro φ hφ
      simp only [localCode, ite_eq_right h2] at hφ
      split_ifs at hφ with hq
      · exact hq.2
      · omega
    exact (aux χ h3).trans (aux ψ (h.symm.trans h3)).symm

theorem unique_code_extended {N : ℕ} [NeZero N] (χ ψ : (ZMod N)ˣ →* ℂˣ)
    (he : ∀ p ∈ N.primeFactors, code N χ p = code N ψ p)
    (hu : ∀ p ∈ N.primeFactors, code N χ p = 0 ∨ (p = 2 ∧ code N χ p ≤ 3) ∨
      (p ≠ 2 ∧ code N χ p = 3)) : χ = ψ :=
  eq_of_localChar_eq χ ψ fun p hp ↦
    unique_localCode (Nat.prime_of_mem_primeFactors hp) _ _ (he p hp) (hu p hp)

theorem unique_code {N : ℕ} [NeZero N] (χ ψ : (ZMod N)ˣ →* ℂˣ)
    (he : ∀ p ∈ N.primeFactors, code N χ p = code N ψ p)
    (hu : ∀ p ∈ N.primeFactors, code N χ p = 0 ∨ (p = 2 ∧ code N χ p = 1) ∨
      (p ≠ 2 ∧ code N χ p = 3)) : χ = ψ := by
  apply unique_code_extended χ ψ he
  intro p hp
  have := hu p hp
  omega

end Paper60.OggPort.Scan
