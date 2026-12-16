import CheckDeltaUnique

/-! # Two choices for conductor 5 or 7 at fixed parity -/

namespace Paper60.OggPort.Scan

open CMBridgeWork.EvenCharacterTypes

private theorem pair_quadratic {a b x y z : ℂ}
    (hx : x ^ 2 + a * x + b = 0) (hy : y ^ 2 + a * y + b = 0)
    (hz : z ^ 2 + a * z + b = 0) : x = y ∨ x = z ∨ y = z := by
  by_cases h : x = y
  · exact Or.inl h
  by_cases h' : x = z
  · exact Or.inr (Or.inl h')
  have hxy : x + y + a = 0 :=
    (mul_eq_zero.mp (show (x - y) * (x + y + a) = 0 by linear_combination hx - hy)).resolve_left
      (sub_ne_zero.mpr h)
  have hxz : x + z + a = 0 :=
    (mul_eq_zero.mp (show (x - z) * (x + z + a) = 0 by linear_combination hx - hz)).resolve_left
      (sub_ne_zero.mpr h')
  exact Or.inr (Or.inr (by linear_combination hxy - hxz))

private theorem mod7_ext (χ ψ : DirichletCharacter ℂ 7)
    (hm : χ (-1) = ψ (-1)) (h : χ 2 = ψ 2) : χ = ψ := by
  have hu : ∀ v : (ZMod 7)ˣ, (v : ZMod 7) = 1 ∨ (v : ZMod 7) = 2 ∨
      (v : ZMod 7) = 2 * 2 ∨ (v : ZMod 7) = -1 ∨ (v : ZMod 7) = -1 * 2 ∨
      (v : ZMod 7) = -1 * 2 * 2 := by decide
  ext v
  rcases hu v with hv | hv | hv | hv | hv | hv <;>
    simp only [hv, map_mul, map_one, hm, h]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem mod7_eq (χ : DirichletCharacter ℂ 7)
    (h1 : χ ≠ 1) (hq : χ ≠ quad0 7) : χ 2 ^ 2 + 1 * χ 2 + 1 = 0 := by
  have h2u : IsUnit (2 : ZMod 7) := IsUnit.of_mul_eq_one (a := (2 : ZMod 7)) 4 (by decide)
  have h2 : χ 2 ≠ 1 := by
    intro ht
    rcases mul_self_eq_one_iff.mp (apply_neg_one_sq χ) with hm | hm
    · exact h1 (mod7_ext _ _ (by rw [hm, MulChar.one_apply isUnit_one.neg])
        (by rw [ht, MulChar.one_apply h2u]))
    · apply hq
      apply mod7_ext
      · rw [hm, quad0_neg_one (p := 7) (by decide), ite_eq_left (by decide)]
      · have h3u : IsUnit (3 : ZMod 7) := IsUnit.of_mul_eq_one (a := (3 : ZMod 7)) 5 (by decide)
        rw [ht, show (2 : ZMod 7) = 3 * 3 by decide, map_mul, ← MulChar.mul_apply,
          quad0_mul_self, MulChar.one_apply h3u]
  have h3 : χ 2 ^ 3 = 1 := by rw [← map_pow, show (2 : ZMod 7) ^ 3 = 1 by decide, map_one]
  refine (mul_eq_zero.mp (show (χ 2 - 1) * (χ 2 ^ 2 + 1 * χ 2 + 1) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr h2)
  linear_combination h3

private theorem sq_mod_five : (2 : ZMod 5) ^ 2 = -1 := by decide

private theorem pair_prime {p : ℕ} [Fact p.Prime] (hp : p = 5 ∨ p = 7)
    (χ ψ φ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1 ∧ χ ≠ quad0 p) (hψ : ψ ≠ 1 ∧ ψ ≠ quad0 p) (hφ : φ ≠ 1 ∧ φ ≠ quad0 p)
    (h : χ (-1) = ψ (-1)) (h' : χ (-1) = φ (-1)) : χ = ψ ∨ χ = φ ∨ ψ = φ := by
  rcases hp with rfl | rfl
  · have aux : ∀ α : DirichletCharacter ℂ 5, χ (-1) = α (-1) →
        α 2 ^ 2 + 0 * α 2 + -χ (-1) = 0 := by
      intro α ha
      rw [← map_pow, sq_mod_five, ha]
      ring
    exact (pair_quadratic (aux χ rfl) (aux ψ h) (aux φ h')).imp
      (dirichlet_mod5_ext _ _) (Or.imp (dirichlet_mod5_ext _ _) (dirichlet_mod5_ext _ _))
  · exact (pair_quadratic (mod7_eq χ hχ.1 hχ.2) (mod7_eq ψ hψ.1 hψ.2)
      (mod7_eq φ hφ.1 hφ.2)).imp
      (mod7_ext _ _ h) (Or.imp (mod7_ext _ _ h') (mod7_ext _ _ (h.symm.trans h')))

private theorem from_prime {p e : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hd : p ∣ p ^ e)
    (χ : DirichletCharacter ℂ (p ^ e)) (hχ : localCode p e χ = 2) :
    ∃ α : DirichletCharacter ℂ p, χ = DirichletCharacter.changeLevel hd α ∧
      (α ≠ 1 ∧ α ≠ quad0 p) := by
  simp only [localCode, ite_eq_right hp2] at hχ
  have h : cexp p χ = 1 ∧ χ ≠ quadLocal p e := by
    split_ifs at hχ with hc
    · omega
    · have ha : cexp p χ = 1 := by omega
      exact ⟨ha, fun he ↦ hc ⟨ha, he⟩⟩
  have he : 1 ≤ e := h.1 ▸ (conductor_eq_pow hp.out χ).2
  have hf := factorsThrough_p hp.out he χ h.1.le
  have heq : χ = DirichletCharacter.changeLevel hd hf.χ₀ := hf.eq_changeLevel
  refine ⟨hf.χ₀, heq, ?_, ?_⟩
  · intro h0
    have hz : cexp p χ = 0 := by rw [cexp_eq_zero_iff hp.out, heq, h0, map_one]
    exact one_ne_zero (h.1.symm.trans hz)
  · intro hq
    apply h.2
    rw [heq, hq, quadLocal_eq he]

theorem pair_localCode {p e : ℕ} (hp : p = 5 ∨ p = 7)
    (χ ψ φ : DirichletCharacter ℂ (p ^ e))
    (hχ : localCode p e χ = 2) (hψ : localCode p e ψ = 2) (hφ : localCode p e φ = 2)
    (h : χ (-1) = ψ (-1)) (h' : χ (-1) = φ (-1)) : χ = ψ ∨ χ = φ ∨ ψ = φ := by
  have hpr : p.Prime := by rcases hp with rfl | rfl <;> decide
  have := Fact.mk hpr
  have hp2 : p ≠ 2 := by omega
  have hd : p ∣ p ^ e := by
    apply dvd_pow_self
    have := (conductor_eq_pow hpr χ).2
    simp only [localCode, ite_eq_right hp2] at hχ
    split_ifs at hχ <;> omega
  obtain ⟨α, rfl, ha⟩ := from_prime hp2 hd χ hχ
  obtain ⟨β, rfl, hb⟩ := from_prime hp2 hd ψ hψ
  obtain ⟨γ, rfl, hc⟩ := from_prime hp2 hd φ hφ
  simp only [changeLevel_apply_neg_one] at h h'
  rcases pair_prime hp α β γ ha hb hc h h' with rfl | rfl | rfl <;> simp

/-- For even characters agreeing away from a single prime, the remaining
components have equal parity. -/
theorem local_parity_eq {N p : ℕ} [NeZero N] (χ ψ : (ZMod N)ˣ →* ℂˣ)
    (hp : p ∈ N.primeFactors) (hχ : χ (-1) = 1) (hψ : ψ (-1) = 1)
    (h : ∀ q ∈ N.primeFactors, q ≠ p → localChar N χ q = localChar N ψ q) :
    localChar N χ p (-1) = localChar N ψ p (-1) := by
  have he : ∏ q ∈ N.primeFactors.erase p, localChar N χ q (-1) =
      ∏ q ∈ N.primeFactors.erase p, localChar N ψ q (-1) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    rw [h q hq hne]
  have hx := prod_localChar_neg_one N χ
  have hy := prod_localChar_neg_one N ψ
  rw [← Finset.prod_erase_mul _ _ hp, he, hχ, Units.val_one] at hx
  rw [← Finset.prod_erase_mul _ _ hp, hψ, Units.val_one] at hy
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hx) (hx.trans hy.symm)

theorem pair_code {N p : ℕ} [NeZero N] (χ ψ φ : (ZMod N)ˣ →* ℂˣ)
    (hp : p ∈ N.primeFactors) (hp' : p = 5 ∨ p = 7)
    (hχ : χ (-1) = 1) (hψ : ψ (-1) = 1) (hφ : φ (-1) = 1)
    (he : ∀ q ∈ N.primeFactors, code N χ q = code N ψ q)
    (he' : ∀ q ∈ N.primeFactors, code N χ q = code N φ q)
    (hc : code N χ p = 2)
    (hu : ∀ q ∈ N.primeFactors, q ≠ p → code N χ q = 0 ∨ (q = 2 ∧ code N χ q ≤ 3) ∨
      (q ≠ 2 ∧ code N χ q = 3)) : χ = ψ ∨ χ = φ ∨ ψ = φ := by
  have hxy : ∀ q ∈ N.primeFactors, q ≠ p → localChar N χ q = localChar N ψ q :=
    fun q hq hn ↦ unique_localCode (Nat.prime_of_mem_primeFactors hq) _ _ (he q hq) (hu q hq hn)
  have hxz : ∀ q ∈ N.primeFactors, q ≠ p → localChar N χ q = localChar N φ q :=
    fun q hq hn ↦ unique_localCode (Nat.prime_of_mem_primeFactors hq) _ _ (he' q hq) (hu q hq hn)
  have extp : ∀ α β : (ZMod N)ˣ →* ℂˣ,
      (∀ q ∈ N.primeFactors, q ≠ p → localChar N α q = localChar N β q) →
      localChar N α p = localChar N β p → α = β := by
    intro α β h ha
    apply eq_of_localChar_eq
    intro q hq
    by_cases hn : q = p
    · exact hn.symm ▸ ha
    · exact h q hq hn
  have aux := pair_localCode hp' (localChar N χ p) (localChar N ψ p) (localChar N φ p)
    hc ((he p hp).symm.trans hc) ((he' p hp).symm.trans hc)
    (local_parity_eq χ ψ hp hχ hψ hxy) (local_parity_eq χ φ hp hχ hφ hxz)
  exact aux.imp (extp χ ψ hxy) (Or.imp (extp χ φ hxz)
    (extp ψ φ fun q hq hn ↦ (hxy q hq hn).symm.trans (hxz q hq hn)))

end Paper60.OggPort.Scan
