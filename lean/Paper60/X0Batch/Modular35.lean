import Paper60.X0Batch.Starter

/-! # The modular count of `X₀(35)`

The short test `fixesOrInverts` of `card_modular_top` fails at 35, so we use the full formula
`Analytic.card_modularAut_formula`: the count is `[(ℤ/35)ˣ : Δ] · ψ(35)/ψ(n*) · w*` for `Δ = ⊤`.

* `h* = h(35) = 1` (`NormalizerLean.hStar_top`), so `n* = 35`.
* `w*` counts the exact divisors `Q ∈ {1, 5, 7, 35}` of 35 for which `ι*_Q` preserves `Δ`. For a
  unit `u`, the witness `d = u^k` with `k = 1, 7, 5, 11` respectively inverts `u` modulo the
  primes dividing `Q` and agrees with `u` modulo the others; this is checked by evaluation.

So the count is `1 · 1 · 4 = 4`. -/

namespace Paper60.X0Batch
open NormalizerLean NormalizerLean.IndexComputation

/-- A local copy of normalizer-lean's private `wStar_eq_card`. -/
theorem wStar_eq_card_of_stable {N : ℕ} [NeZero N] (D : Subgroup (ZMod N)ˣ)
    (h : ∀ Q ∈ exactDivisors (nStar N D), IsIotaStable N D Q) :
    wStar N D = (exactDivisors (nStar N D)).card := by
  have hn : 0 < nStar N D := by
    have hm := nStar_mul N D
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, zero_mul] at hm
    exact NeZero.ne N hm.symm
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  unfold wStar
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro Q
  have hrange (hQ : Q ∣ nStar N D) : Q ∈ Finset.range (nStar N D + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn hQ))
  constructor
  · rintro ⟨hQ, hc, _⟩
    exact Finset.mem_filter.mpr ⟨hrange hQ, hQ, hc⟩
  · intro hQ
    obtain ⟨hd, hc⟩ := (Finset.mem_filter.mp hQ).2
    exact ⟨hd, hc, h Q hQ⟩

theorem hStar35 : hStar 35 ⊤ = 1 := by
  rw [hStar_top]
  decide +kernel

theorem nStar35 : nStar 35 ⊤ = 35 := by
  rw [nStar, hStar35]
  norm_num

/-- The exponent of the witness `d = u^k` for the exact divisor `Q`. -/
def iotaExp35 (Q : ℕ) : ℕ := if Q = 1 then 1 else if Q = 5 then 7 else if Q = 7 then 5 else 11

private theorem iota_check35 : ∀ u : (ZMod 35)ˣ, ∀ Q ∈ ({1, 5, 7, 35} : Finset ℕ),
    ∀ p ∈ (35 / 1 : ℕ).primeFactors,
      if p ∣ Q then
        (ZMod.cast (u : ZMod 35) : ZMod (p ^ (35 / 1 : ℕ).factorization p)) *
          (ZMod.cast ((u ^ iotaExp35 Q : (ZMod 35)ˣ) : ZMod 35) :
            ZMod (p ^ (35 / 1 : ℕ).factorization p)) = 1
      else
        (ZMod.cast (u : ZMod 35) : ZMod (p ^ (35 / 1 : ℕ).factorization p)) =
          (ZMod.cast ((u ^ iotaExp35 Q : (ZMod 35)ˣ) : ZMod 35) :
            ZMod (p ^ (35 / 1 : ℕ).factorization p)) := by
  decide +kernel

theorem iotaStable35 : ∀ Q ∈ exactDivisors (nStar 35 ⊤), IsIotaStable 35 ⊤ Q := by
  rw [nStar35, show exactDivisors 35 = {1, 5, 7, 35} by decide +kernel]
  intro Q hQ u
  refine ⟨fun _ ↦ ⟨u ^ iotaExp35 Q, Subgroup.mem_top _, ?_⟩, fun _ ↦ Subgroup.mem_top _⟩
  unfold IsIotaStar
  rw [hStar35]
  exact iota_check35 u Q hQ

theorem wStar35 : wStar 35 ⊤ = 4 := by
  rw [wStar_eq_card_of_stable _ iotaStable35, nStar35]
  decide +kernel

/-- **`X₀(35)` has four modular automorphisms.** -/
theorem modular35 :
    Nat.card {u : Analytic.Aut (gammaDelta 35 ⊤) // Analytic.IsModular u} = 4 := by
  have h := Analytic.card_modularAut_formula 35 ⊤ (Subgroup.mem_top _)
  rw [Subgroup.index_top, nStar35, wStar35] at h
  have hpsi : psi 35 ≠ 0 := by
    norm_num [psi]
    decide +kernel
  rw [div_self hpsi] at h
  norm_num at h
  exact_mod_cast h

end Paper60.X0Batch

#print axioms Paper60.X0Batch.modular35
