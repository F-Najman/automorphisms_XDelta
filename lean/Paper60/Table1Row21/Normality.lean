import Paper60.Row72Hecke.Normality

/-! # Separation when one diamond eigenspace has H = 0

Linear algebra for the normality step of Table 1, rows 21 and 22 (level 48, index two). G, H and
ε are commuting endomorphisms of a vector space over a field of characteristic zero, with
- G² − HG + p = 0 (Eichler–Shimura at a prime p ∈ Δ, so ⟨p⟩ = 1);
- ε² = 1;
- H = 0 on ε = −1 and H = c on ε = 1, with p ∤ c².

With W = G²: on ε = −1, W = −p; on ε = 1, W² − (c² − 2p)W + p² = 0. A common power t^k = (−p)^k
with t a root of the quadratic would make −t/p a root of unity with −t/p − p/t = (c² − 2p)/p
integral. So W^k − (−p)^k vanishes on ε = −1 and is invertible on ε = 1, and every u commuting
with a positive power of G commutes with ε (`commute_of_scalar_side`). -/

namespace Paper60.Table1Row21.Normality

open Polynomial Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality

theorem isCoprime_scalar (K : Type*) [Field K] [CharZero K] (p : ℕ) (hp : 0 < p) (c : ℤ)
    (hpc : ¬ (p : ℤ) ∣ c ^ 2 - 2 * p) {k : ℕ} (hk : 0 < k) :
    IsCoprime (X ^ 2 - C (((c ^ 2 - 2 * p : ℤ)) : K) * X + C ((p : K) ^ 2))
      (X ^ k - C ((-(p : K)) ^ k)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (X ^ 2 - C (((c ^ 2 - 2 * p : ℤ)) : K) * X + C ((p : K) ^ 2)) = 0
  · right
    have ht' : t ^ 2 - ((c ^ 2 - 2 * p : ℤ) : L) * t + (p : L) ^ 2 = 0 := by
      simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_intCast,
        map_natCast] using ht
    simp only [map_sub, map_pow, aeval_X, map_neg, map_natCast]
    refine sub_ne_zero.mpr fun h ↦ not_pow_eq_prime_pow (L := L) p hp (c ^ 2 - 2 * p) hpc hk
      (t := -t) ?_ ?_
    · rw [neg_pow t, h, neg_pow (p : L), ← mul_assoc, ← mul_pow]
      norm_num
    · push_cast at ht' ⊢
      linear_combination ht'
  · left
    exact ht

/-- **Separation with a scalar side.** -/
theorem commute_of_scalar_side {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (p : ℕ) (hp : 0 < p) (c : ℤ)
    (hpc : ¬ (p : ℤ) ∣ c ^ 2 - 2 * p) (G H ε u : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + (p : Module.End K V) = 0) (hε : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hc : ∀ x, ε x = x → (H - (c : Module.End K V)) x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  let _ : CommRing (commAlg G H ε) := commAlgCommRing hGH hGε hHε
  let g : commAlg G H ε := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H ε := ⟨H, mem_commAlg (by simp)⟩
  have R1 : g ^ 2 - h * g + (p : commAlg G H ε) = 0 := Subtype.ext (by simpa using hq)
  set W : Module.End K V := G ^ 2 with hW
  have hWε : Commute W ε := hGε.pow_left 2
  -- On ε = 1, W satisfies the quadratic.
  have IA : (g ^ 2) ^ 2 - ((c ^ 2 - 2 * p : ℤ) : commAlg G H ε) * g ^ 2 + (p : commAlg G H ε) ^ 2 =
      g ^ 2 * (h + c) * (h - c) := by
    push_cast
    linear_combination (g ^ 2 + h * g + p) * R1
  have hA (x : V) (hx : ε x = x) :
      aeval W (X ^ 2 - C (((c ^ 2 - 2 * p : ℤ)) : K) * X + C ((p : K) ^ 2)) x = 0 := by
    have e := congrArg (fun y : commAlg G H ε ↦ (y : Module.End K V) x) IA
    change ((G ^ 2) ^ 2 - ((c ^ 2 - 2 * p : ℤ) : Module.End K V) * G ^ 2 +
      (p : Module.End K V) ^ 2 : Module.End K V) x =
      (G ^ 2 * (H + c) * (H - c) : Module.End K V) x at e
    have hcalc : aeval W (X ^ 2 - C (((c ^ 2 - 2 * p : ℤ)) : K) * X + C ((p : K) ^ 2)) =
        (G ^ 2) ^ 2 - ((c ^ 2 - 2 * p : ℤ) : Module.End K V) * G ^ 2 +
          (p : Module.End K V) ^ 2 := by
      simp [hW, two_mul]
    rw [hcalc, e, mul_apply_eq_comp, hc x hx, map_zero]
  -- On ε = −1, W = −p.
  have hB (x : V) (hx : ε x = -x) : (W + (p : Module.End K V)) x = 0 := by
    have IB : g ^ 2 + (p : commAlg G H ε) = g * h := by linear_combination R1
    have e := congrArg (fun y : commAlg G H ε ↦ (y : Module.End K V) x) IB
    change (G ^ 2 + (p : Module.End K V) : Module.End K V) x = (G * H : Module.End K V) x at e
    rw [e, mul_apply_eq_comp, hzero x hx, map_zero]
  obtain ⟨α, β, hab⟩ := isCoprime_scalar K p hp c hpc hk
  let P : Module.End K V := aeval W (X ^ k - C ((-(p : K)) ^ k))
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ : (X - C (-(p : K))) ∣ X ^ k - C ((-(p : K)) ^ k) := by
      rw [C_pow]
      exact sub_dvd_pow_sub_pow _ _ _
    change aeval W (X ^ k - C ((-(p : K)) ^ k)) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp]
    have : aeval W (X - C (-(p : K))) = W + (p : Module.End K V) := by
      simp [sub_eq_add_neg]
    rw [this, hB x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, hA x hx, map_zero, zero_add, one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ k) (X - C ((-(p : K)) ^ k)) := by
      simp [P, map_sub, aeval_X_pow, aeval_X]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

private theorem equivariant_power {K V Γ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group Γ] (F : Module.End K V) (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ)
    (heq : ∀ g, F * ρ g = ρ (σ g) * F) (n : ℕ) (g : Γ) :
    F ^ n * ρ g = ρ (σ^[n] g) * F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, heq, mul_assoc, Function.iterate_succ_apply']

/-- **Centrality in a Frobenius-equivariant faithful action**, scalar-side version. -/
theorem commute_of_frobenius_equivariant {K V Γ : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Group Γ] [Finite Γ] (p : ℕ) (hp : 0 < p) (c : ℤ)
    (hpc : ¬ (p : ℤ) ∣ c ^ 2 - 2 * p)
    (G H ε : Module.End K V) (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ) (δ₀ : Γ)
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + (p : Module.End K V) = 0) (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hc : ∀ x, ε x = x → (H - (c : Module.End K V)) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  let e : Equiv.Perm Γ := σ.toEquiv
  have hm : 0 < orderOf e := orderOf_pos e
  have hper : σ^[orderOf e] g = g := by
    have hp' := congrArg (fun t : Equiv.Perm Γ ↦ t g) (pow_orderOf_eq_one e)
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at hp'
    exact hp'
  have hcomm : Commute (ρ g) (G ^ orderOf e) := by
    have h := equivariant_power G ρ σ heq (orderOf e) g
    rw [hper] at h
    exact h.symm
  have hcd := commute_of_scalar_side p hp c hpc G H ε (ρ g) hGH hGε hHε hq hε2 hzero hc hm hcomm
  have hcd' : Commute (ρ g) (ρ δ₀) := by
    rcases hδ with h | h
    · rw [h]; exact hcd
    · rw [h]; exact hcd.neg_right
  apply hfaith
  rw [map_mul, map_mul]
  exact hcd'.eq

end Paper60.Table1Row21.Normality

#print axioms Paper60.Table1Row21.Normality.commute_of_scalar_side
#print axioms Paper60.Table1Row21.Normality.commute_of_frobenius_equivariant
