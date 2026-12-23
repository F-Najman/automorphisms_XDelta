import Paper60.OpusFour.Separation

/-! # Separation at 5 for Table 1, row 18 (level 42)

Row 18 is X_Δ(42), Δ = ⟨−1, 5⟩. At the good prime 5 ∈ Δ (so `E = 1`) the Hecke data are
`H(H + 2) = 0` on the plus space and `H² = 6` on the minus space; the plus trace may vanish, so
`Separation` does not apply. Here the argument of `Row72Hecke/Normality` is adapted.

With `W = G²` and `G² − HG + 5 = 0`:

* on δ = 1, `A(W) = (W + 5)(W² + 6W + 25) = G³ (H − 2) · H(H + 2)` vanishes;
* on δ = −1, `B(W) = W² + 4W + 25 = G² (H² − 6)` vanishes.

For `k > 0` let `S_k(Y) = Y² − v_k Y + 25^k`, `v_k = s^k + s'^k` for the roots `s, s'` of `B`, so
that `B ∣ S_k(X^k)`. No root `t` of `A` has `t^k ∈ {s^k, s'^k}`: for `t = −5` since `5 ∤ 4`
(`not_pow_eq_prime_pow`), and for the roots of `X² + 6X + 25` since `25y² − 24y − 48` has no
algebraic integer root (`not_pow_eq_pow`, modulo 5). So `S_k(W^k)` separates the eigenspaces. -/

namespace Paper60.OpusFour.Separation

open Polynomial Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality

/-- `S_k(Y) = Y² − v_k Y + 25^k`. -/
noncomputable def S5 (K : Type*) [Field K] (n : ℕ) : K[X] :=
  X ^ 2 - C (lucas (-4) 25 n : K) * X + C (((25 : ℤ) : K) ^ n)

/-- `B(X) = X² + 4X + 25`. -/
noncomputable def B5 (K : Type*) [Field K] : K[X] :=
  X ^ 2 - C ((-4 : ℤ) : K) * X + C ((25 : ℤ) : K)

/-- `A(X) = (X + 5)(X² + 6X + 25)`. -/
noncomputable def A5 (K : Type*) [Field K] : K[X] := (X + C 5) * (X ^ 2 + C 6 * X + C 25)

theorem B5_dvd (K : Type*) [Field K] (n : ℕ) : B5 K ∣ (S5 K n).comp (X ^ n) := by
  simp only [S5, B5, sub_comp, add_comp, mul_comp, X_comp, C_comp, pow_comp]
  rw [← pow_mul, mul_comm n 2]
  simpa [pow_mul] using quad_dvd K (-4) 25 n

theorem isCoprime_A5_S5 (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    IsCoprime (A5 K) ((S5 K n).comp (X ^ n)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (A5 K) = 0
  · right
    have hS : aeval t ((S5 K n).comp (X ^ n)) =
        (t ^ n) ^ 2 - (lucas (-4) 25 n : L) * t ^ n + ((25 : ℤ) : L) ^ n := by
      rw [aeval_comp, aeval_X_pow]
      simp [S5, map_ofNat]
    obtain ⟨b, hb0⟩ := IsAlgClosed.exists_root (X ^ 2 + C 4 * X + C 25 : L[X]) (by
      rw [show (X ^ 2 + C 4 * X + C 25 : L[X]).degree = 2 by compute_degree!]
      decide)
    have hb : b ^ 2 + 4 * b + 25 = 0 := by simpa using hb0
    have hl := lucas_eq (-4 : ℤ) 25 b (-4 - b) (by push_cast; ring)
      (by push_cast; linear_combination -hb) n
    rw [hS, hl, show ((25 : ℤ) : L) = b * (-4 - b) by push_cast; linear_combination hb, mul_pow,
      show (t ^ n) ^ 2 - (b ^ n + (-4 - b) ^ n) * t ^ n + b ^ n * (-4 - b) ^ n =
        (t ^ n - b ^ n) * (t ^ n - (-4 - b) ^ n) by ring]
    have ht' : (t + 5) * (t ^ 2 + 6 * t + 25) = 0 := by
      simpa [A5, map_ofNat] using ht
    have hy : ∀ y : L, IsIntegral ℤ y → ((25 : ℤ) : L) * y ^ 2 + (-((-6) * (-4)) : ℤ) * y +
        (((-6) ^ 2 + (-4) ^ 2 - 4 * 25 : ℤ) : L) = 0 → False := fun y hy h ↦
      not_isIntegral_root_mod 5 25 (-24) (-48) (by norm_num) (by decide) (fun c hc ↦ by
          have h1 : c ≤ 1 := by nlinarith
          have h2 : -2 ≤ c := by nlinarith
          interval_cases c <;> omega) hy
        (by push_cast at h ⊢; linear_combination h)
    -- the two factors of S_k(t^k)
    have key (s : L) (hs : s ^ 2 + 4 * s + 25 = 0) : t ^ n ≠ s ^ n := by
      intro h
      rcases mul_eq_zero.mp ht' with h5 | hq
      · -- t = −5
        have ht5 : t = -5 := by linear_combination h5
        have hs' : (-s) ^ n = (5 : L) ^ n :=
          calc (-s) ^ n = (-1) ^ n * s ^ n := neg_pow s n
            _ = (-1) ^ n * t ^ n := by rw [h]
            _ = (-1) ^ n * (-5) ^ n := by rw [ht5]
            _ = ((-1) * (-5)) ^ n := (mul_pow _ _ _).symm
            _ = 5 ^ n := by norm_num
        exact not_pow_eq_prime_pow (L := L) 5 (by norm_num) (-4) (by decide) hn
          (by exact_mod_cast hs') (by push_cast; linear_combination hs)
      · exact not_pow_eq_pow 25 (-6) (-4) (by norm_num) hy hn
          (by push_cast; linear_combination hq) (by push_cast; linear_combination hs) h
    refine mul_ne_zero (sub_ne_zero.mpr (key b hb)) (sub_ne_zero.mpr (key (-4 - b) ?_))
    linear_combination hb
  · left
    exact ht

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **Separation at 5 for row 18.** -/
theorem commute_row18_of_commute_frobenius_pow (G H ε u : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 5 = 0) (hε : ε ^ 2 = 1)
    (hminus : ∀ x, ε x = -x → (H ^ 2 - 6 : Module.End K V) x = 0)
    (hplus : ∀ x, ε x = x → (H * (H + 2) : Module.End K V) x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  let _ : CommRing (commAlg G H ε) := commAlgCommRing hGH hGε hHε
  let g : commAlg G H ε := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H ε := ⟨H, mem_commAlg (by simp)⟩
  have R1 : g ^ 2 - h * g + 5 = 0 := Subtype.ext hq
  set W : Module.End K V := G ^ 2 with hW
  have hWε : Commute W ε := hGε.pow_left 2
  -- A(W) vanishes on ε = 1
  have IA : (g ^ 2 + 5) * ((g ^ 2) ^ 2 + 6 * g ^ 2 + 25) = g ^ 3 * (h - 2) * (h * (h + 2)) := by
    linear_combination (g ^ 2 * (h ^ 2 - 4) + (g ^ 2 + 5) * (g ^ 2 + 5 + h * g)) * R1
  have hAW : aeval W (A5 K) = (W + 5) * (W ^ 2 + 6 * W + 25) := by
    simp [A5, map_ofNat]
  have hA (x : V) (hx : ε x = x) : aeval W (A5 K) x = 0 := by
    have e := congrArg (fun y : commAlg G H ε ↦ (y : Module.End K V) x) IA
    change ((G ^ 2 + 5) * ((G ^ 2) ^ 2 + 6 * G ^ 2 + 25) : Module.End K V) x =
      (G ^ 3 * (H - 2) * (H * (H + 2)) : Module.End K V) x at e
    rw [hAW, e, mul_apply_eq_comp, hplus x hx, map_zero]
  -- B(W) vanishes on ε = −1
  have IB : (g ^ 2) ^ 2 + 4 * g ^ 2 + 25 = g ^ 2 * (h ^ 2 - 6) := by
    linear_combination (g ^ 2 + 5 + h * g) * R1
  have hBW : aeval W (B5 K) = W ^ 2 + 4 * W + 25 := by
    simp [B5, map_ofNat]
  have hB (x : V) (hx : ε x = -x) : aeval W (B5 K) x = 0 := by
    have e := congrArg (fun y : commAlg G H ε ↦ (y : Module.End K V) x) IB
    change ((G ^ 2) ^ 2 + 4 * G ^ 2 + 25 : Module.End K V) x =
      (G ^ 2 * (H ^ 2 - 6) : Module.End K V) x at e
    rw [hBW, e, mul_apply_eq_comp, hminus x hx, map_zero]
  -- the separating polynomial
  obtain ⟨α, β, hab⟩ := isCoprime_A5_S5 K hk
  let P : Module.End K V := aeval W ((S5 K k).comp (X ^ k))
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ := B5_dvd K k
    change aeval W ((S5 K k).comp (X ^ k)) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp, hB x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul (aeval W) α, map_mul (aeval W) β, map_one, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, hA x hx, map_zero, zero_add, one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ k) (S5 K k) := by
      change aeval W ((S5 K k).comp (X ^ k)) = _
      rw [aeval_comp, aeval_X_pow]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

/-- **Table 1, row 18 (level 42): centrality of the deck element** in a Frobenius-equivariant
faithful action, with `G² − HG + 5 = 0`, `H(H + 2) = 0` on δ = 1 and `H² = 6` on δ = −1. -/
theorem row18_commute {Γ : Type*} [Group Γ] [Finite Γ] (G H ε : Module.End K V)
    (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ) (δ₀ : Γ)
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 5 = 0) (hε2 : ε ^ 2 = 1)
    (hminus : ∀ x, ε x = -x → (H ^ 2 - 6 : Module.End K V) x = 0)
    (hplus : ∀ x, ε x = x → (H * (H + 2) : Module.End K V) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  let e : Equiv.Perm Γ := σ.toEquiv
  have hm : 0 < orderOf e := orderOf_pos e
  have hper : σ^[orderOf e] g = g := by
    have hp' := congrArg (fun t : Equiv.Perm Γ ↦ t g) (pow_orderOf_eq_one e)
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at hp'
    exact hp'
  have hcomm : Commute (ρ g) (G ^ orderOf e) := by
    have hpow (n : ℕ) (g : Γ) : G ^ n * ρ g = ρ (σ^[n] g) * G ^ n := by
      induction n generalizing g with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, ih, ← mul_assoc, heq, mul_assoc,
          Function.iterate_succ_apply']
    have h := hpow (orderOf e) g
    rw [hper] at h
    exact h.symm
  have hcd := commute_row18_of_commute_frobenius_pow G H ε (ρ g) hGH hGε hHε hq hε2 hminus hplus
    hm hcomm
  have hcd' : Commute (ρ g) (ρ δ₀) := by
    rcases hδ with h | h
    · rw [h]; exact hcd
    · rw [h]; exact hcd.neg_right
  apply hfaith
  rw [map_mul, map_mul]
  exact hcd'.eq

end Paper60.OpusFour.Separation

#print axioms Paper60.OpusFour.Separation.isCoprime_A5_S5
#print axioms Paper60.OpusFour.Separation.commute_row18_of_commute_frobenius_pow
#print axioms Paper60.OpusFour.Separation.row18_commute
