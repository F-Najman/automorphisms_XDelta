import Paper60.OpusFour.Separation3

/-! # Separation at 3 for Table 1, row 19 (level 44)

Row 19 is `X_Δ(44)`, `Δ = ⟨−1, 7⟩`. At the good prime `3 ∉ Δ` (so `E = ε`) the packet predicts
`(H − 1)(H + 1) = 0` on the plus space and `H² = −3` on the minus space. The minus trace does
not vanish, so `Separation` does not apply; the argument of `Separation3` is adapted.

With `W = G²` and `G² − HG + 3ε = 0`:

* on `ε = 1`, `A(W) = W² + 5W + 9 = 3 (G² + HG + 3)(1 − ε) + G² (H − 1)(H + 1)` vanishes;
* on `ε = −1`, `B(W) = W² − 3W + 9 = G² (H² + 3) + (9 − 3G² − 3HG)(1 + ε)` vanishes.

For `k > 0` let `S_k(Y) = Y² − v_k Y + 9^k`, `v_k = s^k + s'^k` for the roots `s, s'` of `B`, so
that `B ∣ S_k(X^k)`. No root `t` of `A` has `t^k ∈ {s^k, s'^k}`: since `s³ = −27`, this would give
`(−t)^{3k} = 3^{3k}`, and `−t` is a root of `X² − 5X + 9` with `3 ∤ 5` (`not_pow_eq_prime_pow`).
So `S_k(W^k)` separates the eigenspaces (`commute_row19_of_commute_frobenius_pow`), and
`row19_commute` is the group form. -/

namespace Paper60.OpusFour.Separation

open Polynomial Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality

/-- `S_k(Y) = Y² − v_k Y + 9^k`. -/
noncomputable def S3 (K : Type*) [Field K] (n : ℕ) : K[X] :=
  X ^ 2 - C (lucas 3 9 n : K) * X + C (((9 : ℤ) : K) ^ n)

/-- `B(X) = X² − 3X + 9`. -/
noncomputable def B3 (K : Type*) [Field K] : K[X] :=
  X ^ 2 - C ((3 : ℤ) : K) * X + C ((9 : ℤ) : K)

/-- `A(X) = X² + 5X + 9`. -/
noncomputable def A3 (K : Type*) [Field K] : K[X] := X ^ 2 + C 5 * X + C 9

theorem B3_dvd (K : Type*) [Field K] (n : ℕ) : B3 K ∣ (S3 K n).comp (X ^ n) := by
  simp only [S3, B3, sub_comp, add_comp, mul_comp, X_comp, C_comp, pow_comp]
  rw [← pow_mul, mul_comm n 2]
  simpa [pow_mul] using quad_dvd K 3 9 n

theorem isCoprime_A3_S3 (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    IsCoprime (A3 K) ((S3 K n).comp (X ^ n)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (A3 K) = 0
  · right
    have hS : aeval t ((S3 K n).comp (X ^ n)) =
        (t ^ n) ^ 2 - (lucas 3 9 n : L) * t ^ n + ((9 : ℤ) : L) ^ n := by
      rw [aeval_comp, aeval_X_pow]
      simp [S3, map_ofNat]
    obtain ⟨b, hb0⟩ := IsAlgClosed.exists_root (X ^ 2 - C 3 * X + C 9 : L[X]) (by
      rw [show (X ^ 2 - C 3 * X + C 9 : L[X]).degree = 2 by compute_degree!]
      decide)
    have hb : b ^ 2 - 3 * b + 9 = 0 := by simpa using hb0
    have hl := lucas_eq (3 : ℤ) 9 b (3 - b) (by push_cast; ring)
      (by push_cast; linear_combination -hb) n
    rw [hS, hl, show ((9 : ℤ) : L) = b * (3 - b) by push_cast; linear_combination hb, mul_pow,
      show (t ^ n) ^ 2 - (b ^ n + (3 - b) ^ n) * t ^ n + b ^ n * (3 - b) ^ n =
        (t ^ n - b ^ n) * (t ^ n - (3 - b) ^ n) by ring]
    have ht' : t ^ 2 + 5 * t + 9 = 0 := by
      simpa [A3, map_ofNat] using ht
    have key (s : L) (hs : s ^ 2 - 3 * s + 9 = 0) : t ^ n ≠ s ^ n := by
      intro h
      have hs3 : s ^ 3 = -27 := by linear_combination (s + 3) * hs
      have h27 : ((-t) ^ 3) ^ n = (27 : L) ^ n := by
        rw [show (-t) ^ 3 = (-1) * t ^ 3 by ring, mul_pow, ← pow_mul, mul_comm 3 n, pow_mul, h,
          ← pow_mul, mul_comm n 3, pow_mul, hs3, ← mul_pow]
        norm_num
      have h3 : (-t) ^ (3 * n) = (3 : L) ^ (3 * n) := by
        rw [pow_mul, pow_mul, h27]
        norm_num
      have h3' : (-t) ^ (3 * n) = ((3 : ℕ) : L) ^ (3 * n) := by exact_mod_cast h3
      exact not_pow_eq_prime_pow (L := L) 3 (by norm_num) (-5) (by decide) (t := -t) (n := 3 * n)
        (by omega) h3' (by push_cast; linear_combination ht')
    refine mul_ne_zero (sub_ne_zero.mpr (key b hb)) (sub_ne_zero.mpr (key (3 - b) ?_))
    linear_combination hb
  · left
    exact ht

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **Separation at 3 for row 19.** -/
theorem commute_row19_of_commute_frobenius_pow (G H ε u : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 3 * ε = 0) (hε : ε ^ 2 = 1)
    (hminus : ∀ x, ε x = -x → (H ^ 2 + 3 : Module.End K V) x = 0)
    (hplus : ∀ x, ε x = x → ((H - 1) * (H + 1) : Module.End K V) x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  let _ : CommRing (commAlg G H ε) := commAlgCommRing hGH hGε hHε
  let g : commAlg G H ε := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H ε := ⟨H, mem_commAlg (by simp)⟩
  let e : commAlg G H ε := ⟨ε, mem_commAlg (by simp)⟩
  have R1 : g ^ 2 - h * g + 3 * e = 0 := Subtype.ext hq
  set W : Module.End K V := G ^ 2 with hW
  have hWε : Commute W ε := hGε.pow_left 2
  -- A(W) vanishes on ε = 1
  have IA : (g ^ 2) ^ 2 + 5 * g ^ 2 + 9 =
      3 * (g ^ 2 + h * g + 3) * (1 - e) + g ^ 2 * ((h - 1) * (h + 1)) := by
    linear_combination (g ^ 2 + h * g + 3) * R1
  have hAW : aeval W (A3 K) = W ^ 2 + 5 * W + 9 := by
    simp [A3, map_ofNat]
  have hA (x : V) (hx : ε x = x) : aeval W (A3 K) x = 0 := by
    have e' := congrArg (fun y : commAlg G H ε ↦ (y : Module.End K V) x) IA
    change ((G ^ 2) ^ 2 + 5 * G ^ 2 + 9 : Module.End K V) x =
      (3 * (G ^ 2 + H * G + 3) * (1 - ε) + G ^ 2 * ((H - 1) * (H + 1)) : Module.End K V) x at e'
    have h1 : ((1 : Module.End K V) - ε) x = 0 := by
      rw [LinearMap.sub_apply, one_apply_eq_self, hx, sub_self]
    rw [hAW, e', LinearMap.add_apply, mul_apply_eq_comp, h1, map_zero, mul_apply_eq_comp,
      hplus x hx, map_zero, add_zero]
  -- B(W) vanishes on ε = −1
  have IB : (g ^ 2) ^ 2 - 3 * g ^ 2 + 9 =
      g ^ 2 * (h ^ 2 + 3) + (9 - 3 * g ^ 2 - 3 * h * g) * (1 + e) := by
    linear_combination (g ^ 2 + h * g - 3) * R1
  have hBW : aeval W (B3 K) = W ^ 2 - 3 * W + 9 := by
    simp [B3, map_ofNat]
  have hB (x : V) (hx : ε x = -x) : aeval W (B3 K) x = 0 := by
    have e' := congrArg (fun y : commAlg G H ε ↦ (y : Module.End K V) x) IB
    change ((G ^ 2) ^ 2 - 3 * G ^ 2 + 9 : Module.End K V) x =
      (G ^ 2 * (H ^ 2 + 3) + (9 - 3 * G ^ 2 - 3 * H * G) * (1 + ε) : Module.End K V) x at e'
    have h1 : ((1 : Module.End K V) + ε) x = 0 := by
      rw [LinearMap.add_apply, one_apply_eq_self, hx, add_neg_cancel]
    rw [hBW, e', LinearMap.add_apply, mul_apply_eq_comp, hminus x hx, map_zero,
      mul_apply_eq_comp, h1, map_zero, add_zero]
  -- the separating polynomial
  obtain ⟨α, β, hab⟩ := isCoprime_A3_S3 K hk
  let P : Module.End K V := aeval W ((S3 K k).comp (X ^ k))
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ := B3_dvd K k
    change aeval W ((S3 K k).comp (X ^ k)) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp, hB x hx, map_zero]
  · intro x hx
    have e' := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul (aeval W) α, map_mul (aeval W) β, map_one, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, hA x hx, map_zero, zero_add, one_apply_eq_self] at e'
    exact e'
  · have hP : P = aeval (W ^ k) (S3 K k) := by
      change aeval W ((S3 K k).comp (X ^ k)) = _
      rw [aeval_comp, aeval_X_pow]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

/-- **Table 1, row 19 (level 44): centrality of the deck element** in a Frobenius-equivariant
faithful action, with `G² − HG + 3ε = 0`, `(H − 1)(H + 1) = 0` on δ = 1 and `H² = −3` on δ = −1. -/
theorem row19_commute {Γ : Type*} [Group Γ] [Finite Γ] (G H ε : Module.End K V)
    (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ) (δ₀ : Γ)
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 3 * ε = 0) (hε2 : ε ^ 2 = 1)
    (hminus : ∀ x, ε x = -x → (H ^ 2 + 3 : Module.End K V) x = 0)
    (hplus : ∀ x, ε x = x → ((H - 1) * (H + 1) : Module.End K V) x = 0)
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
  have hcd := commute_row19_of_commute_frobenius_pow G H ε (ρ g) hGH hGε hHε hq hε2 hminus hplus
    hm hcomm
  have hcd' : Commute (ρ g) (ρ δ₀) := by
    rcases hδ with h | h
    · rw [h]; exact hcd
    · rw [h]; exact hcd.neg_right
  apply hfaith
  rw [map_mul, map_mul]
  exact hcd'.eq

end Paper60.OpusFour.Separation

#print axioms Paper60.OpusFour.Separation.isCoprime_A3_S3
#print axioms Paper60.OpusFour.Separation.commute_row19_of_commute_frobenius_pow
#print axioms Paper60.OpusFour.Separation.row19_commute
