import Paper60.OpusFour.Separation3

/-! # Separation at 5 for X_Δ(192), Δ = ⟨−1, 91, 191⟩ (Worker 2)

At the good prime `5 ∈ Δ` (so `E = 1`) the Hecke data on S₂(Γ_Δ(192)) (Magma, `magma_h192.m`) are
`(T − 2)(T + 2) = 0` on `⟨7⟩ = 1` (= S₂(Γ₀(192))) and `T(T² − 12) = 0` on `⟨7⟩ = −1`
(= S₂(192, (24/·))). The minus trace does not vanish, so `Separation.commute_of_plus_factors` does
not apply; the argument of `Separation3` is adapted. With `W = G²` and `G² − HG + 5 = 0`:

* on `ε = 1`, `A(W) = W² + 6W + 25 = G²(H² − 4)` vanishes;
* on `ε = −1`, `B(W) = (W + 5)(W² − 2W + 25) = G³ · H(H² − 12)` vanishes.

For `k > 0` let `S_k(Y) = (Y − (−5)^k)(Y² − v_k Y + 25^k)`, `v_k` the Lucas sequence of
`X² − 2X + 25`, so that `B ∣ S_k(X^k)`. No root `t` of `A` has `t^k = (−5)^k` (`5 ∤ 6`,
`not_pow_eq_prime_pow`) or `t^k = s^k` for a root `s` of `X² − 2X + 25`
(`25y² + 12y − 60` has no algebraic integer root, modulo 5; `not_pow_eq_pow`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82.Sep192

open Polynomial Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality

/-- `S_k(Y) = (Y − (−5)^k)(Y² − v_k Y + 25^k)`. -/
noncomputable def S (K : Type*) [Field K] (n : ℕ) : K[X] :=
  (X - C ((-5 : K) ^ n)) * (X ^ 2 - C (lucas 2 25 n : K) * X + C (((25 : ℤ) : K) ^ n))

/-- `B(X) = (X + 5)(X² − 2X + 25)`. -/
noncomputable def B (K : Type*) [Field K] : K[X] :=
  (X - C (-5 : K)) * (X ^ 2 - C ((2 : ℤ) : K) * X + C ((25 : ℤ) : K))

/-- `A(X) = X² + 6X + 25`. -/
noncomputable def A (K : Type*) [Field K] : K[X] := X ^ 2 + C 6 * X + C 25

theorem B_dvd (K : Type*) [Field K] (n : ℕ) : B K ∣ (S K n).comp (X ^ n) := by
  simp only [S, B, mul_comp, sub_comp, add_comp, X_comp, C_comp, pow_comp]
  refine mul_dvd_mul ?_ ?_
  · rw [C_pow]
    exact sub_dvd_pow_sub_pow _ _ _
  · rw [← pow_mul, mul_comm n 2]
    simpa [pow_mul] using quad_dvd K 2 25 n

theorem isCoprime_A_S (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    IsCoprime (A K) ((S K n).comp (X ^ n)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (A K) = 0
  · right
    have hS : aeval t ((S K n).comp (X ^ n)) =
        (t ^ n - (-5 : L) ^ n) *
          ((t ^ n) ^ 2 - (lucas 2 25 n : L) * t ^ n + ((25 : ℤ) : L) ^ n) := by
      rw [aeval_comp, aeval_X_pow]
      simp [S, map_ofNat]
    obtain ⟨b, hb0⟩ := IsAlgClosed.exists_root (X ^ 2 - C 2 * X + C 25 : L[X]) (by
      rw [show (X ^ 2 - C 2 * X + C 25 : L[X]).degree = 2 by compute_degree!]
      decide)
    have hb : b ^ 2 - 2 * b + 25 = 0 := by simpa using hb0
    have hl := lucas_eq (2 : ℤ) 25 b (2 - b) (by push_cast; ring)
      (by push_cast; linear_combination -hb) n
    have ht' : t ^ 2 + 6 * t + 25 = 0 := by
      simpa [A, map_ofNat] using ht
    rw [hS, hl, show ((25 : ℤ) : L) = b * (2 - b) by push_cast; linear_combination hb, mul_pow,
      show (t ^ n) ^ 2 - (b ^ n + (2 - b) ^ n) * t ^ n + b ^ n * (2 - b) ^ n =
        (t ^ n - b ^ n) * (t ^ n - (2 - b) ^ n) by ring]
    have hy : ∀ y : L, IsIntegral ℤ y → ((25 : ℤ) : L) * y ^ 2 + (-((-6) * 2) : ℤ) * y +
        (((-6) ^ 2 + 2 ^ 2 - 4 * 25 : ℤ) : L) = 0 → False := fun y hy h ↦
      not_isIntegral_root_mod 5 25 12 (-60) (by norm_num) (by decide) (fun c hc ↦ by
          have h1 : c ≤ 2 := by nlinarith
          have h2 : -2 ≤ c := by nlinarith
          interval_cases c <;> omega) hy
        (by push_cast at h ⊢; linear_combination h)
    have key (s : L) (hs : s ^ 2 - 2 * s + 25 = 0) : t ^ n ≠ s ^ n := fun h ↦
      not_pow_eq_pow 25 (-6) 2 (by norm_num) hy hn
        (by push_cast; linear_combination ht') (by push_cast; linear_combination hs) h
    have key5 : t ^ n ≠ (-5 : L) ^ n := by
      intro h
      have hs' : (-t) ^ n = (5 : L) ^ n :=
        calc (-t) ^ n = (-1) ^ n * t ^ n := neg_pow t n
          _ = (-1) ^ n * (-5) ^ n := by rw [h]
          _ = ((-1) * (-5)) ^ n := (mul_pow _ _ _).symm
          _ = 5 ^ n := by norm_num
      exact not_pow_eq_prime_pow (L := L) 5 (by norm_num) (-6) (by decide) hn
        (by exact_mod_cast hs') (by push_cast; linear_combination ht')
    refine mul_ne_zero (sub_ne_zero.mpr key5)
      (mul_ne_zero (sub_ne_zero.mpr (key b hb)) (sub_ne_zero.mpr (key (2 - b) ?_)))
    linear_combination hb
  · left
    exact ht

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **Separation at 5 for level 192.** -/
theorem commute_of_commute_frobenius_pow (G H ε u : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 5 = 0) (hε : ε ^ 2 = 1)
    (hplus : ∀ x, ε x = x → (H ^ 2 - 4 : Module.End K V) x = 0)
    (hminus : ∀ x, ε x = -x → (H * (H ^ 2 - 12) : Module.End K V) x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  let _ : CommRing (commAlg G H ε) := commAlgCommRing hGH hGε hHε
  let g : commAlg G H ε := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H ε := ⟨H, mem_commAlg (by simp)⟩
  have R1 : g ^ 2 - h * g + 5 = 0 := Subtype.ext hq
  set W : Module.End K V := G ^ 2 with hW
  have hWε : Commute W ε := hGε.pow_left 2
  -- A(W) vanishes on ε = 1
  have IA : (g ^ 2) ^ 2 + 6 * g ^ 2 + 25 = g ^ 2 * (h ^ 2 - 4) := by
    linear_combination (g ^ 2 + 5 + h * g) * R1
  have hAW : aeval W (A K) = W ^ 2 + 6 * W + 25 := by
    simp [A, map_ofNat]
  have hA (x : V) (hx : ε x = x) : aeval W (A K) x = 0 := by
    have e := congrArg (fun y : commAlg G H ε ↦ (y : Module.End K V) x) IA
    change ((G ^ 2) ^ 2 + 6 * G ^ 2 + 25 : Module.End K V) x =
      (G ^ 2 * (H ^ 2 - 4) : Module.End K V) x at e
    rw [hAW, e, mul_apply_eq_comp, hplus x hx, map_zero]
  -- B(W) vanishes on ε = −1
  have IB : (g ^ 2 + 5) * ((g ^ 2) ^ 2 - 2 * g ^ 2 + 25) = g ^ 3 * (h * (h ^ 2 - 12)) := by
    linear_combination (h * g * (2 * h * g + (g ^ 2 - h * g + 5)) + g ^ 2 * (h ^ 2 - 12) +
      (g ^ 2 - h * g + 5) * (2 * h * g + (g ^ 2 - h * g + 5))) * R1
  have hBW : aeval W (B K) = (W + 5) * (W ^ 2 - 2 * W + 25) := by
    simp [B, map_ofNat]
  have hB (x : V) (hx : ε x = -x) : aeval W (B K) x = 0 := by
    have e := congrArg (fun y : commAlg G H ε ↦ (y : Module.End K V) x) IB
    change ((G ^ 2 + 5) * ((G ^ 2) ^ 2 - 2 * G ^ 2 + 25) : Module.End K V) x =
      (G ^ 3 * (H * (H ^ 2 - 12)) : Module.End K V) x at e
    rw [hBW, e, mul_apply_eq_comp, hminus x hx, map_zero]
  -- the separating polynomial
  obtain ⟨α, β, hab⟩ := isCoprime_A_S K hk
  let P : Module.End K V := aeval W ((S K k).comp (X ^ k))
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ := B_dvd K k
    change aeval W ((S K k).comp (X ^ k)) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp, hB x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul (aeval W) α, map_mul (aeval W) β, map_one, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, hA x hx, map_zero, zero_add, one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ k) (S K k) := by
      change aeval W ((S K k).comp (X ^ k)) = _
      rw [aeval_comp, aeval_X_pow]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

end Paper60.Lemma82.Sep192

#print axioms Paper60.Lemma82.Sep192.B_dvd
#print axioms Paper60.Lemma82.Sep192.isCoprime_A_S
#print axioms Paper60.Lemma82.Sep192.commute_of_commute_frobenius_pow
