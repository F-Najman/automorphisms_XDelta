import Paper60.Row72Hecke.Normality

/-! # Separating ⟨31⟩ at level 72 by powers of the twisted Frobenius at 31 (Worker 1)

Adaptation of `Row72Hecke.Normality` (Frobenius at 37) to the prime 31. `G`, `H`, `δ` commute,
`G² − HG + 31δ = 0` (`G = ⟨31⟩ Frob₃₁`, `δ = ⟨31⟩`), `δ² = 1`, and
* `(H + 4)(H − 8)(H + 10)(H − 2) = 0` on `δ = 1`,
* `H (H² + 12) = 0` on `δ = −1`.
With `W = G²`, `P = 31² = 961`:
* on `δ = 1`, `A(W) = (W² + 46W + P)(W² − 2W + P)(W² − 38W + P)(W² + 58W + P) = 0`;
* on `δ = −1`, `B(W) = (W − 31)(W² − 50W + P) = 0`.
No root of a factor of `A` has a power equal to the same power of `31` (31 ∤ a) or of a root of
`W² − 50W + P` (`961y² − 50a y + (a² − 1344)` has no integer root and is linear mod 31). The
cofactors of the two identities were computed with Sage (`quo_rem`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Paper60.Lemma82.Sep72

open Polynomial Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality

/-- `S_k(Y) = (Y − 31^k)(Y² − v_k Y + 961^k)`. -/
noncomputable def S (K : Type*) [Field K] (n : ℕ) : K[X] :=
  (X - C ((31 : K) ^ n)) * (X ^ 2 - C (lucas 50 961 n : K) * X + C (((961 : ℤ) : K) ^ n))

/-- `B(X) = (X − 31)(X² − 50X + 961)`. -/
noncomputable def B (K : Type*) [Field K] : K[X] :=
  (X - C 31) * (X ^ 2 - C ((50 : ℤ) : K) * X + C ((961 : ℤ) : K))

/-- `X² + aX + 961`. -/
noncomputable def Aq (K : Type*) [Field K] (a : ℤ) : K[X] := X ^ 2 + C (a : K) * X + C 961

/-- `A(X)`. -/
noncomputable def A (K : Type*) [Field K] : K[X] := Aq K 46 * Aq K (-2) * Aq K (-38) * Aq K 58

theorem B_dvd (K : Type*) [Field K] (n : ℕ) : B K ∣ (S K n).comp (X ^ n) := by
  simp only [S, B, mul_comp, sub_comp, X_comp, C_comp, add_comp, pow_comp]
  apply mul_dvd_mul
  · rw [C_pow]
    exact sub_dvd_pow_sub_pow _ _ _
  · rw [← pow_mul, mul_comm n 2]
    simpa [pow_mul] using quad_dvd K 50 961 n

theorem isCoprime_Aq_S (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) (a : ℤ)
    (ha : ¬ (31 : ℤ) ∣ a)
    (hint : ∀ c : ℤ, 961 * c ^ 2 - (50 * a) * c + (a ^ 2 - 1344) ≠ 0) :
    IsCoprime (Aq K a) ((S K n).comp (X ^ n)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (Aq K a) = 0
  · right
    have ht' : t ^ 2 + a * t + 961 = 0 := by
      simpa [Aq, map_ofNat] using ht
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (X ^ 2 - C 50 * X + C 961 : L[X]) (by
      rw [show (X ^ 2 - C 50 * X + C 961 : L[X]).degree = 2 by compute_degree!]
      decide)
    have hb' : b ^ 2 - 50 * b + 961 = 0 := by simpa using hb
    have hl := lucas_eq (50 : ℤ) 961 b (50 - b) (by push_cast; ring)
      (by push_cast; linear_combination -hb') n
    simp only [S, aeval_comp, map_mul, map_sub, map_add, aeval_X, map_pow, map_intCast,
      map_ofNat]
    rw [hl]
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ not_pow_eq_prime_pow (L := L) 31 (by norm_num) a ha hn
      (by exact_mod_cast h) (by push_cast; linear_combination ht')) ?_
    have hfac : (t ^ n) ^ 2 - (b ^ n + (50 - b) ^ n) * t ^ n + (((961 : ℤ) : L)) ^ n =
        (t ^ n - b ^ n) * (t ^ n - (50 - b) ^ n) := by
      rw [show ((961 : ℤ) : L) = b * (50 - b) by push_cast; linear_combination hb', mul_pow]
      ring
    rw [hfac]
    have hy : ∀ y : L, IsIntegral ℤ y → ((961 : ℤ) : L) * y ^ 2 + (-(-a * 50) : ℤ) * y +
        (((-a) ^ 2 + 50 ^ 2 - 4 * 961 : ℤ) : L) = 0 → False := fun y hy h ↦
      not_isIntegral_root_mod 31 961 (50 * a) (a ^ 2 - 1344) (by norm_num) (by omega) hint hy
        (by push_cast at h ⊢; linear_combination h)
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ not_pow_eq_pow 961 (-a) 50 (by norm_num) hy hn
      (by push_cast; linear_combination ht') (by push_cast; linear_combination hb') h)
      (sub_ne_zero.mpr fun h ↦ not_pow_eq_pow 961 (-a) 50 (by norm_num) hy hn
        (by push_cast; linear_combination ht') (by push_cast; linear_combination hb') h)
  · left
    exact ht

theorem isCoprime_A_S (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    IsCoprime (A K) ((S K n).comp (X ^ n)) := by
  refine IsCoprime.mul_left (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_) ?_
  · refine isCoprime_Aq_S K hn 46 (by norm_num) fun c h ↦ ?_
    have h1 : c ≤ 3 := by nlinarith
    have h2 : -3 ≤ c := by nlinarith
    interval_cases c <;> omega
  · refine isCoprime_Aq_S K hn (-2) (by norm_num) fun c h ↦ ?_
    have h1 : c ≤ 3 := by nlinarith
    have h2 : -3 ≤ c := by nlinarith
    interval_cases c <;> omega
  · refine isCoprime_Aq_S K hn (-38) (by norm_num) fun c h ↦ ?_
    have h1 : c ≤ 3 := by nlinarith
    have h2 : -3 ≤ c := by nlinarith
    interval_cases c <;> omega
  · refine isCoprime_Aq_S K hn 58 (by norm_num) fun c h ↦ ?_
    have h1 : c ≤ 3 := by nlinarith
    have h2 : -3 ≤ c := by nlinarith
    interval_cases c <;> omega

/-- **Separation of the ⟨31⟩-eigenspaces at level 72.** -/
theorem commute_of_frobenius_pow_31 {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (G H δ u : Module.End K V)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 31 * δ = 0) (hδ : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → ((H + 4) * (H - 8) * (H + 10) * (H - 2) : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → (H * (H ^ 2 + 12) : Module.End K V) x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u δ := by
  let _ : CommRing (commAlg G H δ) := commAlgCommRing hGH hGδ hHδ
  let g : commAlg G H δ := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H δ := ⟨H, mem_commAlg (by simp)⟩
  let d : commAlg G H δ := ⟨δ, mem_commAlg (by simp)⟩
  have R1 : g ^ 2 - h * g + 31 * d = 0 := Subtype.ext hq
  set W : Module.End K V := G ^ 2 with hW
  have hWδ : Commute W δ := hGδ.pow_left 2
  let Q0 : commAlg G H δ := g^14 + g^13*h + g^12*h^2 + g^11*h^3 + g^10*h^4 + g^9*h^5 + g^8*h^6 +
    g^7*h^7 + 33*g^12 + 2*g^11*h - 29*g^10*h^2 - 60*g^9*h^3 - 91*g^8*h^4 - 122*g^7*h^5 +
    31*g^6*h^6 + 1405*g^10 + 1343*g^9*h + 2242*g^8*h^2 + 4102*g^7*h^3 - 2821*g^6*h^4 +
    961*g^5*h^5 + 42141*g^8 + 508*g^7*h + 69502*g^6*h^2 - 57660*g^5*h^3 + 29791*g^4*h^4 +
    1306371*g^6 + 1290623*g^5*h - 863939*g^4*h^2 + 923521*g^3*h^3 + 41856355*g^4 +
    1847042*g^3*h + 28629151*g^2*h^2 + 944761983*g^2 + 887503681*g*h + 27512614111
  have IA : ((g ^ 2) ^ 2 + 46 * g ^ 2 + 961) * ((g ^ 2) ^ 2 - 2 * g ^ 2 + 961) *
      ((g ^ 2) ^ 2 - 38 * g ^ 2 + 961) * ((g ^ 2) ^ 2 + 58 * g ^ 2 + 961) =
      g ^ 8 * ((h - 4) * (h + 8) * (h - 10) * (h + 2)) * ((h + 4) * (h - 8) * (h + 10) * (h - 2)) +
        31 * Q0 * (1 - d) := by
    linear_combination Q0 * R1
  have hAW : aeval W (A K) = (W ^ 2 + 46 * W + 961) * (W ^ 2 - 2 * W + 961) *
      (W ^ 2 - 38 * W + 961) * (W ^ 2 + 58 * W + 961) := by
    simp [A, Aq, map_ofNat, sub_eq_add_neg]
  have hA (x : V) (hx : δ x = x) : aeval W (A K) x = 0 := by
    have e := congrArg (fun y : commAlg G H δ ↦ (y : Module.End K V) x) IA
    change (((G ^ 2) ^ 2 + 46 * G ^ 2 + 961) * ((G ^ 2) ^ 2 - 2 * G ^ 2 + 961) *
      ((G ^ 2) ^ 2 - 38 * G ^ 2 + 961) * ((G ^ 2) ^ 2 + 58 * G ^ 2 + 961) : Module.End K V) x =
      (G ^ 8 * ((H - 4) * (H + 8) * (H - 10) * (H + 2)) * ((H + 4) * (H - 8) * (H + 10) * (H - 2)) +
        31 * (Q0 : Module.End K V) * (1 - δ) : Module.End K V) x at e
    rw [hAW, e, LinearMap.add_apply, mul_apply_eq_comp, hplus x hx, map_zero, zero_add,
      mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hx, sub_self, map_zero]
  let Q1 : commAlg G H δ := g ^ 4 + g ^ 3 * h + g ^ 2 * h ^ 2 - 50 * g ^ 2 - 31 * g * h + 961
  have IB : (g ^ 2 - 31) * ((g ^ 2) ^ 2 - 50 * g ^ 2 + 961) =
      g ^ 3 * (h * (h ^ 2 + 12)) - 31 * Q1 * (1 + d) := by
    linear_combination Q1 * R1
  have hBW : aeval W (B K) = (W - 31) * (W ^ 2 - 50 * W + 961) := by
    simp [B, map_ofNat]
  have hB (x : V) (hx : δ x = -x) : aeval W (B K) x = 0 := by
    have e := congrArg (fun y : commAlg G H δ ↦ (y : Module.End K V) x) IB
    change ((G ^ 2 - 31) * ((G ^ 2) ^ 2 - 50 * G ^ 2 + 961) : Module.End K V) x =
      (G ^ 3 * (H * (H ^ 2 + 12)) - 31 * (Q1 : Module.End K V) * (1 + δ) : Module.End K V) x at e
    rw [hBW, e, LinearMap.sub_apply, mul_apply_eq_comp, hminus x hx, map_zero,
      mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hx, add_neg_cancel,
      map_zero, sub_zero]
  obtain ⟨α, β, hab⟩ := isCoprime_A_S K hk
  let P : Module.End K V := aeval W ((S K k).comp (X ^ k))
  have hPδ : Commute P δ := (commute_aeval hWδ.symm _).symm
  refine commute_of_separating δ u P (aeval W β) two_ne_zero hδ hPδ
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ := B_dvd K k
    change aeval W ((S K k).comp (X ^ k)) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp, hB x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, hA x hx, map_zero, zero_add, one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ k) (S K k) := by
      change aeval W ((S K k).comp (X ^ k)) = _
      rw [aeval_comp, aeval_X_pow]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

end Paper60.Lemma82.Sep72

#print axioms Paper60.Lemma82.Sep72.commute_of_frobenius_pow_31
