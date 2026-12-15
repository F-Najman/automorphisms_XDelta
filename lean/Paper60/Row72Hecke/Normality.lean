import Paper60.Row48Hecke.Normality

/-! # Separating the two diamond eigenspaces by powers of Frobenius at 37 (level 72)

Linear algebra for the normality step of Table 1, row 34, under explicit hypotheses only. G, H and
δ are commuting endomorphisms of a vector space over a field of characteristic zero, with
- G² − HG + 37δ = 0, the Eichler–Shimura relation at 37 for G = ⟨37⟩F (here ⟨37⟩ = δ);
- δ² = 1;
- (H − 6)(H + 10)(H − 2) = 0 on the δ = 1 eigenspace, and H³ + 64H = 0 on the δ = −1 eigenspace.

Write W = G² and P = 37².
* On δ = 1, W satisfies A(W) = (W² + 38W + P)(W² − 26W + P)(W² + 70W + P) = 0.
* On δ = −1, W satisfies B(W) = (W − 37)(W² − 10W + P) = 0.
* For each a ∈ {38, −26, 70}, no root t of W² + aW + P has t^k = 37^k (37 ∤ a), and no such t has
  t^k = s^k for a root s of W² − 10W + P: then z = t/s is a root of unity and z + z⁻¹ would be an
  algebraic integer root of P X² + 10a X + (a² − 5376), which is linear modulo 37 and has no
  integer root.

The number theory is stated for a general prime and general quadratics, and the operator
argument reuses `Row48Hecke.Normality.commute_of_separating`. -/

namespace Paper60.Row72Hecke.Normality

open Polynomial Paper60.Row48Hecke.Normality

/-! ### Number theory, for a general prime -/

/-- If t² + at + p² = 0 and p ∤ a, no positive power of t equals the same power of p. -/
theorem not_pow_eq_prime_pow {L : Type*} [Field L] [CharZero L] (p : ℕ) (hp : 0 < p) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) {t : L} {n : ℕ} (hn : 0 < n) (ht : t ^ n = (p : L) ^ n)
    (hq : t ^ 2 + a * t + (p : L) ^ 2 = 0) : False := by
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne'
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at ht
    exact pow_ne_zero n hp0 ht.symm
  set z := t / p with hzdef
  have hz : z ^ n = 1 := by rw [hzdef, div_pow, ht, div_self (pow_ne_zero _ hp0)]
  have hz0 : z ≠ 0 := div_ne_zero ht0 hp0
  have hint : IsIntegral ℤ z :=
    ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', by simp [hz]⟩
  have hinv : z⁻¹ = z ^ (n - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0, ← pow_succ, Nat.sub_add_cancel hn, hz]
  have hsum : IsIntegral ℤ (z + z⁻¹) := hint.add (hinv ▸ hint.pow _)
  have hval : z + z⁻¹ = algebraMap ℚ L (-(a : ℚ) / p) := by
    rw [map_div₀, map_neg, map_intCast, map_natCast, hzdef, inv_div]
    field_simp
    linear_combination hq
  rw [hval] at hsum
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hsum)
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hy' : (p : ℚ) * y = -a := by
    rw [algebraMap_int_eq, eq_intCast] at hy
    rw [hy]
    field_simp
  have hz' : ((p : ℤ) * y : ℤ) = -a := by exact_mod_cast hy'
  exact ha ⟨-y, by linarith⟩

/-- An algebraic integer root of A X² + B X + C with p ∣ A, p ∤ B is an integer root. -/
theorem not_isIntegral_root_mod {L : Type*} [Field L] [CharZero L] (p : ℕ) [Fact p.Prime]
    (A B C₀ : ℤ) (hA : (p : ℤ) ∣ A) (hB : ¬ (p : ℤ) ∣ B)
    (hint : ∀ c : ℤ, A * c ^ 2 - B * c + C₀ ≠ 0) {s : L} (hs : IsIntegral ℤ s)
    (h : (A : L) * s ^ 2 + B * s + C₀ = 0) : False := by
  let q : ℤ[X] := C A * X ^ 2 + C B * X + C C₀
  have hq : aeval s q = 0 := by
    simpa [q] using h
  have hdvd := minpoly.isIntegrallyClosed_dvd hs hq
  have hmon := minpoly.monic hs
  have hpos := minpoly.natDegree_pos hs
  let φ := Int.castRingHom (ZMod p)
  have hdvd' := Polynomial.map_dvd φ hdvd
  have hφA : φ A = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr hA
  have hφB : φ B ≠ 0 := fun h ↦ hB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h)
  have hpm : q.map φ = C (φ B) * X + C (φ C₀) := by
    simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hφA,
      C_0, zero_mul, zero_add]
  have hlin : (q.map φ).natDegree = 1 := by
    rw [hpm, natDegree_add_C, natDegree_C_mul_X _ hφB]
  have hne : q.map φ ≠ 0 := fun h0 ↦ by
    rw [h0, natDegree_zero] at hlin
    exact zero_ne_one hlin
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd' hne
  rw [hmon.natDegree_map, hlin] at hdeg
  have h1 : (minpoly ℤ s).natDegree = 1 := by omega
  have heq := hmon.eq_X_add_C h1
  have hroot := minpoly.aeval ℤ s
  rw [heq] at hroot
  simp only [map_add, aeval_X, eq_intCast, map_intCast] at hroot
  set c := (minpoly ℤ s).coeff 0
  have hs' : s = -(c : L) := by linear_combination hroot
  rw [hs'] at h
  have hz : ((A * c ^ 2 - B * c + C₀ : ℤ) : L) = 0 := by
    push_cast
    linear_combination h
  exact hint c (by exact_mod_cast hz)

/-- A root of t² − at + P and a root of s² − cs + P have no common positive power, as soon as
P X² − ac X + (a² + c² − 4P) has no algebraic integer root. -/
theorem not_pow_eq_pow {L : Type*} [Field L] [CharZero L] (P a c : ℤ) (hP : P ≠ 0)
    (hy : ∀ y : L, IsIntegral ℤ y → (P : L) * y ^ 2 + (-(a * c) : ℤ) * y +
      ((a ^ 2 + c ^ 2 - 4 * P : ℤ) : L) = 0 → False)
    {t s : L} {k : ℕ} (hk : 0 < k) (ht : t ^ 2 - a * t + P = 0) (hs : s ^ 2 - c * s + P = 0)
    (h : t ^ k = s ^ k) : False := by
  have hPL : (P : L) ≠ 0 := by exact_mod_cast hP
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hPL
    linear_combination hs
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hPL
    linear_combination ht
  set z := t / s with hzdef
  have hz : z ^ k = 1 := by rw [hzdef, div_pow, h, div_self (pow_ne_zero _ hs0)]
  have hz0 : z ≠ 0 := div_ne_zero ht0 hs0
  have hint : IsIntegral ℤ z :=
    ⟨X ^ k - C 1, monic_X_pow_sub_C 1 hk.ne', by simp [hz]⟩
  have hinv : z⁻¹ = z ^ (k - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0, ← pow_succ, Nat.sub_add_cancel hk, hz]
  apply hy _ (hint.add (hinv ▸ hint.pow _))
  have hq : (P : L) * (t ^ 2 + s ^ 2) ^ 2 - a * c * (t ^ 2 + s ^ 2) * t * s +
      (a ^ 2 + c ^ 2 - 4 * P) * t ^ 2 * s ^ 2 = 0 := by
    linear_combination
      (-P ^ 2 + P * a ^ 2 + P * a * t - 2 * P * s ^ 2 + P * t ^ 2 - a ^ 2 * c * s + a ^ 2 * s ^ 2 -
        a * c * s * t + c ^ 2 * s ^ 2) * ht +
      (P ^ 2 - P * a ^ 2 - 2 * P * a * t + P * c * s + P * s ^ 2 + a ^ 3 * t - a * c * s * t) * hs
  have hsum : z + z⁻¹ = (t ^ 2 + s ^ 2) / (t * s) := by
    rw [hzdef, inv_div]
    field_simp
  rw [hsum]
  field_simp
  push_cast
  linear_combination hq

/-! ### Lucas sequences -/

/-- vₙ = sⁿ + s'ⁿ for the two roots of X² − cX + P. -/
def lucas (c P : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => c
  | n + 2 => c * lucas c P (n + 1) - P * lucas c P n

theorem lucas_eq {R : Type*} [CommRing R] (c P : ℤ) (x y : R) (hs : x + y = c) (hp : x * y = P) :
    ∀ n, (lucas c P n : R) = x ^ n + y ^ n
  | 0 => by simp [lucas]; norm_num
  | 1 => by simp [lucas, hs]
  | n + 2 => by
    rw [lucas, Int.cast_sub, Int.cast_mul, Int.cast_mul, lucas_eq c P x y hs hp (n + 1),
      lucas_eq c P x y hs hp n]
    linear_combination (x ^ (n + 1) + y ^ (n + 1)) * hs.symm - (x ^ n + y ^ n) * hp.symm

theorem quad_dvd (K : Type*) [Field K] (c P : ℤ) (n : ℕ) :
    (X ^ 2 - C (c : K) * X + C (P : K) : K[X]) ∣
      X ^ (2 * n) - C (lucas c P n : K) * X ^ n + C ((P : K) ^ n) := by
  let f : K[X] := X ^ 2 - C (c : K) * X + C (P : K)
  apply AdjoinRoot.mk_eq_zero.mp
  set x := AdjoinRoot.root f
  have hx : x ^ 2 - c * x + P = 0 := by
    have h := AdjoinRoot.mk_self (f := f)
    simpa [f, x] using h
  have hl := lucas_eq c P x (c - x) (by ring) (by linear_combination -hx) n
  simp only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  change x ^ (2 * n) - _ * x ^ n + _ = 0
  rw [show (AdjoinRoot.of f) (lucas c P n : K) = (lucas c P n : AdjoinRoot f) from map_intCast _ _,
    show (AdjoinRoot.of f) (P : K) = (P : AdjoinRoot f) from map_intCast _ _, hl,
    show (P : AdjoinRoot f) = x * (c - x) by linear_combination hx, mul_pow]
  ring

/-! ### The polynomials at 37 -/

/-- S_k(Y) = (Y − 37^k)(Y² − v_k Y + 1369^k). -/
noncomputable def S (K : Type*) [Field K] (n : ℕ) : K[X] :=
  (X - C ((37 : K) ^ n)) * (X ^ 2 - C (lucas 10 1369 n : K) * X + C (((1369 : ℤ) : K) ^ n))

/-- B(X) = (X − 37)(X² − 10X + 1369). -/
noncomputable def B (K : Type*) [Field K] : K[X] :=
  (X - C 37) * (X ^ 2 - C ((10 : ℤ) : K) * X + C ((1369 : ℤ) : K))

/-- The quadratic X² + aX + 1369. -/
noncomputable def Aq (K : Type*) [Field K] (a : ℤ) : K[X] := X ^ 2 + C (a : K) * X + C 1369

/-- A(X) = (X² + 38X + 1369)(X² − 26X + 1369)(X² + 70X + 1369). -/
noncomputable def A (K : Type*) [Field K] : K[X] := Aq K 38 * Aq K (-26) * Aq K 70

theorem B_dvd (K : Type*) [Field K] (n : ℕ) : B K ∣ (S K n).comp (X ^ n) := by
  simp only [S, B, mul_comp, sub_comp, X_comp, C_comp, add_comp, pow_comp]
  apply mul_dvd_mul
  · rw [C_pow]
    exact sub_dvd_pow_sub_pow _ _ _
  · rw [← pow_mul, mul_comm n 2]
    simpa [pow_mul] using quad_dvd K 10 1369 n

theorem isCoprime_Aq_S (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) (a : ℤ)
    (ha : ¬ (37 : ℤ) ∣ a)
    (hint : ∀ c : ℤ, 1369 * c ^ 2 - (10 * a) * c + (a ^ 2 - 5376) ≠ 0) :
    IsCoprime (Aq K a) ((S K n).comp (X ^ n)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (Aq K a) = 0
  · right
    have ht' : t ^ 2 + a * t + 1369 = 0 := by
      simpa [Aq, map_ofNat] using ht
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (X ^ 2 - C 10 * X + C 1369 : L[X]) (by
      rw [show (X ^ 2 - C 10 * X + C 1369 : L[X]).degree = 2 by compute_degree!]
      decide)
    have hb' : b ^ 2 - 10 * b + 1369 = 0 := by simpa using hb
    have hl := lucas_eq (10 : ℤ) 1369 b (10 - b) (by push_cast; ring)
      (by push_cast; linear_combination -hb') n
    simp only [S, aeval_comp, map_mul, map_sub, map_add, aeval_X, map_pow, map_intCast,
      map_ofNat]
    rw [hl]
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ not_pow_eq_prime_pow (L := L) 37 (by norm_num) a ha hn
      (by exact_mod_cast h) (by push_cast; linear_combination ht')) ?_
    have hfac : (t ^ n) ^ 2 - (b ^ n + (10 - b) ^ n) * t ^ n + (((1369 : ℤ) : L)) ^ n =
        (t ^ n - b ^ n) * (t ^ n - (10 - b) ^ n) := by
      rw [show ((1369 : ℤ) : L) = b * (10 - b) by push_cast; linear_combination hb', mul_pow]
      ring
    rw [hfac]
    have hy : ∀ y : L, IsIntegral ℤ y → ((1369 : ℤ) : L) * y ^ 2 + (-(-a * 10) : ℤ) * y +
        (((-a) ^ 2 + 10 ^ 2 - 4 * 1369 : ℤ) : L) = 0 → False := fun y hy h ↦
      not_isIntegral_root_mod 37 1369 (10 * a) (a ^ 2 - 5376) (by norm_num) (by omega) hint hy
        (by push_cast at h ⊢; linear_combination h)
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ not_pow_eq_pow 1369 (-a) 10 (by norm_num) hy hn
      (by push_cast; linear_combination ht') (by push_cast; linear_combination hb') h)
      (sub_ne_zero.mpr fun h ↦ not_pow_eq_pow 1369 (-a) 10 (by norm_num) hy hn
        (by push_cast; linear_combination ht') (by push_cast; linear_combination hb') h)
  · left
    exact ht

theorem isCoprime_A_S (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    IsCoprime (A K) ((S K n).comp (X ^ n)) := by
  refine IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_
  · refine isCoprime_Aq_S K hn 38 (by norm_num) fun c h ↦ ?_
    have h1 : c ≤ 2 := by nlinarith
    have h2 : -2 ≤ c := by nlinarith
    interval_cases c <;> omega
  · refine isCoprime_Aq_S K hn (-26) (by norm_num) fun c h ↦ ?_
    have h1 : c ≤ 2 := by nlinarith
    have h2 : -2 ≤ c := by nlinarith
    interval_cases c <;> omega
  · refine isCoprime_Aq_S K hn 70 (by norm_num) fun c h ↦ ?_
    have h1 : c ≤ 1 := by nlinarith
    have h2 : -1 ≤ c := by nlinarith
    interval_cases c <;> omega

/-! ### The commutation criterion at 37 -/

/-- **Separation of the diamond eigenspaces at level 72.** An endomorphism commuting with some
positive power of G commutes with δ. -/
theorem commute_delta_of_commute_frobenius_pow {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (G H δ u : Module.End K V)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 37 * δ = 0) (hδ : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → ((H - 6) * (H + 10) * (H - 2) : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → (H * (H ^ 2 + 64) : Module.End K V) x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u δ := by
  let _ : CommRing (commAlg G H δ) := commAlgCommRing hGH hGδ hHδ
  let g : commAlg G H δ := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H δ := ⟨H, mem_commAlg (by simp)⟩
  let d : commAlg G H δ := ⟨δ, mem_commAlg (by simp)⟩
  have R1 : g ^ 2 - h * g + 37 * d = 0 := Subtype.ext hq
  set W : Module.End K V := G ^ 2 with hW
  have hWδ : Commute W δ := hGδ.pow_left 2
  -- A(W) vanishes on δ = 1.
  let Q0 : commAlg G H δ := g ^ 10 + g ^ 9 * h + g ^ 8 * h ^ 2 + 45 * g ^ 8 + g ^ 7 * h ^ 3 +
    8 * g ^ 7 * h + g ^ 6 * h ^ 4 - 29 * g ^ 6 * h ^ 2 + 2294 * g ^ 6 + g ^ 5 * h ^ 5 -
    66 * g ^ 5 * h ^ 3 + 1998 * g ^ 5 * h + 37 * g ^ 4 * h ^ 4 - 1073 * g ^ 4 * h ^ 2 +
    84878 * g ^ 4 + 1369 * g ^ 3 * h ^ 3 + 10952 * g ^ 3 * h + 50653 * g ^ 2 * h ^ 2 +
    2279385 * g ^ 2 + 1874161 * g * h + 69343957
  have IA : ((g ^ 2) ^ 2 + 38 * g ^ 2 + 1369) * ((g ^ 2) ^ 2 - 26 * g ^ 2 + 1369) *
      ((g ^ 2) ^ 2 + 70 * g ^ 2 + 1369) =
      g ^ 6 * (h + 6) * (h - 10) * (h + 2) * ((h - 6) * (h + 10) * (h - 2)) +
        37 * Q0 * (1 - d) := by
    linear_combination Q0 * R1
  have hAW : aeval W (A K) = (W ^ 2 + 38 * W + 1369) * (W ^ 2 - 26 * W + 1369) *
      (W ^ 2 + 70 * W + 1369) := by
    simp [A, Aq, map_ofNat, sub_eq_add_neg]
  have hA (x : V) (hx : δ x = x) : aeval W (A K) x = 0 := by
    have e := congrArg (fun y : commAlg G H δ ↦ (y : Module.End K V) x) IA
    change (((G ^ 2) ^ 2 + 38 * G ^ 2 + 1369) * ((G ^ 2) ^ 2 - 26 * G ^ 2 + 1369) *
      ((G ^ 2) ^ 2 + 70 * G ^ 2 + 1369) : Module.End K V) x =
      (G ^ 6 * (H + 6) * (H - 10) * (H + 2) * ((H - 6) * (H + 10) * (H - 2)) +
        37 * (Q0 : Module.End K V) * (1 - δ) : Module.End K V) x at e
    rw [hAW, e, LinearMap.add_apply, mul_apply_eq_comp, hplus x hx, map_zero, zero_add,
      mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hx, sub_self, map_zero]
  -- B(W) vanishes on δ = −1.
  have IB : (g ^ 2 - 37) * ((g ^ 2) ^ 2 - 10 * g ^ 2 + 1369) =
      g ^ 3 * (h * (h ^ 2 + 64)) -
        37 * ((g ^ 2 - 37) ^ 2 + (g ^ 2 - 37) * (g ^ 2 + 37 * d) + (g ^ 2 + 37 * d) ^ 2 +
          64 * g ^ 2) * (1 + d) := by
    linear_combination (g ^ 4 + g ^ 3 * h + g ^ 2 * h ^ 2 + 74 * g ^ 2 * d + 64 * g ^ 2 +
      37 * g * h * d + 1369 * d ^ 2) * R1
  have hBW : aeval W (B K) = (W - 37) * (W ^ 2 - 10 * W + 1369) := by
    simp [B, map_ofNat]
  have hB (x : V) (hx : δ x = -x) : aeval W (B K) x = 0 := by
    have e := congrArg (fun y : commAlg G H δ ↦ (y : Module.End K V) x) IB
    change ((G ^ 2 - 37) * ((G ^ 2) ^ 2 - 10 * G ^ 2 + 1369) : Module.End K V) x =
      (G ^ 3 * (H * (H ^ 2 + 64)) -
        37 * ((G ^ 2 - 37) ^ 2 + (G ^ 2 - 37) * (G ^ 2 + 37 * δ) + (G ^ 2 + 37 * δ) ^ 2 +
          64 * G ^ 2) * (1 + δ) : Module.End K V) x at e
    rw [hBW, e, LinearMap.sub_apply, mul_apply_eq_comp, hminus x hx, map_zero,
      mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hx, add_neg_cancel,
      map_zero, sub_zero]
  -- The separating polynomial.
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

private theorem equivariant_power {K V Γ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group Γ] (F : Module.End K V) (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ)
    (heq : ∀ g, F * ρ g = ρ (σ g) * F) (n : ℕ) (g : Γ) :
    F ^ n * ρ g = ρ (σ^[n] g) * F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, heq, mul_assoc, Function.iterate_succ_apply']

/-- **Centrality of the diamond in a Frobenius-equivariant faithful action** at 37. -/
theorem commute_of_frobenius_equivariant {K V Γ : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Group Γ] [Finite Γ]
    (G H δ : Module.End K V) (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ) (δ₀ : Γ)
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 37 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → ((H - 6) * (H + 10) * (H - 2) : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → (H * (H ^ 2 + 64) : Module.End K V) x = 0)
    (hδ : ρ δ₀ = δ) (g : Γ) : Commute g δ₀ := by
  let e : Equiv.Perm Γ := σ.toEquiv
  have hm : 0 < orderOf e := orderOf_pos e
  have hper : σ^[orderOf e] g = g := by
    have hp := congrArg (fun t : Equiv.Perm Γ ↦ t g) (pow_orderOf_eq_one e)
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at hp
    exact hp
  have hc : Commute (ρ g) (G ^ orderOf e) := by
    have h := equivariant_power G ρ σ heq (orderOf e) g
    rw [hper] at h
    exact h.symm
  have hcd := commute_delta_of_commute_frobenius_pow G H δ (ρ g) hGH hGδ hHδ hq hδ2 hplus hminus
    hm hc
  rw [← hδ] at hcd
  apply hfaith
  rw [map_mul, map_mul]
  exact hcd.eq

end Paper60.Row72Hecke.Normality

#print axioms Paper60.Row72Hecke.Normality.isCoprime_A_S
#print axioms Paper60.Row72Hecke.Normality.commute_delta_of_commute_frobenius_pow
#print axioms Paper60.Row72Hecke.Normality.commute_of_frobenius_equivariant
