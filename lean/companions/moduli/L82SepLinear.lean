import Paper60.OpusFour.Separation

/-! # Separation with integer eigenvalues on both diamond eigenspaces (Worker 2)

Untwisted case `E = 1` (`p ∈ Δ`): `G² − HG + p = 0`, `ε² = 1`, `∏_{c ∈ cs} (H − c) = 0` on `ε = 1`
and `∏_{e ∈ es} (H − e) = 0` on `ε = −1`. With `W = G²`:

* on `ε = 1`: `∏_c quadW(c)(W) = 0`, on `ε = −1`: `∏_e quadW(e)(W) = 0` (`Separation.plus_annihilator`,
  the second applied to `−ε`), where `quadW(c) = X² − (c² − 2p)X + p²`;
* `Sq(e, k)(Y) = Y² − v_k Y + (p²)^k` with `v_k` the Lucas sequence of `X² − (e² − 2p)X + p²`
  satisfies `quadW(e) ∣ Sq(e, k)(X^k)` (`quad_dvd`);
* a root `t` of `quadW(c)` and a root `s` of `quadW(e)` with `t^k = s^k` would make
  `p² y² − a b y + (a² + b² − 4p²)` (`a = c² − 2p`, `b = e² − 2p`) have an algebraic integer root;
  modulo `p ∤ ce` this is excluded once it has no integer root (`hint`, a finite check).

Hence every `u` commuting with `G^k` (`k > 0`) commutes with `ε` (`commute_of_linear_both`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82.SepLinear

open Polynomial Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality
open Paper60.OpusFour.Separation

/-- `Sq(e, k)(Y) = Y² − v_k Y + (p²)^k`. -/
noncomputable def Sq (K : Type*) [Field K] (p : ℕ) (e : ℤ) (n : ℕ) : K[X] :=
  X ^ 2 - C (lucas (e ^ 2 - 2 * p) ((p : ℤ) ^ 2) n : K) * X + C ((((p : ℤ) ^ 2 : ℤ) : K) ^ n)

theorem quadW_dvd_Sq (K : Type*) [Field K] (p : ℕ) (e : ℤ) (n : ℕ) :
    quadW K p e ∣ (Sq K p e n).comp (X ^ n) := by
  have h := quad_dvd K (e ^ 2 - 2 * p) ((p : ℤ) ^ 2) n
  have h1 : quadW K p e = X ^ 2 - C (((e ^ 2 - 2 * p : ℤ)) : K) * X + C ((((p : ℤ) ^ 2 : ℤ)) : K) := by
    simp [quadW]
  rw [h1]
  convert h using 1
  simp only [Sq, sub_comp, add_comp, mul_comp, X_comp, C_comp, pow_comp]
  rw [← pow_mul, mul_comm n 2]

theorem isCoprime_quadW_Sq (K : Type*) [Field K] [CharZero K] (p : ℕ) [hp : Fact p.Prime]
    (c e : ℤ) (hc : ¬ (p : ℤ) ∣ c) (he : ¬ (p : ℤ) ∣ e)
    (hint : ∀ y : ℤ, (p : ℤ) ^ 2 * y ^ 2 - ((c ^ 2 - 2 * p) * (e ^ 2 - 2 * p)) * y +
      ((c ^ 2 - 2 * p) ^ 2 + (e ^ 2 - 2 * p) ^ 2 - 4 * (p : ℤ) ^ 2) ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    IsCoprime (quadW K p c) ((Sq K p e n).comp (X ^ n)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = c ^ 2 - 2 * p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = e ^ 2 - 2 * p := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = (p : ℤ) ^ 2 := ⟨_, rfl⟩
  have hpP : (p : ℤ) ∣ P := ⟨p, by rw [hP]; ring⟩
  have hpa : ¬ (p : ℤ) ∣ a := fun h ↦ hc ((Int.Prime.dvd_mul' hp.out (by
    have h2 := dvd_add h (dvd_mul_left (p : ℤ) 2)
    rw [ha] at h2
    convert h2 using 1
    ring)).elim id id)
  have hpb : ¬ (p : ℤ) ∣ b := fun h ↦ he ((Int.Prime.dvd_mul' hp.out (by
    have h2 := dvd_add h (dvd_mul_left (p : ℤ) 2)
    rw [hb] at h2
    convert h2 using 1
    ring)).elim id id)
  have hpab : ¬ (p : ℤ) ∣ a * b := fun h ↦
    (Int.Prime.dvd_mul' hp.out h).elim hpa hpb
  have hP0 : P ≠ 0 := by rw [hP]; exact pow_ne_zero 2 (by exact_mod_cast hp.out.ne_zero)
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (quadW K p c) = 0
  · right
    have ht' : t ^ 2 - (a : L) * t + (P : L) = 0 := by
      simp only [quadW, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_intCast,
        map_natCast] at ht
      rw [ha, hP]; push_cast at ht ⊢; linear_combination ht
    obtain ⟨s, hs0⟩ := IsAlgClosed.exists_root (X ^ 2 - C (b : L) * X + C (P : L) : L[X]) (by
      rw [show (X ^ 2 - C (b : L) * X + C (P : L) : L[X]).degree = 2 by compute_degree!]
      decide)
    have hs : s ^ 2 - (b : L) * s + (P : L) = 0 := by simpa using hs0
    have hl := lucas_eq b P s ((b : L) - s) (by ring) (by linear_combination -hs) n
    have hS : aeval t ((Sq K p e n).comp (X ^ n)) =
        (t ^ n - s ^ n) * (t ^ n - ((b : L) - s) ^ n) := by
      rw [aeval_comp, aeval_X_pow]
      simp only [Sq, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_intCast]
      rw [← hb, ← hP, hl, show (P : L) = s * ((b : L) - s) by linear_combination hs, mul_pow]
      ring
    rw [hS]
    have hy : ∀ y : L, IsIntegral ℤ y → (P : L) * y ^ 2 + (-(a * b) : ℤ) * y +
        ((a ^ 2 + b ^ 2 - 4 * P : ℤ) : L) = 0 → False := fun y hy h ↦
      not_isIntegral_root_mod p P (-(a * b)) (a ^ 2 + b ^ 2 - 4 * P) hpP
        (fun h' ↦ hpab (by simpa using h')) (fun y' h'' ↦ hint (-y') (by
          rw [ha, hb, hP] at h''; linear_combination h''))
        hy h
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ not_pow_eq_pow P a b hP0 hy hn ht' hs h)
      (sub_ne_zero.mpr fun h ↦ not_pow_eq_pow P a b hP0 hy hn ht' (by linear_combination hs) h)
  · left
    exact ht

theorem isCoprime_prod (K : Type*) [Field K] [CharZero K] (p : ℕ) [Fact p.Prime]
    (cs es : List ℤ) (hc : ∀ c ∈ cs, ¬ (p : ℤ) ∣ c) (he : ∀ e ∈ es, ¬ (p : ℤ) ∣ e)
    (hint : ∀ c ∈ cs, ∀ e ∈ es, ∀ y : ℤ, (p : ℤ) ^ 2 * y ^ 2 -
      ((c ^ 2 - 2 * p) * (e ^ 2 - 2 * p)) * y +
      ((c ^ 2 - 2 * p) ^ 2 + (e ^ 2 - 2 * p) ^ 2 - 4 * (p : ℤ) ^ 2) ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    IsCoprime (cs.map (quadW K p)).prod (es.map fun e ↦ (Sq K p e n).comp (X ^ n)).prod := by
  induction cs with
  | nil => exact isCoprime_one_left
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons]
    refine IsCoprime.mul_left ?_ (ih (fun c' h ↦ hc c' (List.mem_cons_of_mem _ h))
      (fun c' h ↦ hint c' (List.mem_cons_of_mem _ h)))
    clear ih
    induction es with
    | nil => exact isCoprime_one_right
    | cons e es ih =>
      rw [List.map_cons, List.prod_cons]
      exact IsCoprime.mul_right
        (isCoprime_quadW_Sq K p c e (hc c (by simp)) (he e (by simp))
          (hint c (by simp) e (by simp)) hn)
        (ih (fun e' h ↦ he e' (List.mem_cons_of_mem _ h))
          (fun c' hc' e' he' ↦ hint c' hc' e' (List.mem_cons_of_mem _ he')))

theorem prod_dvd (K : Type*) [Field K] (p : ℕ) (es : List ℤ) (n : ℕ) :
    (es.map (quadW K p)).prod ∣ (es.map fun e ↦ (Sq K p e n).comp (X ^ n)).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact mul_dvd_mul (quadW_dvd_Sq K p e n) ih

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **Separation with integer eigenvalues on both sides (untwisted).** -/
theorem commute_of_linear_both (p : ℕ) [Fact p.Prime] (cs es : List ℤ)
    (hc : ∀ c ∈ cs, ¬ (p : ℤ) ∣ c) (he : ∀ e ∈ es, ¬ (p : ℤ) ∣ e)
    (hint : ∀ c ∈ cs, ∀ e ∈ es, ∀ y : ℤ, (p : ℤ) ^ 2 * y ^ 2 -
      ((c ^ 2 - 2 * p) * (e ^ 2 - 2 * p)) * y +
      ((c ^ 2 - 2 * p) ^ 2 + (e ^ 2 - 2 * p) ^ 2 - 4 * (p : ℤ) ^ 2) ≠ 0)
    (G H ε u : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + (p : Module.End K V) = 0) (hε : ε ^ 2 = 1)
    (hplus : ∀ x, ε x = x → (cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod x = 0)
    (hminus : ∀ x, ε x = -x → (es.map fun e : ℤ ↦ H - (e : Module.End K V)).prod x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  have hq' : G ^ 2 - H * G + (p : Module.End K V) * 1 = 0 := by rw [mul_one]; exact hq
  set W : Module.End K V := G ^ 2 with hW
  have hWε : Commute W ε := hGε.pow_left 2
  have hA (x : V) (hx : ε x = x) : aeval W (cs.map (quadW K p)).prod x = 0 :=
    plus_annihilator p cs G H ε 1 hGH hGε hHε (Or.inl rfl) hq' hplus x hx
  have hB (x : V) (hx : ε x = -x) : aeval W (es.map (quadW K p)).prod x = 0 := by
    refine plus_annihilator p es G H (-ε) 1 hGH hGε.neg_right hHε.neg_right (Or.inl rfl) hq'
      (fun y hy ↦ hminus y ?_) x ?_
    · rw [LinearMap.neg_apply] at hy; exact neg_eq_iff_eq_neg.mp hy
    · rw [LinearMap.neg_apply, hx, neg_neg]
  obtain ⟨α, β, hab⟩ := isCoprime_prod K p cs es hc he hint hk
  let P : Module.End K V := aeval W (es.map fun e ↦ (Sq K p e k).comp (X ^ k)).prod
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ := prod_dvd K p es k
    change aeval W (es.map fun e ↦ (Sq K p e k).comp (X ^ k)).prod x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp, hB x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul (aeval W) α, map_mul (aeval W) β, map_one, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, hA x hx, map_zero, zero_add, one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ k) (es.map fun e ↦ Sq K p e k).prod := by
      change aeval W (es.map fun e ↦ (Sq K p e k).comp (X ^ k)).prod = _
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ ↦ ?_
      simp only [Function.comp_apply, aeval_comp, aeval_X_pow]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

end Paper60.Lemma82.SepLinear

#print axioms Paper60.Lemma82.SepLinear.isCoprime_quadW_Sq
#print axioms Paper60.Lemma82.SepLinear.commute_of_linear_both
