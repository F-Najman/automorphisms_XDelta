import Paper60.FullScanWork.SmallEnt

/-! # Stage `SmallFactors`: the four small-prime growth suprema

For `p ∈ {2,3,5,7}` and `1 ≤ e ≤ 59`,
`θ(p,e) < 3.786, 2.491, 1.454, 1.146` respectively.

Method (all inequalities exact, no floating point):
* `log p ≤ lgHi / 2^128` via `logHiOK` (`(1 + lgHi/(2^128·2^64))^(2^64) ≥ p`, i.e. `1+t ≤ eˣᵗ`),
* `√8` (for `p = 2`) resp. `√p` enclosed in `[sqLo, sqHi] / 2^128` via `sqrtOK` (squares),
* `lam p e = max (u + r·v)` over `lamPairs` (`DefsSpec`), and every pair is dominated
  coordinatewise by one of 2 (odd `p`) or 3 (`p = 2`) fixed pairs `fastPairs` (`dom`, from
  the antitonicity of `localSumF` in the cutoff), so `κ(p,e) ≤ divHi(fastHi, ψ) / 2^128`,
* `θ(p,e) ≤ thHi / 2^128` (`thHi_sound`), and finally the integer check
  `thHi · 1000 < bnd p · 2^128`.

The kernel evaluates the Boolean certificates (`decide +kernel`), sharded by prime and
exponent range (whole module ≈ 1 min).  The worst slacks are ≈ 8.5e-4, 7.5e-4, 7.0e-4,
2.7e-4 (at `e = 6, 3, 2, 1`); the bounds are attained up to these slacks. -/

namespace Paper60.FullScanWork.SmallFactors

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.FixedPoint Paper60.FullScanWork.CheckerS
open Paper60.FullScanWork.SmallEnt

/-- Numerators of the frozen suprema (denominator `1000`). -/
def bnd (p : ℕ) : ℕ := if p = 2 then 3786 else if p = 3 then 2491 else if p = 5 then 1454 else 1146

/-- The enclosures of `log p` (upper) and of the root `√8` / `√p` are valid. -/
def encOK (p lgHi sqLo sqHi : ℕ) : Bool :=
  logHiOK p lgHi && sqrtOK (if p = 2 then 8 else p) sqLo sqHi

/-! ## Dominating local types

Only upper bounds of `lam` are needed.  `localSumF` is antitone in the cutoff `s`, so
* for odd `p` every non-quadratic type `(a, false)` is dominated by `(0, false)` and the only
  quadratic type is `(1, true)`;
* for `p = 2` every type `(u, k)` with `k ≥ 1` is dominated by `(0, 1)` (one of the two twists at
  conductor eight has cutoff `0`), and `k = 0` forces `u ∈ {0, 1}`.
This replaces the `≈ e` (resp. `≈ 2e`) pairs of `lamPairs` by `2` (resp. `3`) pairs. -/

theorem sumTo_mono {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    show sumTo n f + f n ≤ sumTo n g + g n
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem localSumF_anti (p e δ t : ℕ) {s s' : ℕ} (h : s ≤ s') :
    localSumF p e δ t s' ≤ localSumF p e δ t s := by
  unfold localSumF
  apply sumTo_mono; intro i _
  apply sumTo_mono; intro j _
  by_cases h1 : δ + 2 * i + j ≤ e ∧ s' ≤ i + j
  · rw [if_pos h1, if_pos ⟨h1.1, le_trans h h1.2⟩]
  · rw [if_neg h1]; exact Nat.zero_le _

theorem unramF_anti (p e : ℕ) {s s' : ℕ} (h : s ≤ s') : unramF p e s' ≤ unramF p e s := by
  unfold unramF
  exact max_le_max (localSumF_anti _ _ _ _ h) (localSumF_anti _ _ _ _ h)

/-- Dominating pairs `(u, v)` (meaning `u + r·v`). -/
def fastPairs (p e : ℕ) : List (ℕ × ℕ) :=
  if p = 2 then [(twoAF e 0 0, twoCF e 0 0), (twoAF e 1 0, twoCF e 1 0), (twoAF e 0 1, twoCF e 0 1)]
  else [(unramF p e 0, localSumF p e 1 2 1), (unramF p e 1, localSumF p e 1 2 0)]

theorem twoAF_le {e u k : ℕ} (hk : 1 ≤ k) : twoAF e u k ≤ twoAF e 0 1 := by
  have hc : ∀ v, condTwoF v k = k + 2 := fun v => by
    unfold condTwoF; rw [if_neg (by omega)]
  unfold twoAF
  rw [hc, hc]
  have h1 : condTwoF 0 1 = 3 := rfl
  have h2 : condTwoF ((0 + 1) % 2) 1 = 3 := rfl
  rw [h1, h2]
  apply Nat.add_le_add (unramF_anti _ _ (by omega))
  split_ifs
  · exact Nat.mul_le_mul_left _ (localSumF_anti _ _ _ _ (by omega))
  · exact le_refl _

theorem twoCF_le (e u k : ℕ) : twoCF e u k ≤ twoCF e 0 1 := by
  unfold twoCF
  split_ifs
  · have h0 : twistEightF 0 1 0 = 0 := rfl
    rw [h0]
    refine le_trans ?_ (le_max_left _ _)
    exact max_le (localSumF_anti _ _ _ _ (Nat.zero_le _)) (localSumF_anti _ _ _ _ (Nat.zero_le _))
  · exact le_refl _

theorem dom (p e : ℕ) : ∀ x ∈ lamPairs p e, ∃ y ∈ fastPairs p e, x.1 ≤ y.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  by_cases hp : p = 2
  · subst hp
    simp only [lamPairs, twoPairs, ↓reduceIte, List.mem_map] at hx
    obtain ⟨⟨u, k⟩, ht, rfl⟩ := hx
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hu1 : u ≤ 1 := by
        unfold twoTypesF at ht
        simp only [List.mem_append, List.mem_flatMap] at ht
        rcases ht with (h | h) | ⟨i, _, h⟩
        · simp only [List.mem_singleton, Prod.mk.injEq] at h; omega
        · split_ifs at h
          · simp only [List.mem_singleton, Prod.mk.injEq] at h; omega
          · simp at h
        · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h; omega
      have hu : u = 0 ∨ u = 1 := by omega
      rcases hu with rfl | rfl
      · exact ⟨_, by simp [fastPairs], le_refl _, le_refl _⟩
      · exact ⟨_, by simp [fastPairs], le_refl _, le_refl _⟩
    · exact ⟨(twoAF e 0 1, twoCF e 0 1), by simp [fastPairs], twoAF_le hk, twoCF_le e u k⟩
  · simp only [lamPairs, oddPairs, hp, ↓reduceIte, List.mem_map] at hx
    obtain ⟨⟨a, q⟩, ht, rfl⟩ := hx
    cases q with
    | false =>
      refine ⟨(unramF p e 0, localSumF p e 1 2 1), by simp [fastPairs, hp],
        unramF_anti p e (Nat.zero_le a), ?_⟩
      show localSumF p e 1 2 (max a 1) ≤ localSumF p e 1 2 1
      exact localSumF_anti p e 1 2 (le_max_right a 1)
    | true =>
      have ha : a = 1 := by
        simp only [oddTypesF, List.mem_append, List.mem_singleton, List.mem_map,
          Prod.mk.injEq] at ht
        rcases ht with ((h | h) | h) | ⟨i, _, h⟩
        · simp at h
        · split_ifs at h
          · simp only [List.mem_singleton, Prod.mk.injEq] at h; exact h.1
          · simp at h
        · split_ifs at h
          · simp at h
          · simp at h
        · simp at h
      subst ha
      exact ⟨_, by simp [fastPairs, hp], le_refl _, le_refl _⟩

/-- Fixed-point upper bound for the maximum over the dominating pairs. -/
def fastHi (p e rhi : ℕ) : ℕ := (fastPairs p e).foldl (fun m uv => max m (uv.1 * S + uv.2 * rhi)) 0

theorem lam_le_fastHi {p e rhi : ℕ} (hr : rootOf p ≤ (rhi : ℝ) / S) :
    lam p e ≤ (fastHi p e rhi : ℝ) / S := by
  have hS := S_pos
  have hlam : lam p e = (((lamPairs p e).map fun uv => (uv.1 : ℝ) + rootOf p * uv.2).foldr max 0) := by
    by_cases h2 : p = 2
    · subst h2; rw [DefsSpec.lam_two_eq]; simp [rootOf]
    · rw [DefsSpec.lam_odd_eq p e h2]; simp [rootOf, h2]
  have hr0 : 0 ≤ rootOf p := Real.sqrt_nonneg _
  rw [hlam]
  apply CMScanWork.DyadicValues.foldr_max_le _ _ (by positivity)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  obtain ⟨y, hy, h1, h2⟩ := dom p e x hx
  have hf := (foldl_max_ge (fun uv : ℕ × ℕ => uv.1 * S + uv.2 * rhi) (fastPairs p e) 0).2 y hy
  have hf' : ((y.1 * S + y.2 * rhi : ℕ) : ℝ) / S ≤ (fastHi p e rhi : ℝ) / S := by
    apply div_le_div_of_nonneg_right _ hS.le; exact_mod_cast hf
  refine le_trans ?_ hf'
  push_cast
  rw [add_div, mul_div_assoc, mul_div_assoc, div_self hS.ne', mul_one]
  have e1 : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast h1
  have e2 : (x.2 : ℝ) ≤ y.2 := by exact_mod_cast h2
  have e3 : rootOf p * x.2 ≤ rootOf p * y.2 := mul_le_mul_of_nonneg_left e2 hr0
  have e4 : rootOf p * y.2 ≤ (rhi : ℝ) / S * y.2 := mul_le_mul_of_nonneg_right hr (by positivity)
  have e5 : (rhi : ℝ) / S * y.2 = y.2 * ((rhi : ℝ) / S) := mul_comm _ _
  linarith

theorem kappa_le_fast {p e rhi : ℕ} (hp : 0 < p) (hr : rootOf p ≤ (rhi : ℝ) / S) :
    kappa p e ≤ (divHi (fastHi p e rhi) (psiF p e) : ℝ) / S := by
  unfold kappa
  have hc : (((p ^ e + p ^ (e - 1) : ℕ)) : ℝ) = (psiF p e : ℝ) := rfl
  rw [hc]
  exact le_divHi_S (Analytic.psiF_pos hp e) (lam_le_fastHi hr)

/-- The fixed-point upper bound of `θ(p,e)` is below `bnd p / 1000` for `e ∈ [a, a+n)`. -/
def rangeOK (p lgHi sqHi a n : ℕ) : Bool :=
  (List.range' a n).all fun e =>
    thHi (divHi (fastHi p e sqHi) (psiF p e)) lgHi e * 1000 < bnd p * S

theorem rangeOK_sound {p lgHi sqLo sqHi a n : ℕ} (hp : 0 < p)
    (hE : encOK p lgHi sqLo sqHi = true) (h : rangeOK p lgHi sqHi a n = true)
    {e : ℕ} (hae : a ≤ e) (hen : e < a + n) : theta p e < (bnd p : ℝ) / 1000 := by
  unfold encOK at hE
  simp only [Bool.and_eq_true] at hE
  obtain ⟨hlg, hsq⟩ := hE
  have hr : Enc (rootOf p) sqLo sqHi := sqrtOK_sound hsq
  have hl : Real.log p ≤ (lgHi : ℝ) / S := logHiOK_sound hp hlg
  have ht := thHi_sound (kappa_le_fast (e := e) hp hr.2) hl
  unfold rangeOK at h
  have hc := List.all_eq_true.mp h e (List.mem_range'_1.mpr ⟨hae, hen⟩)
  simp only [decide_eq_true_eq] at hc
  refine lt_of_le_of_lt ht ?_
  rw [div_lt_div_iff₀ S_pos (by norm_num)]
  exact_mod_cast hc

/-! ## Certificates (generated by `SmallFactorsGen.lean`, checked here by the kernel) -/

def lg2 : ℕ := 235865763225513295318535763481565787823
def sl2 : ℕ := 962463876672018046180135089910500227708
def sh2 : ℕ := 962463876672018046180135089910500227709
def lg3 : ℕ := 373838389916413668784085805377882127541
def sl3 : ℕ := 589386348426860482768174911371534154633
def sh3 : ℕ := 589386348426860482768174911371534154634
def lg5 : ℕ := 547663342255369773847985960656704188916
def sl5 : ℕ := 760894503979744209794847347199792877672
def sh5 : ℕ := 760894503979744209794847347199792877673
def lg7 : ℕ := 662158911336018180221907420124020465734
def sl7 : ℕ := 900302518413235012075259862738701787349
def sh7 : ℕ := 900302518413235012075259862738701787350

theorem enc2 : encOK 2 lg2 sl2 sh2 = true := by decide +kernel
theorem enc3 : encOK 3 lg3 sl3 sh3 = true := by decide +kernel
theorem enc5 : encOK 5 lg5 sl5 sh5 = true := by decide +kernel
theorem enc7 : encOK 7 lg7 sl7 sh7 = true := by decide +kernel

/-! Exponent shards `[1,31)` and `[31,60)` per prime. -/

set_option maxHeartbeats 4000000 in
theorem r7a : rangeOK 7 lg7 sh7 1 30 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem r7b : rangeOK 7 lg7 sh7 31 29 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem r5a : rangeOK 5 lg5 sh5 1 30 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem r5b : rangeOK 5 lg5 sh5 31 29 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem r3a : rangeOK 3 lg3 sh3 1 30 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem r3b : rangeOK 3 lg3 sh3 31 29 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem r2a : rangeOK 2 lg2 sh2 1 30 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem r2b : rangeOK 2 lg2 sh2 31 29 = true := by decide +kernel

/-- Combine the two exponent shards of one prime. -/
theorem shards_sound {p lgHi sqLo sqHi : ℕ} (hp : 0 < p) (hE : encOK p lgHi sqLo sqHi = true)
    (ha : rangeOK p lgHi sqHi 1 30 = true) (hb : rangeOK p lgHi sqHi 31 29 = true)
    {e : ℕ} (he1 : 1 ≤ e) (he : e < 60) : theta p e < (bnd p : ℝ) / 1000 := by
  rcases Nat.lt_or_ge e 31 with h | h
  · exact rangeOK_sound hp hE ha he1 h
  · exact rangeOK_sound hp hE hb h (by omega)

theorem result : Paper60.FullScanSpec.Goal.SmallFactors := by
  intro p e hp hp11 he1 he
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | omega | (exfalso; norm_num at hp)
  rcases hcases with rfl | rfl | rfl | rfl
  · have := shards_sound (by norm_num) enc2 r2a r2b he1 he
    convert this using 1; norm_num [bnd]
  · have := shards_sound (by norm_num) enc3 r3a r3b he1 he
    convert this using 1; norm_num [bnd]
  · have := shards_sound (by norm_num) enc5 r5a r5b he1 he
    convert this using 1; norm_num [bnd]
  · have := shards_sound (by norm_num) enc7 r7a r7b he1 he
    convert this using 1; norm_num [bnd]

end Paper60.FullScanWork.SmallFactors
