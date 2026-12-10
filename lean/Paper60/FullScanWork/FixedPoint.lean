import Paper60.FullScanWork.Analytic
import Paper60.FullScanWork.Checker

/-! # Soundness of the fixed-point arithmetic and of the table checks

* `Enc v lo hi` : `lo/S ≤ v ≤ hi/S`;
* soundness of `mulLo`, `mulHi`, `divHi`;
* `entOK d = true → EntSem d` : rational enclosures of `log q` (via `1 + t ≤ exp t`),
  `√q`, `κ(q,e)` (via `lam_odd_eq` and `OddOne`), the tail constants;
* `chainOK T = true → TabOK T` : primality and gap-freeness;
* soundness of the node operations `child`, `gLo`, `gHi`, `crude`, `tailB`. -/

namespace Paper60.FullScanWork.FixedPoint

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.Analytic Real

theorem S_pos : (0:ℝ) < (S:ℝ) := by unfold S; positivity
theorem S_pos_nat : 0 < S := by unfold S; positivity

def Enc (v : ℝ) (lo hi : ℕ) : Prop := (lo:ℝ) / S ≤ v ∧ v ≤ (hi:ℝ) / S

/-! ### Rounding -/

theorem natDiv_le (a d : ℕ) : ((a / d : ℕ) : ℝ) ≤ (a:ℝ) / d := Nat.cast_div_le

theorem le_ceilDiv (a d : ℕ) (hd : 0 < d) : (a:ℝ) / d ≤ (((a + (d - 1)) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have h1 := Nat.div_add_mod (a + (d - 1)) d
  have h2 := Nat.mod_lt (a + (d - 1)) hd
  have : a ≤ (a + (d - 1)) / d * d := by
    have := Nat.mul_comm d ((a + (d - 1)) / d)
    omega
  exact_mod_cast this

theorem le_divHi (a d : ℕ) (hd : 0 < d) : (a:ℝ) / d ≤ (divHi a d : ℝ) := le_ceilDiv a d hd

theorem mulLo_le {a b : ℕ} {x y : ℝ} (ha : (a:ℝ) / S ≤ x) (hb : (b:ℝ) / S ≤ y) :
    (mulLo a b : ℝ) / S ≤ x * y := by
  have hS := S_pos
  have h1 : (mulLo a b : ℝ) ≤ (a * b : ℝ) / S := by
    unfold mulLo; exact_mod_cast natDiv_le (a * b) S
  have h2 : (a:ℝ) / S * ((b:ℝ) / S) ≤ x * y :=
    mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha)
  calc (mulLo a b : ℝ) / S ≤ (a * b : ℝ) / S / S := div_le_div_of_nonneg_right h1 hS.le
    _ = (a:ℝ) / S * ((b:ℝ) / S) := by ring
    _ ≤ x * y := h2

theorem le_mulHi {a b : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x ≤ (a:ℝ) / S)
    (hb : y ≤ (b:ℝ) / S) : x * y ≤ (mulHi a b : ℝ) / S := by
  have hS := S_pos
  have h1 : (a * b : ℝ) / S ≤ (mulHi a b : ℝ) := by
    unfold mulHi; exact_mod_cast le_ceilDiv (a * b) S S_pos_nat
  calc x * y ≤ (a:ℝ) / S * ((b:ℝ) / S) := mul_le_mul ha hb hy (le_trans hx ha)
    _ = (a * b : ℝ) / S / S := by ring
    _ ≤ (mulHi a b : ℝ) / S := div_le_div_of_nonneg_right h1 hS.le

/-- Dividing an upper bound by a positive natural number. -/
theorem le_divHi_S {a d : ℕ} {x : ℝ} (hd : 0 < d) (ha : x ≤ (a:ℝ) / S) :
    x / d ≤ (divHi a d : ℝ) / S := by
  have hS := S_pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  calc x / d ≤ (a:ℝ) / S / d := div_le_div_of_nonneg_right ha hd'.le
    _ = (a:ℝ) / d / S := by ring
    _ ≤ (divHi a d : ℝ) / S := div_le_div_of_nonneg_right (le_divHi a d hd) hS.le

theorem natDiv_S_le {a d : ℕ} {x : ℝ} (ha : (a:ℝ) / S ≤ x) :
    ((a / d : ℕ) : ℝ) / S ≤ x / d := by
  have hS := S_pos
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.div_zero, Nat.cast_zero, zero_div, div_zero, le_refl]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  calc ((a / d : ℕ) : ℝ) / S ≤ (a:ℝ) / d / S := div_le_div_of_nonneg_right (natDiv_le a d) hS.le
    _ = (a:ℝ) / S / d := by ring
    _ ≤ x / d := div_le_div_of_nonneg_right ha hd'.le

/-! ### `24/π` -/

theorem cLo_le : (cLo : ℝ) / S ≤ cG := by
  have hpi := Real.pi_lt_d20
  have hp0 := Real.pi_pos
  unfold cLo cG
  have h1 : ((24 * 10 ^ 20 * S / 314159265358979323847 : ℕ) : ℝ) ≤
      (24 * 10 ^ 20 * S : ℝ) / 314159265358979323847 := by exact_mod_cast natDiv_le _ _
  have hS := S_pos
  rw [div_le_div_iff₀ hS hp0]
  have h2 : (24 * 10 ^ 20 * S : ℝ) / 314159265358979323847 * π ≤ 24 * S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    norm_num at hpi
    nlinarith
  nlinarith

theorem le_cHi : cG ≤ (cHi : ℝ) / S := by
  have hpi := Real.pi_gt_d20
  have hp0 := Real.pi_pos
  unfold cHi cG
  have h1 := le_divHi (24 * 10 ^ 20 * S) 314159265358979323846 (by norm_num)
  have hS := S_pos
  rw [div_le_div_iff₀ hp0 hS]
  have h2 : 24 * (S:ℝ) ≤ (24 * 10 ^ 20 * S : ℝ) / 314159265358979323846 * π := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    norm_num at hpi
    nlinarith
  push_cast at h1
  nlinarith

/-! ### Logarithms via `1 + t ≤ exp t` -/

theorem sqIter_le : ∀ (k z : ℕ) (w : ℝ), 0 ≤ w → (z:ℝ) ≤ S * w →
    (sqIter k z : ℝ) ≤ S * w ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => intro z w _ h; simpa [sqIter] using h
  | succ k ih =>
    intro z w hw h
    have hS := S_pos
    simp only [sqIter]
    have h1 : ((z * z / S : ℕ) : ℝ) ≤ S * w ^ 2 := by
      calc ((z * z / S : ℕ) : ℝ) ≤ (z * z : ℝ) / S := by exact_mod_cast natDiv_le (z*z) S
        _ ≤ (S * w) * (S * w) / S := by
          apply div_le_div_of_nonneg_right _ hS.le
          exact mul_le_mul h h (Nat.cast_nonneg _) (by positivity)
        _ = S * w ^ 2 := by field_simp
    have := ih _ (w ^ 2) (by positivity) h1
    rw [← pow_mul] at this
    have e : 2 ^ (k+1) = 2 * 2 ^ k := by ring
    rw [e]; exact this

theorem one_sub_pow_le_exp {y N : ℝ} (hN : 0 < N) (hy : y ≤ N) (n : ℕ) (hn : (n:ℝ) = N) :
    (1 - y / N) ^ n ≤ Real.exp (-y) := by
  have h0 : 0 ≤ 1 - y / N := by rw [sub_nonneg, div_le_one hN]; exact hy
  have h1 : 1 - y / N ≤ Real.exp (-y / N) := by
    have := Real.add_one_le_exp (-y / N)
    have e : 1 - y / N = -y / N + 1 := by ring
    rw [e]; exact this
  calc (1 - y / N) ^ n ≤ Real.exp (-y / N) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp (-y) := by rw [← Real.exp_natCast_mul, hn]; congr 1; field_simp

theorem one_add_pow_le_exp {y N : ℝ} (hN : 0 < N) (hy : 0 ≤ y) (n : ℕ) (hn : (n:ℝ) = N) :
    (1 + y / N) ^ n ≤ Real.exp y := by
  have h1 : 1 + y / N ≤ Real.exp (y / N) := by
    have := Real.add_one_le_exp (y / N); linarith
  calc (1 + y / N) ^ n ≤ Real.exp (y / N) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = Real.exp y := by rw [← Real.exp_natCast_mul, hn]; congr 1; field_simp

theorem logLoOK_sound {q lo : ℕ} (hq : 0 < q) (h : logLoOK q lo = true) :
    (lo:ℝ) / S ≤ Real.log q := by
  unfold logLoOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, hle⟩ := h
  have hS := S_pos
  set N : ℕ := 2 ^ logK with hN
  have hNpos : (0:ℝ) < N := by positivity
  set y : ℝ := (lo:ℝ) / S
  have hyN : y ≤ N := by
    rw [div_le_iff₀ hS]
    have : (lo:ℝ) ≤ S * N := by exact_mod_cast hlt.le
    linarith
  have hw0 : 0 ≤ 1 - y / N := by rw [sub_nonneg, div_le_one hNpos]; exact hyN
  have hz : (((S * N - lo) / N : ℕ) : ℝ) ≤ S * (1 - y / N) := by
    calc (((S * N - lo) / N : ℕ) : ℝ) ≤ ((S * N - lo : ℕ) : ℝ) / N := natDiv_le _ _
      _ = (S * N - lo : ℝ) / N := by rw [Nat.cast_sub hlt.le]; push_cast; ring
      _ = S * (1 - y / N) := by rw [show y = (lo:ℝ) / S from rfl]; field_simp
  have h1 := sqIter_le logK _ _ hw0 hz
  have hpow : (2:ℕ) ^ logK = N := rfl
  rw [hpow] at h1
  have h2 := one_sub_pow_le_exp hNpos hyN N rfl
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h3 : (S:ℝ) ≤ q * S * Real.exp (-y) := by
    have : (S:ℝ) ≤ q * (sqIter logK ((S * 2 ^ logK - lo) / 2 ^ logK) : ℝ) := by exact_mod_cast hle
    calc (S:ℝ) ≤ q * (sqIter logK ((S * 2 ^ logK - lo) / 2 ^ logK) : ℝ) := this
      _ ≤ q * (S * (1 - y / N) ^ N) := mul_le_mul_of_nonneg_left h1 hq'.le
      _ ≤ q * (S * Real.exp (-y)) := by gcongr
      _ = q * S * Real.exp (-y) := by ring
  rw [Real.le_log_iff_exp_le hq']
  clear h1 h2 hz hle
  have h4 : (1:ℝ) ≤ q * Real.exp (-y) := by
    have : (S:ℝ) * 1 ≤ S * (q * Real.exp (-y)) := by
      rw [mul_one]; calc (S:ℝ) ≤ q * S * Real.exp (-y) := h3
        _ = S * (q * Real.exp (-y)) := by ring
    exact le_of_mul_le_mul_left this hS
  have he := Real.exp_pos y
  calc Real.exp y = Real.exp y * 1 := (mul_one _).symm
    _ ≤ Real.exp y * (q * Real.exp (-y)) := mul_le_mul_of_nonneg_left h4 he.le
    _ = q := by rw [Real.exp_neg]; field_simp

theorem logHiOK_sound {q hi : ℕ} (hq : 0 < q) (h : logHiOK q hi = true) :
    Real.log q ≤ (hi:ℝ) / S := by
  unfold logHiOK at h
  simp only [decide_eq_true_eq] at h
  have hS := S_pos
  set N : ℕ := 2 ^ logK with hN
  have hNpos : (0:ℝ) < N := by positivity
  set y : ℝ := (hi:ℝ) / S
  have hy0 : 0 ≤ y := by positivity
  have hz : (((S * N + hi) / N : ℕ) : ℝ) ≤ S * (1 + y / N) := by
    calc (((S * N + hi) / N : ℕ) : ℝ) ≤ ((S * N + hi : ℕ) : ℝ) / N := natDiv_le _ _
      _ = S * (1 + y / N) := by rw [show y = (hi:ℝ) / S from rfl]; push_cast; field_simp
  have h1 := sqIter_le logK _ _ (by positivity) hz
  have hpow : (2:ℕ) ^ logK = N := rfl
  rw [hpow] at h1
  have h2 := one_add_pow_le_exp hNpos hy0 N rfl
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h3 : (q:ℝ) * S ≤ S * Real.exp y := by
    have : (q:ℝ) * S ≤ (sqIter logK ((S * 2 ^ logK + hi) / 2 ^ logK) : ℝ) := by exact_mod_cast h
    calc (q:ℝ) * S ≤ (sqIter logK ((S * 2 ^ logK + hi) / 2 ^ logK) : ℝ) := this
      _ ≤ S * (1 + y / N) ^ N := h1
      _ ≤ S * Real.exp y := by gcongr
  rw [Real.log_le_iff_le_exp hq']
  clear h1 h2 hz h
  have : (S:ℝ) * q ≤ S * Real.exp y := by rw [mul_comm]; exact h3
  exact le_of_mul_le_mul_left this hS

theorem sqrtOK_sound {q lo hi : ℕ} (h : sqrtOK q lo hi = true) :
    (lo:ℝ) / S ≤ Real.sqrt q ∧ Real.sqrt q ≤ (hi:ℝ) / S := by
  unfold sqrtOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hS := S_pos
  have h1 : ((lo:ℝ) / S) ^ 2 ≤ q := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : ((lo * lo : ℕ) : ℝ) ≤ ((q * S * S : ℕ) : ℝ) := by exact_mod_cast h.1
    push_cast at this; nlinarith
  have h2 : (q:ℝ) ≤ ((hi:ℝ) / S) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have : ((q * S * S : ℕ) : ℝ) ≤ ((hi * hi : ℕ) : ℝ) := by exact_mod_cast h.2
    push_cast at this; nlinarith
  constructor
  · exact Real.le_sqrt_of_sq_le h1
  · rw [Real.sqrt_le_left (by positivity)]; exact h2

/-! ### Local maxima and `κ` -/

theorem foldl_max_ge {α : Type*} (f : α → ℕ) : ∀ (l : List α) (a : ℕ),
    a ≤ l.foldl (fun m x => max m (f x)) a ∧ ∀ x ∈ l, f x ≤ l.foldl (fun m x => max m (f x)) a := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons y l ih =>
    intro a
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max a (f y))
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩

theorem foldl_max_cases {α : Type*} (f : α → ℕ) : ∀ (l : List α) (a : ℕ),
    l.foldl (fun m x => max m (f x)) a = a ∨ ∃ x ∈ l, l.foldl (fun m x => max m (f x)) a = f x := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons y l ih =>
    intro a
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rcases ih (max a (f y)) with h | ⟨x, hx, h⟩
    · rw [h]
      rcases le_total a (f y) with hay | hay
      · right; left; exact max_eq_right hay
      · left; exact max_eq_left hay
    · right; right; exact ⟨x, hx, h⟩

theorem lam_bounds {q e rlo rhi : ℕ} (hq2 : q ≠ 2) (hr : Enc (Real.sqrt q) rlo rhi) :
    (lamLo q e rlo : ℝ) / S ≤ lam q e ∧ lam q e ≤ (lamHi q e rhi : ℝ) / S := by
  have hS := S_pos
  rw [DefsSpec.lam_odd_eq q e hq2]
  set L := lamPairs q e
  constructor
  · rcases foldl_max_cases (fun uv : ℕ × ℕ => uv.1 * S + uv.2 * rlo) L 0 with h | ⟨x, hx, h⟩
    · unfold lamLo; rw [h]; simp only [Nat.cast_zero, zero_div]
      exact CMScanWork.FiniteTheta.foldr_max_nonneg _
    · unfold lamLo; rw [h]
      refine le_trans ?_ (CMScanWork.DyadicValues.le_foldr_max _ _ (List.mem_map_of_mem hx))
      push_cast
      rw [add_div, mul_div_assoc, mul_div_assoc, div_self hS.ne', mul_one]
      have := mul_le_mul_of_nonneg_left hr.1 (Nat.cast_nonneg (x.2))
      linarith
  · apply CMScanWork.DyadicValues.foldr_max_le _ _ (by positivity)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have h1 := (foldl_max_ge (fun uv : ℕ × ℕ => uv.1 * S + uv.2 * rhi) L 0).2 x hx
    have h2 : ((x.1 * S + x.2 * rhi : ℕ) : ℝ) / S ≤ (lamHi q e rhi : ℝ) / S := by
      apply div_le_div_of_nonneg_right _ hS.le; exact_mod_cast h1
    refine le_trans ?_ h2
    push_cast
    rw [add_div, mul_div_assoc, mul_div_assoc, div_self hS.ne', mul_one]
    have := mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg (x.2))
    linarith

theorem kappaEnc_sound {q e rlo rhi : ℕ} (hq : 0 < q) (hq2 : q ≠ 2)
    (hr : Enc (Real.sqrt q) rlo rhi) :
    Enc (kappa q e) (kappaEnc q e rlo rhi).1 (kappaEnc q e rlo rhi).2 := by
  obtain ⟨h1, h2⟩ := lam_bounds (e := e) hq2 hr
  have hψ : 0 < psiF q e := psiF_pos hq e
  unfold kappa kappaEnc
  have hc : (((q ^ e + q ^ (e - 1) : ℕ)) : ℝ) = (psiF q e : ℝ) := rfl
  rw [hc]
  exact ⟨natDiv_S_le h1, le_divHi_S hψ h2⟩

/-! ### Table entries -/

structure EntSem (d : PEnt) : Prop where
  prime : d.q.Prime
  ge11 : 11 ≤ d.q
  lg : Enc (Real.log d.q) d.lgLo d.lgHi
  sq : Real.sqrt d.q ≤ (d.sqHi : ℝ) / S
  ksne : d.ks ≠ []
  ks : ∀ i (h : i < d.ks.length), Enc (kappa d.q (i+1)) (d.ks[i]'h).1 (d.ks[i]'h).2
  tq : ratioBound d.q (d.ks.length + 1) * theta d.q 1 ≤ (d.tq : ℝ) / S
  aq : ∀ e, d.ks.length + 1 ≤ e → αf d.q e ≤ (d.aq : ℝ) / S ∧ βf d.q e ≤ (d.aq : ℝ) / S

theorem ksOK_sound {d : PEnt} (hq : d.q.Prime) (h11 : 11 ≤ d.q)
    (hr : Enc (Real.sqrt d.q) d.sqLo d.sqHi) (h : ksOK d = true) :
    d.ks ≠ [] ∧ ∀ i (h : i < d.ks.length), Enc (kappa d.q (i+1)) (d.ks[i]'h).1 (d.ks[i]'h).2 := by
  unfold ksOK at h
  cases hks : d.ks with
  | nil => rw [hks] at h; simp at h
  | cons k ks =>
    rw [hks] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hk, hks'⟩ := h
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    intro i hi
    rcases i with _ | j
    · simp only [List.getElem_cons_zero, hk]
      show Enc (kappa d.q 1) _ _
      rw [kappa_one hq h11, show ((d.q:ℝ) + 1) = ((d.q + 1 : ℕ) : ℝ) by push_cast; ring]
      have hS := S_pos
      constructor
      · refine natDiv_S_le (a := 2 * S + d.sqLo) (d := d.q + 1) ?_
        rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, div_self hS.ne', mul_one]
        have := hr.1
        push_cast
        linarith
      · refine le_divHi_S (a := 2 * S + d.sqHi) (d := d.q + 1) (by omega) ?_
        rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, div_self hS.ne', mul_one]
        have := hr.2
        push_cast
        linarith
    · simp only [List.getElem_cons_succ]
      have hj : j < ks.length := by simp [hks] at hi; omega
      have : ks[j] = kappaEnc d.q (j+2) d.sqLo d.sqHi := by
        have e1 : ks[j] = ((List.range ks.length).map
            fun i => kappaEnc d.q (i+2) d.sqLo d.sqHi)[j]'(by simpa using hj) := by
          congr 1
        rw [e1]; simp
      rw [this]
      exact kappaEnc_sound hq.pos (by omega) hr

theorem invPowHi_le {q sqLo : ℕ} (hpos : 0 < sqLo) (hr : (sqLo : ℝ) / S ≤ Real.sqrt q) :
    ∀ E : ℕ, (1 / Real.sqrt q) ^ E ≤ (invPowHi sqLo E : ℝ) / S := by
  have hS := S_pos
  have hsl : (0:ℝ) < sqLo := by exact_mod_cast hpos
  have hsq : 0 < Real.sqrt q := lt_of_lt_of_le (by positivity) hr
  have hinv : 1 / Real.sqrt q ≤ (divHi (S * S) sqLo : ℝ) / S := by
    have h1 : 1 / Real.sqrt q ≤ (S:ℝ) / sqLo := by
      rw [div_le_div_iff₀ hsq hsl]
      rw [div_le_iff₀ hS] at hr
      linarith
    have h2 := le_divHi_S (a := S * S) (x := (S:ℝ)) hpos
      (by rw [Nat.cast_mul, mul_div_assoc, div_self hS.ne', mul_one])
    exact h1.trans h2
  intro E
  induction E with
  | zero => simp [invPowHi, div_self hS.ne']
  | succ E ih =>
    rw [pow_succ]
    exact le_mulHi (by positivity) (by positivity) ih hinv

theorem rpow_tail_eq {q : ℕ} (hq : 0 < q) (E : ℕ) :
    (q:ℝ) ^ (-(((E + 1 : ℕ) : ℝ) - 1) / 2) = (1 / Real.sqrt q) ^ E := by
  have hq' : (0:ℝ) ≤ q := Nat.cast_nonneg q
  have e1 : -(((E + 1 : ℕ) : ℝ) - 1) / 2 = -((1/2 : ℝ) * E) := by push_cast; ring
  rw [e1, Real.rpow_neg hq', Real.rpow_mul hq', Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    one_div_pow, one_div]

theorem tqOK_sound {d : PEnt} (hq : d.q.Prime) (h11 : 11 ≤ d.q) (hsp : 0 < d.sqLo)
    (hr : Enc (Real.sqrt d.q) d.sqLo d.sqHi) (hlg : Real.log d.q ≤ (d.lgHi : ℝ) / S)
    (hk : ∀ k ks, d.ks = k :: ks → Enc (kappa d.q 1) k.1 k.2) (h : tqOK d = true) :
    ratioBound d.q (d.ks.length + 1) * theta d.q 1 ≤ (d.tq : ℝ) / S := by
  unfold tqOK at h
  cases hks : d.ks with
  | nil => rw [hks] at h; simp at h
  | cons k ks =>
    rw [hks] at h
    simp only [decide_eq_true_eq] at h
    have hk1 := hk k ks hks
    rw [← hks] at h ⊢
    set E := d.ks.length
    have hS := S_pos
    have hL : 0 ≤ Real.log d.q := log_nat_nonneg _
    -- θ(q,1) ≤ th/S
    have hth : theta d.q 1 ≤ (mulHi k.2 (S + divHi d.lgHi 2) : ℝ) / S := by
      rw [theta_eq]
      apply le_mulHi (kappa_nonneg _ _) (by push_cast; positivity) hk1.2
      have h2 : Real.log d.q / 2 ≤ (divHi d.lgHi 2 : ℝ) / S := le_divHi_S (by norm_num) hlg
      push_cast
      rw [add_div, div_self hS.ne']
      linarith
    have hinv := invPowHi_le hsp hr.1 E
    unfold ratioBound
    rw [rpow_tail_eq hq.pos E]
    set a := E + 1
    have hpoly : (11 * a * (a * a + 4 * a + 1) * invPowHi d.sqLo E : ℝ) / S ≥
        11 * a * (a * a + 4 * a + 1) * (1 / Real.sqrt d.q) ^ E := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left hinv (by positivity)
    have hm := le_mulHi (x := 11 * a * (a * a + 4 * a + 1) * (1 / Real.sqrt d.q) ^ E)
      (a := 11 * a * (a * a + 4 * a + 1) * invPowHi d.sqLo E)
      (b := mulHi k.2 (S + divHi d.lgHi 2)) (by positivity)
      (CMScanWork.Lemma67.theta_nonneg _ _ (by omega)) (by push_cast at hpoly ⊢; linarith) hth
    have hd := le_divHi_S (d := 10) (by norm_num) hm
    have htq : (divHi (mulHi (11 * a * (a * a + 4 * a + 1) * invPowHi d.sqLo E)
        (mulHi k.2 (S + divHi d.lgHi 2))) 10 : ℝ) ≤ d.tq := by exact_mod_cast h
    have : ((11:ℝ) / 10 * ((E + 1 : ℕ) : ℝ) * ((((E + 1 : ℕ) : ℝ)) ^ 2 + 4 * ((E + 1 : ℕ) : ℝ) + 1) *
        (1 / Real.sqrt d.q) ^ E) * theta d.q 1 =
        11 * a * (a * a + 4 * a + 1) * (1 / Real.sqrt d.q) ^ E * theta d.q 1 / 10 := by
      simp only [a]; push_cast; ring
    rw [this]
    calc 11 * (a:ℝ) * (a * a + 4 * a + 1) * (1 / Real.sqrt d.q) ^ E * theta d.q 1 / 10
        ≤ (divHi (mulHi (11 * a * (a * a + 4 * a + 1) * invPowHi d.sqLo E)
          (mulHi k.2 (S + divHi d.lgHi 2))) 10 : ℝ) / S := by
          push_cast at hd ⊢; linarith
      _ ≤ (d.tq : ℝ) / S := div_le_div_of_nonneg_right htq hS.le

theorem cuspsF_mul_pow_le {q : ℕ} (hq : 1 ≤ q) {e : ℕ} (he : 1 ≤ e) :
    cuspsF q e * q ^ ((e + 1) / 2) ≤ 2 * psiF q e := by
  obtain ⟨e, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [psiF_succ]
  rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
  · have h1 : cuspsF q (2*m+1) = 2 * q ^ m := by
      unfold cuspsF; simp only [show (2*m+1) % 2 = 1 by omega, show (2*m+1)/2 = m by omega]; simp
    rw [h1, show (2*m+1+1)/2 = m+1 by omega]
    have : q ^ m * q ^ (m+1) = q ^ (2*m) * q := by rw [← pow_add, ← pow_succ]; ring_nf
    calc 2 * q ^ m * q ^ (m+1) = 2 * (q ^ (2*m) * q) := by rw [← this]; ring
      _ ≤ 2 * (q ^ (2*m) * (q + 1)) := by gcongr; omega
  · have h1 : cuspsF q (2*m+1+1) = q ^ m * (q + 1) := by
      unfold cuspsF
      simp only [show (2*m+1+1) % 2 = 0 by omega, show (2*m+1+1)/2 = m+1 by omega]
      simp only [show ¬ (2*m+1+1 = 0) by omega, ↓reduceIte, Nat.add_sub_cancel]
      simp; ring
    rw [h1, show (2*m+1+1+1)/2 = m+1 by omega]
    have : q ^ m * q ^ (m+1) = q ^ (2*m+1) := by rw [← pow_add]; ring_nf
    calc q ^ m * (q + 1) * q ^ (m+1) = q ^ (2*m+1) * (q + 1) := by rw [← this]; ring
      _ ≤ 2 * (q ^ (2*m+1) * (q + 1)) := by omega

theorem aqOK_sound {d : PEnt} (hq : d.q.Prime) (h : aqOK d = true) :
    ∀ e, d.ks.length + 1 ≤ e → αf d.q e ≤ (d.aq : ℝ) / S ∧ βf d.q e ≤ (d.aq : ℝ) / S := by
  unfold aqOK at h
  simp only [decide_eq_true_eq] at h
  intro e he
  set c := (d.ks.length + 2) / 2
  have hS := S_pos
  have hq1 : 1 ≤ d.q := hq.one_lt.le
  have hqc : (0:ℝ) < (d.q:ℝ) ^ c := by positivity
  -- 2 / q^c ≤ aq / S
  have hbase : 2 / (d.q:ℝ) ^ c ≤ (d.aq : ℝ) / S := by
    rw [div_le_div_iff₀ hqc hS]
    have : ((2 * S : ℕ) : ℝ) ≤ ((d.aq * d.q ^ c : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  have hψ : (0:ℝ) < psiF d.q e := by exact_mod_cast psiF_pos hq.pos e
  constructor
  · refine le_trans ?_ hbase
    rw [αf_eq]
    apply div_le_div_of_nonneg_left (by norm_num) hqc
    have h1 : d.q ^ c ≤ d.q ^ e := Nat.pow_le_pow_right hq.pos (by omega)
    have h2 : d.q ^ e ≤ psiF d.q e := by unfold psiF; omega
    exact_mod_cast h1.trans h2
  · refine le_trans ?_ hbase
    rw [βf_eq hq, div_le_div_iff₀ hψ hqc]
    have h1 : d.q ^ c ≤ d.q ^ ((e + 1) / 2) := Nat.pow_le_pow_right hq.pos (by omega)
    have h2 := cuspsF_mul_pow_le hq1 (show 1 ≤ e by omega)
    have h3 : cuspsF d.q e * d.q ^ c ≤ 2 * psiF d.q e :=
      le_trans (Nat.mul_le_mul_left _ h1) h2
    exact_mod_cast h3

theorem entOK_sound {d : PEnt} (hq : d.q.Prime) (h : entOK d = true) : EntSem d := by
  unfold entOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h11, hsp⟩, hlo⟩, hhi⟩, hsq⟩, hks⟩, htq⟩, haq⟩ := h
  have hr : Enc (Real.sqrt d.q) d.sqLo d.sqHi := sqrtOK_sound hsq
  have hlg : Enc (Real.log d.q) d.lgLo d.lgHi :=
    ⟨logLoOK_sound hq.pos hlo, logHiOK_sound hq.pos hhi⟩
  obtain ⟨hne, hk⟩ := ksOK_sound hq h11 hr hks
  refine ⟨hq, h11, hlg, hr.2, hne, hk, ?_, aqOK_sound hq haq⟩
  refine tqOK_sound hq h11 hsp hr hlg.2 ?_ htq
  intro k ks hkks
  have := hk 0 (by rw [hkks]; simp)
  simp only [hkks, List.getElem_cons_zero] at this
  exact this

/-! ### Primality and gaps -/

theorem noOddFactor_sound (n : ℕ) : ∀ fuel d, noOddFactor n fuel d = true →
    ∀ k, d ≤ k → k % 2 = d % 2 → k * k ≤ n → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noOddFactor] at h
  | succ fuel ih =>
    intro d h k hdk hpar hkn
    unfold noOddFactor at h
    by_cases hlt : n < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdk with rfl | hlt'
      · exact h.1
      · exact ih (d + 2) h.2 k (by omega) (by omega) hkn

theorem hasOddFactor_sound (n : ℕ) : ∀ fuel d, hasOddFactor n fuel d = true →
    ∃ k, d ≤ k ∧ k * k ≤ n ∧ n % k = 0 := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [hasOddFactor] at h
  | succ fuel ih =>
    intro d h
    unfold hasOddFactor at h
    by_cases hlt : n < d * d
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact ⟨d, le_rfl, by omega, h⟩
      · obtain ⟨k, hk1, hk2, hk3⟩ := ih (d + 2) h
        exact ⟨k, by omega, hk2, hk3⟩

theorem isPrimeB_sound {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h2, hodd⟩, hno⟩ := h
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  set m := n.minFac
  have hmp : m.Prime := Nat.minFac_prime hn1
  have hmsq : m ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmd : m ∣ n := Nat.minFac_dvd n
  have hm2 : m ≠ 2 := by
    intro h2'; rw [h2'] at hmd; omega
  have hmodd : m % 2 = 1 := Nat.odd_iff.mp (hmp.odd_of_ne_two hm2)
  have hm3 : 3 ≤ m := by have := hmp.two_le; omega
  have := noOddFactor_sound n n 3 hno m hm3 (by omega) (by nlinarith)
  exact this (Nat.eq_zero_of_dvd_of_lt (by omega) (by omega) |> fun _ => Nat.mod_eq_zero_of_dvd hmd)

theorem compositeB_sound {n : ℕ} (h2 : 2 < n) (h : compositeB n = true) : ¬ n.Prime := by
  unfold compositeB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  intro hp
  rcases h with h | h
  · have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h); omega
  · obtain ⟨k, hk3, hkk, hk0⟩ := hasOddFactor_sound n n 3 h
    have := hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hk0)
    rcases this with h1 | h1
    · omega
    · subst h1; nlinarith

theorem gapOK_sound (a : ℕ) (ha : 2 ≤ a) : ∀ fuel b, gapOK a fuel b = true →
    ∀ n, a < n → n < b → ¬ n.Prime := by
  intro fuel
  induction fuel with
  | zero => intro b h; simp [gapOK] at h
  | succ fuel ih =>
    intro b h n han hnb
    unfold gapOK at h
    by_cases hb : b ≤ a + 1
    · omega
    · simp only [hb, ↓reduceIte, Bool.and_eq_true] at h
      rcases Nat.lt_or_ge n (b - 1) with hn | hn
      · exact ih (b - 1) h.2 n han hn
      · have : n = b - 1 := by omega
        subst this
        exact compositeB_sound (by omega) h.1

def Gap (a b : ℕ) : Prop := ∀ n, a < n → n < b → ¬ n.Prime

/-- Consecutive entries are consecutive primes. -/
def Consec : List PEnt → Prop
  | [] => True
  | [_] => True
  | d :: d' :: ds => (d.q < d'.q ∧ Gap d.q d'.q) ∧ Consec (d' :: ds)

def TabOK (T : List PEnt) : Prop := (∀ d ∈ T, EntSem d) ∧ Consec T

theorem chainOK_sound : ∀ T : List PEnt, chainOK T = true → TabOK T
  | [], _ => ⟨by simp, trivial⟩
  | [d], h => by
    simp only [chainOK, Bool.and_eq_true] at h
    exact ⟨by simpa using entOK_sound (isPrimeB_sound h.1) h.2, trivial⟩
  | d :: d' :: ds, h => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp, he⟩, hlt⟩, hgap⟩, hrest⟩ := h
    obtain ⟨hall, hch⟩ := chainOK_sound (d' :: ds) hrest
    have hd := entOK_sound (isPrimeB_sound hp) he
    have hg : Gap d.q d'.q := gapOK_sound d.q (by have := hd.ge11; omega) d'.q d'.q hgap
    refine ⟨?_, ⟨hlt, hg⟩, hch⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hd
    · exact hall x hx

end Paper60.FullScanWork.FixedPoint
