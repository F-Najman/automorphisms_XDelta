import Paper60.FullScanWork.FixedPoint
import Paper60.FullScanWork.CheckerS
import Paper60.FullScanWork.SmallTail

/-! # Soundness of the small-prime entries (`sentOK`, `smallOK`)

An entry `d` for a prime `p ∈ {2,3,5,7}` that passes `sentOK` satisfies `SEntSem d`:
its records enclose `κ(p,e)` for `e = 1, …, 59`, bound `θ(p,e')` and the local factors
`2/ψ`, `ν/ψ` for all larger exponents `e'`, and the factor `M` dominates `1` and
every `θ(p,e)`, `e ≥ 1`. -/

namespace Paper60.FullScanWork.SmallEnt

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.Analytic
open Paper60.FullScanWork.FixedPoint Paper60.FullScanWork.CheckerS

/-- Semantics of the record for exponent `e`. -/
structure RecSem (d : SEnt) (e : ℕ) (r : SRec) : Prop where
  k : Enc (kappa d.p e) r.kLo r.kHi
  th : ∀ e', e < e' → theta d.p e' ≤ (r.tth : ℝ) / S
  ta : ∀ e', e < e' → αf d.p e' ≤ (r.ta : ℝ) / S ∧ βf d.p e' ≤ (r.ta : ℝ) / S

def RecsSem (d : SEnt) : ℕ → List SRec → Prop
  | _, [] => True
  | e, r :: rs => RecSem d e r ∧ RecsSem d (e+1) rs

structure SEntSem (d : SEnt) : Prop where
  prime : d.p.Prime
  le7 : d.p ≤ 7
  lg : Enc (Real.log d.p) d.lgLo d.lgHi
  recs : RecsSem d 1 d.recs
  M1 : S ≤ d.M
  Mθ : ∀ e, 1 ≤ e → theta d.p e ≤ (d.M : ℝ) / S

/-- The root used for `p`: `√8` for `p = 2`, `√p` otherwise. -/
noncomputable def rootOf (p : ℕ) : ℝ := Real.sqrt ((if p = 2 then 8 else p : ℕ) : ℝ)

theorem lam_bounds_gen {q e rlo rhi : ℕ} {r : ℝ}
    (hlam : lam q e = (((lamPairs q e).map fun uv => (uv.1 : ℝ) + r * uv.2).foldr max 0))
    (hr : Enc r rlo rhi) :
    (lamLo q e rlo : ℝ) / S ≤ lam q e ∧ lam q e ≤ (lamHi q e rhi : ℝ) / S := by
  have hS := S_pos
  rw [hlam]
  set L := lamPairs q e
  constructor
  · rcases foldl_max_cases (fun uv : ℕ × ℕ => uv.1 * S + uv.2 * rlo) L 0 with h | ⟨x, hx, h⟩
    · unfold lamLo; rw [h]; simp only [Nat.cast_zero, zero_div]
      exact CMScanWork.FiniteTheta.foldr_max_nonneg _
    · unfold lamLo; rw [h]
      refine le_trans ?_ (CMScanWork.DyadicValues.le_foldr_max _ _ (List.mem_map_of_mem hx))
      push_cast
      rw [add_div, mul_div_assoc, mul_div_assoc, div_self hS.ne', mul_one]
      have := mul_le_mul_of_nonneg_left hr.1 (Nat.cast_nonneg (α := ℝ) (x.2))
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
    have := mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg (α := ℝ) (x.2))
    linarith

theorem kappaEnc_gen {p e rlo rhi : ℕ} (hp : 0 < p) (hr : Enc (rootOf p) rlo rhi) :
    Enc (kappa p e) (kappaEnc p e rlo rhi).1 (kappaEnc p e rlo rhi).2 := by
  have hlam : lam p e = (((lamPairs p e).map fun uv => (uv.1 : ℝ) + rootOf p * uv.2).foldr max 0) := by
    by_cases h2 : p = 2
    · subst h2; rw [DefsSpec.lam_two_eq]; simp [rootOf]
    · rw [DefsSpec.lam_odd_eq p e h2]; simp [rootOf, h2]
  obtain ⟨h1, h2⟩ := lam_bounds_gen (e := e) hlam hr
  have hψ : 0 < psiF p e := psiF_pos hp e
  unfold kappa kappaEnc
  have hc : (((p ^ e + p ^ (e - 1) : ℕ)) : ℝ) = (psiF p e : ℝ) := rfl
  rw [hc]
  exact ⟨natDiv_S_le h1, le_divHi_S hψ h2⟩

theorem thHi_sound {p e kHi lgHi : ℕ} (hk : kappa p e ≤ (kHi : ℝ) / S)
    (hlg : Real.log p ≤ (lgHi : ℝ) / S) : theta p e ≤ (thHi kHi lgHi e : ℝ) / S := by
  have hS := S_pos
  have hL : 0 ≤ Real.log p := log_nat_nonneg _
  rw [theta_eq]
  apply le_mulHi (kappa_nonneg _ _) (by positivity) hk
  have h1 : (e:ℝ) * Real.log p ≤ ((e * lgHi : ℕ) : ℝ) / S := by
    push_cast; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)
  have h2 : (e:ℝ) * Real.log p / 2 ≤ (divHi (e * lgHi) 2 : ℝ) / S := le_divHi_S (by norm_num) h1
  push_cast
  rw [add_div, div_self hS.ne']
  linarith

theorem ta_sound {p e e' ta : ℕ} (hp : p.Prime) (h : 2 * S ≤ ta * p ^ ((e + 2) / 2))
    (he : e < e') : αf p e' ≤ (ta : ℝ) / S ∧ βf p e' ≤ (ta : ℝ) / S := by
  set c := (e + 2) / 2
  have hS := S_pos
  have hq1 : 1 ≤ p := hp.one_lt.le
  have hqc : (0:ℝ) < (p:ℝ) ^ c := pow_pos (by exact_mod_cast hp.pos) c
  have hbase : 2 / (p:ℝ) ^ c ≤ (ta : ℝ) / S := by
    rw [div_le_div_iff₀ hqc hS]
    have : ((2 * S : ℕ) : ℝ) ≤ ((ta * p ^ c : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  have hψ : (0:ℝ) < psiF p e' := by exact_mod_cast psiF_pos hp.pos e'
  constructor
  · refine le_trans ?_ hbase
    rw [αf_eq]
    apply div_le_div_of_nonneg_left (by norm_num) hqc
    have h1 : p ^ c ≤ p ^ e' := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : p ^ e' ≤ psiF p e' := by unfold psiF; omega
    exact_mod_cast h1.trans h2
  · refine le_trans ?_ hbase
    rw [βf_eq hp, div_le_div_iff₀ hψ hqc]
    have h1 : p ^ c ≤ p ^ ((e' + 1) / 2) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 := cuspsF_mul_pow_le hq1 (show 1 ≤ e' by omega)
    have h3 : cuspsF p e' * p ^ c ≤ 2 * psiF p e' :=
      le_trans (Nat.mul_le_mul_left _ h1) h2
    exact_mod_cast h3

theorem tail_const {p e : ℕ} (hp : p.Prime) (hp7 : p ≤ 7) (he : 60 ≤ e) :
    theta p e ≤ (tailConst p : ℝ) / S := by
  have hS := S_pos
  unfold tailConst
  by_cases h2 : p = 2
  · subst h2
    simp only [↓reduceIte]
    refine (SmallTail.theta_two_tail he).trans ?_
    have := le_divHi_S (a := 23 * S) (d := 100000) (x := 23) (by norm_num)
      (by push_cast; rw [mul_div_assoc, div_self hS.ne', mul_one])
    linarith
  · simp only [h2, ↓reduceIte]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    refine (SmallTail.theta_odd_tail hp hp3 hp7 he).trans ?_
    have := le_divHi_S (a := S) (d := 100000000) (x := 1) (by norm_num)
      (by rw [div_self hS.ne'])
    linarith

theorem recsOK_sound {d : SEnt} (hp : d.p.Prime) (hp7 : d.p ≤ 7)
    (hlg : Real.log d.p ≤ (d.lgHi : ℝ) / S) :
    ∀ (rs : List SRec) (e : ℕ), e + rs.length = 60 → recsOK d e rs = true →
      (∀ i (h : i < rs.length), Enc (kappa d.p (e + i)) (rs[i]'h).kLo (rs[i]'h).kHi) →
      RecsSem d e rs
  | [], _, _, _, _ => trivial
  | [r], e, hl, h, hk => by
    simp only [recsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨htc, hta⟩ := h
    simp only [List.length_singleton] at hl
    refine ⟨⟨?_, ?_, fun e' he' => ta_sound hp hta he'⟩, trivial⟩
    · simpa using hk 0 (by simp)
    · intro e' he'
      refine (tail_const hp hp7 (by omega)).trans ?_
      apply div_le_div_of_nonneg_right _ S_pos.le
      exact_mod_cast htc
  | r :: r' :: rs, e, hl, h, hk => by
    simp only [recsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hth, htt⟩, hta⟩, hrest⟩ := h
    have hk' : ∀ i (h : i < (r' :: rs).length),
        Enc (kappa d.p (e + 1 + i)) ((r' :: rs)[i]'h).kLo ((r' :: rs)[i]'h).kHi := by
      intro i hi
      have := hk (i+1) (by simp at hi ⊢; omega)
      rw [show e + (i + 1) = e + 1 + i by omega] at this
      simpa using this
    have IH := recsOK_sound hp hp7 hlg (r' :: rs) (e+1) (by simp at hl ⊢; omega) hrest hk'
    have hS := S_pos
    refine ⟨⟨?_, ?_, fun e' he' => ta_sound hp hta he'⟩, IH⟩
    · exact hk 0 (by simp)
    · intro e' he'
      rcases Nat.eq_or_lt_of_le (show e + 1 ≤ e' by omega) with rfl | hlt
      · refine (thHi_sound IH.1.k.2 hlg).trans ?_
        apply div_le_div_of_nonneg_right _ hS.le; exact_mod_cast hth
      · refine (IH.1.th e' hlt).trans ?_
        apply div_le_div_of_nonneg_right _ hS.le; exact_mod_cast htt

theorem kapAll_add (d : SEnt) (a n m : ℕ) :
    kapAll d a (n + m) = (kapAll d a n && kapAll d (a + n) m) := by
  induction n generalizing a with
  | zero => simp [kapAll]
  | succ n ih =>
    have h1 : n + 1 + m = (n + m) + 1 := by omega
    simp only [kapAll] at ih ⊢
    rw [h1, List.range'_succ, List.range'_succ, List.all_cons, List.all_cons, ih (a + 1),
      Bool.and_assoc, show a + 1 + n = a + (n + 1) by omega]

theorem kapAll_sound {d : SEnt} (hp : 0 < d.p) (hr : Enc (rootOf d.p) d.sqLo d.sqHi)
    (hk : kapAll d 0 d.recs.length = true) :
    ∀ i (h : i < d.recs.length), Enc (kappa d.p (1 + i)) (d.recs[i]'h).kLo (d.recs[i]'h).kHi := by
  intro i hi
  have hki : kapOK d i = true :=
    List.all_eq_true.mp hk i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)
  unfold kapOK at hki
  rw [List.getElem?_eq_getElem hi] at hki
  simp only [beq_iff_eq] at hki
  have := kappaEnc_gen (e := i + 1) hp hr
  rw [← hki] at this
  rw [show 1 + i = i + 1 by omega]
  exact this

theorem sentOK_sound {d : SEnt} (h : sentOK d = true) (hk : kapAll d 0 59 = true) :
    SEntSem d := by
  unfold sentOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hlo⟩, hhi⟩, hsq⟩, hlen⟩, hrecs⟩, hM⟩ := h
  have hp' : d.p.Prime ∧ d.p ≤ 7 := by
    rcases hp with ((h | h) | h) | h <;> rw [h] <;> norm_num
  have hr : Enc (rootOf d.p) d.sqLo d.sqHi := sqrtOK_sound hsq
  have hlg : Enc (Real.log d.p) d.lgLo d.lgHi :=
    ⟨logLoOK_sound hp'.1.pos hlo, logHiOK_sound hp'.1.pos hhi⟩
  rw [← hlen] at hk
  have hR := recsOK_sound hp'.1 hp'.2 hlg.2 d.recs 1 (by omega) hrecs
    (kapAll_sound hp'.1.pos hr hk)
  have hS := S_pos
  cases hrs : d.recs with
  | nil => rw [hrs] at hM; simp at hM
  | cons r rs =>
    rw [hrs] at hM hR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
    obtain ⟨⟨hM1, hMt⟩, hMr⟩ := hM
    refine ⟨hp'.1, hp'.2, hlg, by rw [hrs]; exact hR, hM1, ?_⟩
    intro e he
    rcases Nat.eq_or_lt_of_le he with rfl | hlt
    · refine (thHi_sound hR.1.k.2 hlg.2).trans ?_
      apply div_le_div_of_nonneg_right _ hS.le; exact_mod_cast hMt
    · refine (hR.1.th e hlt).trans ?_
      apply div_le_div_of_nonneg_right _ hS.le; exact_mod_cast hMr

theorem smallOK_sound {R : List SEnt} (h : smallOK R = true)
    (hk : ∀ d ∈ R, kapAll d 0 59 = true) :
    (∀ d ∈ R, SEntSem d) ∧ R.map SEnt.p = [2, 3, 5, 7] := by
  unfold smallOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨fun d hd => sentOK_sound (h.2 d hd) (hk d hd), h.1⟩

end Paper60.FullScanWork.SmallEnt
