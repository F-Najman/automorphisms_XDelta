import Paper60.FullScanWork.FixedPoint

/-! # Soundness of the node operations of the large-prime DFS -/

namespace Paper60.FullScanWork.NodeSound

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.Analytic
open Paper60.FullScanWork.FixedPoint Real

/-- The state `s` encloses the data of the node `x`. -/
structure StOK (x : ℕ) (s : St) : Prop where
  pos : 0 < x
  L : Enc (Real.log x + 2) s.Llo s.Lhi
  K : Enc (PF κf x) s.Klo s.Khi
  A : Enc (PF αf x) s.Alo s.Ahi
  B : Enc (PF βf x) s.Blo s.Bhi

theorem enc_lo_nonneg {v : ℝ} {lo hi : ℕ} (h : Enc v lo hi) : 0 ≤ v :=
  le_trans (by have := S_pos; positivity) h.1

theorem root_ok : StOK 1 rootSt := by
  have hS := S_pos
  have h1 : ((S:ℕ):ℝ) / S = 1 := div_self hS.ne'
  have h2 : ((2 * S : ℕ) : ℝ) / S = 2 := by rw [Nat.cast_mul, mul_div_assoc, h1]; norm_num
  refine ⟨one_pos, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rootSt, Nat.cast_one, Real.log_one, PF_one, zero_add, Enc, h1, h2] <;>
    exact ⟨le_rfl, le_rfl⟩

theorem child_ok_gen {x : ℕ} {s : St} {d : PEnt} {e : ℕ} {k : ℕ × ℕ} (hs : StOK x s)
    (hq : d.q.Prime) (hlg : Enc (Real.log d.q) d.lgLo d.lgHi)
    (hqx : ¬ d.q ∣ x) (he : 1 ≤ e) (hk : Enc (kappa d.q e) k.1 k.2) :
    StOK (x * d.q ^ e) (child s d e k) := by
  have hS := S_pos
  have hc := coprime_pow_of_not_dvd hq hqx e
  have h1 : x ≠ 0 := hs.pos.ne'
  have h2 : d.q ^ e ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hψ : 0 < psiF d.q e := psiF_pos hq.pos e
  have hψr : (0:ℝ) < psiF d.q e := by exact_mod_cast hψ
  refine ⟨Nat.mul_pos hs.pos (pow_pos hq.pos e), ?_, ?_, ?_, ?_⟩
  · -- logarithm
    rw [log_mul_pow hs.pos hq.pos]
    have hL := hs.L
    have hl := hlg
    unfold child Enc at *
    simp only
    push_cast
    constructor
    · rw [add_div, mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg (α := ℝ) e)]
    · rw [add_div, mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg (α := ℝ) e)]
  · -- κ
    rw [PF_mul _ hc h1 h2, PF_pow _ hq (by omega)]
    exact ⟨mulLo_le hs.K.1 hk.1,
      le_mulHi (PFκ_nonneg x) (kappa_nonneg _ _) hs.K.2 hk.2⟩
  · -- 2/ψ
    rw [PF_mul _ hc h1 h2, PF_pow _ hq (by omega), αf_eq]
    constructor
    · show ((s.Alo * 2 / psiF d.q e : ℕ) : ℝ) / S ≤ _
      have := natDiv_S_le (a := s.Alo * 2) (d := psiF d.q e) (x := PF αf x * 2)
        (by push_cast; rw [mul_div_right_comm]; nlinarith [hs.A.1])
      rw [mul_div_assoc] at this; exact this
    · show _ ≤ (divHi (s.Ahi * 2) (psiF d.q e) : ℝ) / S
      have := le_divHi_S (a := s.Ahi * 2) (d := psiF d.q e) (x := PF αf x * 2) hψ
        (by push_cast; rw [mul_div_right_comm]; nlinarith [hs.A.2])
      rw [mul_div_assoc] at this; exact this
  · -- ν/ψ
    rw [PF_mul _ hc h1 h2, PF_pow _ hq (by omega), βf_eq hq]
    have hB0 := enc_lo_nonneg hs.B
    constructor
    · show ((s.Blo * cuspsF d.q e / psiF d.q e : ℕ) : ℝ) / S ≤ _
      have := natDiv_S_le (a := s.Blo * cuspsF d.q e) (d := psiF d.q e)
        (x := PF βf x * cuspsF d.q e)
        (by push_cast; rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right hs.B.1 (Nat.cast_nonneg _))
      rw [mul_div_assoc] at this; exact this
    · show _ ≤ (divHi (s.Bhi * cuspsF d.q e) (psiF d.q e) : ℝ) / S
      have := le_divHi_S (a := s.Bhi * cuspsF d.q e) (d := psiF d.q e)
        (x := PF βf x * cuspsF d.q e) hψ
        (by push_cast; rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right hs.B.2 (Nat.cast_nonneg _))
      rw [mul_div_assoc] at this; exact this

theorem child_ok {x : ℕ} {s : St} {d : PEnt} {e : ℕ} {k : ℕ × ℕ} (hs : StOK x s) (hd : EntSem d)
    (hqx : ¬ d.q ∣ x) (he : 1 ≤ e) (hk : Enc (kappa d.q e) k.1 k.2) :
    StOK (x * d.q ^ e) (child s d e k) :=
  child_ok_gen hs hd.prime hd.lg hqx he hk

theorem g_bounds {y : ℕ} {s : St} (hs : StOK y s) :
    (gLo s : ℝ) / S ≤ G y ∧ G y ≤ (gHi s : ℝ) / S := by
  have hS := S_pos
  rw [G_eq]
  have hΛ : 0 ≤ Real.log y + 2 := by have := log_nat_nonneg y; linarith
  have hc0 : 0 ≤ cG := cG_pos.le
  constructor
  · unfold gLo
    have h1 := mulLo_le (mulLo_le cLo_le hs.L.1) hs.K.1
    push_cast
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
    nlinarith [hs.A.1, hs.B.1]
  · unfold gHi
    have h1 := le_mulHi (mul_nonneg hc0 hΛ) (PFκ_nonneg y)
      (le_mulHi hc0 hΛ le_cHi hs.L.2) hs.K.2
    push_cast
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
    nlinarith [hs.A.2, hs.B.2]

/-- Coprimality from separated prime supports. -/
theorem coprime_of_sep {x m Q : ℕ} (hx : ∀ p, p.Prime → p ∣ x → p < Q)
    (hm : ∀ p, p.Prime → p ∣ m → Q ≤ p) : Nat.Coprime x m :=
  Nat.coprime_of_dvd fun k hk hkx hkm => by have := hx k hk hkx; have := hm k hk hkm; omega

theorem crude_sound {x m : ℕ} {s : St} {d : PEnt} (hs : StOK x s) (hd : EntSem d)
    (hx : ∀ p, p.Prime → p ∣ x → p < d.q) (hm : 1 < m) (hmQ : ∀ p, p.Prime → p ∣ m → d.q ≤ p) :
    G (x * m) ≤ (crude s d : ℝ) / S := by
  have hS := S_pos
  refine (G_cutoff hs.pos hd.ge11 hm hmQ (coprime_of_sep hx hmQ)).trans ?_
  have hq0 : (0:ℝ) < d.q := by exact_mod_cast hd.prime.pos
  have hΛ : 0 ≤ Real.log x + 2 := by have := log_nat_nonneg x; linarith
  have hlq := log_nat_nonneg d.q
  have hc0 : 0 ≤ cG := cG_pos.le
  have hK := PFκ_nonneg x
  -- first term
  have t1 := le_mulHi (mul_nonneg hc0 hK) (by positivity : 0 ≤ Real.log x + 2 + Real.log d.q)
    (le_mulHi hc0 hK le_cHi hs.K.2)
    (show Real.log x + 2 + Real.log d.q ≤ ((s.Lhi + d.lgHi : ℕ) : ℝ) / S by
      push_cast; rw [add_div]; linarith [hs.L.2, hd.lg.2])
  have t2 := le_mulHi (by positivity) (by positivity : 0 ≤ Real.sqrt d.q + 2) t1
    (show Real.sqrt d.q + 2 ≤ ((d.sqHi + 2 * S : ℕ) : ℝ) / S by
      push_cast; rw [add_div, mul_div_assoc, div_self hS.ne', mul_one]; linarith [hd.sq])
  have t3 := le_divHi_S hd.prime.pos t2
  -- second term
  have hA := hs.A.2
  have hB := hs.B.2
  have u1 : (7 * PF αf x + 6 * PF βf x) * 2 ≤ ((7 * s.Ahi + 6 * s.Bhi) * 2 : ℕ) / (S:ℝ) := by
    push_cast; rw [mul_div_right_comm, add_div, mul_div_assoc, mul_div_assoc]; nlinarith
  have u2 := le_divHi_S (d := d.q + 1) (by omega) u1
  rw [Nat.cast_add, Nat.cast_one] at u2
  have goalR : (crude s d : ℝ) / S =
      (divHi (mulHi (mulHi (mulHi cHi s.Khi) (s.Lhi + d.lgHi)) (d.sqHi + 2 * S)) d.q : ℝ) / S +
      (divHi ((7 * s.Ahi + 6 * s.Bhi) * 2) (d.q + 1) : ℝ) / S := by
    unfold crude; rw [Nat.cast_add, add_div]
  rw [goalR]
  have e1 : cG * PF κf x * (Real.log x + 2 + Real.log d.q) * ((Real.sqrt d.q + 2) / d.q) =
      cG * PF κf x * (Real.log x + 2 + Real.log d.q) * (Real.sqrt d.q + 2) / d.q := by ring
  have e2 : (7 * PF αf x + 6 * PF βf x) * (2 / ((d.q:ℝ) + 1)) =
      (7 * PF αf x + 6 * PF βf x) * 2 / ((d.q:ℝ) + 1) := by ring
  rw [e1, e2]
  linarith

theorem tail_sound {x e : ℕ} {s : St} {d : PEnt} (hs : StOK x s) (hd : EntSem d)
    (hqx : ¬ d.q ∣ x) (he : d.ks.length + 1 ≤ e) :
    G (x * d.q ^ e) ≤ (tailB s d : ℝ) / S := by
  have hS := S_pos
  have hE : 1 ≤ d.ks.length := by
    have := hd.ksne; rcases hks : d.ks with _ | ⟨k, ks⟩
    · exact absurd hks this
    · simp
  refine (G_tail hs.pos hd.prime hd.ge11 hqx hE he).trans ?_
  have hΛ : 0 ≤ Real.log x + 2 := by have := log_nat_nonneg x; linarith
  have hc0 : 0 ≤ cG := cG_pos.le
  have hK := PFκ_nonneg x
  have hθ := CMScanWork.Lemma67.theta_nonneg d.q 1 (by have := hd.ge11; omega)
  have hrb : 0 ≤ ratioBound d.q (d.ks.length + 1) := by unfold ratioBound; positivity
  have t1 := le_mulHi (mul_nonneg (mul_nonneg hc0 hK) hΛ) (mul_nonneg hrb hθ)
    (le_mulHi (mul_nonneg hc0 hK) hΛ (le_mulHi hc0 hK le_cHi hs.K.2) hs.L.2) hd.tq
  obtain ⟨hα, hβ⟩ := hd.aq e he
  have hA0 := PFα_nonneg x
  have hB0 := PFβ_nonneg x
  have u1 := le_mulHi (x := 7 * PF αf x + 6 * PF βf x) (y := (d.aq : ℝ) / S)
    (by positivity) (by positivity)
    (show 7 * PF αf x + 6 * PF βf x ≤ ((7 * s.Ahi + 6 * s.Bhi : ℕ) : ℝ) / S by
      push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]; linarith [hs.A.2, hs.B.2]) le_rfl
  have v1 : 7 * (PF αf x * αf d.q e) + 6 * (PF βf x * βf d.q e) ≤
      (7 * PF αf x + 6 * PF βf x) * ((d.aq : ℝ) / S) := by
    have := mul_le_mul_of_nonneg_left hα hA0
    have := mul_le_mul_of_nonneg_left hβ hB0
    nlinarith
  unfold tailB
  push_cast
  rw [add_div]
  have e1 : cG * (Real.log x + 2) * PF κf x * (ratioBound d.q (d.ks.length + 1) * theta d.q 1) =
      cG * PF κf x * (Real.log x + 2) * (ratioBound d.q (d.ks.length + 1) * theta d.q 1) := by ring
  rw [e1]
  linarith

end Paper60.FullScanWork.NodeSound
