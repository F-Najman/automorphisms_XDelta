import Paper60.FullScanWork.Fast69
import Paper60.FullScanWork.ScoreSound

/-! # Class-based local maxima and the selection-free score bound

* `lwF_cls` : for a prime `p` and a fundamental `-D`, the local factor `lwF p e D c false`
  depends on `D` only through its class `clsOf p D` (`lwC`);
* `lw_le_lmVal` : `localWeighted p e D c false ≤ lmVal p e (clsOf p D)` for every local type `c`;
* `score_le_TB` : for every even selection, `score n c ≤ TB n fs`, the selection-free sum
  `Σ_D classBound D · Π_p lmVal p e (clsOf p D)` (no unit correction: `UnitParity`);
* `lmTab_one`, `lmTab_two` : closed forms of the local maxima at primes `q > 3`, `e ≤ 2`. -/

namespace Paper60.FullScanWork.Cls69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork
open Local69 Check69 Fast69 Disc69 Fac69

theorem odd_fact_le_one {p D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : Int.IsFundamentalDiscr (-(D:ℤ))) : D.factorization p ≤ 1 := by
  obtain ⟨d, hodd, hsq, hD⟩ := (fund_iff D).mp hf
  have hd0 : d ≠ 0 := by rintro rfl; simp at hodd
  have hdp : d.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hd0).mp hsq p
  have hk : ∀ k : ℕ, (2^k * d).factorization p = d.factorization p := by
    intro k
    rw [Nat.factorization_mul (by positivity) hd0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization Nat.prime_two,
      Finsupp.single_apply, if_neg (Ne.symm hp2)]
    simp
  rcases hD with ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl
  · exact hdp
  · have := hk 2; rw [show (2:ℕ)^2 * d = 4 * d by ring] at this; rw [this]; exact hdp
  · have := hk 3; rw [show (2:ℕ)^3 * d = 8 * d by ring] at this; rw [this]; exact hdp

theorem two_fact {k d : ℕ} (hd : Odd d) : (2^k * d).factorization 2 = k := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hnd : ¬ 2 ∣ d := by rcases hd with ⟨j, rfl⟩; omega
  rw [Nat.factorization_mul (by positivity) hd0, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_pos rfl,
    Nat.factorization_eq_zero_of_not_dvd hnd]
  simp

/-- The local factor depends on `D` only through its class. -/
theorem lwF_cls {p : ℕ} (hp : p.Prime) (e D c : ℕ) (hf : Int.IsFundamentalDiscr (-(D:ℤ))) :
    lwF p e D c false = lwC p e (clsOf p D) c := by
  unfold lwF lwC
  have hv : vF p D = D.factorization p := vF_eq hp D
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨d, hodd, hsq, hD⟩ := (fund_iff D).mp hf
    have hdo : d % 2 = 1 := Nat.odd_iff.mp hodd
    rcases hD with ⟨hDd, h3⟩ | ⟨rfl, h1⟩ | rfl
    · have hv0 : vF 2 D = 0 := by
        rw [hv]; exact Nat.factorization_eq_zero_of_not_dvd (by omega)
      rcases (by omega : D % 8 = 7 ∨ D % 8 = 3) with h7 | h7
      · have hc : clsOf 2 D = 0 := by simp [clsOf, h7]
        rw [hc, hv0]
        simp [clsDelta, clsTau, cutC, splitF, conductorCutoff, h7, show D % 2 ≠ 0 by omega,
          show D % 4 ≠ 0 by omega, show D % 8 ≠ 0 by omega]
      · have hc : clsOf 2 D = 1 := by simp [clsOf, h7]
        rw [hc, hv0]
        simp [clsDelta, clsTau, cutC, splitF, conductorCutoff, h7, show D % 2 ≠ 0 by omega,
          show D % 4 ≠ 0 by omega, show D % 8 ≠ 0 by omega]
    · have hv2 : vF 2 (4*d) = 2 := by
        rw [hv]; have := two_fact (k := 2) hodd
        rw [show (2:ℕ)^2 * d = 4 * d by ring] at this; exact this
      have h84 : (4*d) % 8 = 4 := by omega
      have hc : clsOf 2 (4*d) = 2 := by simp [clsOf, h84]
      rw [hc, hv2]
      simp [clsDelta, clsTau, cutC, splitF, conductorCutoff, show (4*d) % 2 = 0 by omega,
        show (4*d) % 4 = 0 by omega, h84]
    · have hv3 : vF 2 (8*d) = 3 := by
        rw [hv]; have := two_fact (k := 3) hodd
        rw [show (2:ℕ)^3 * d = 8 * d by ring] at this; exact this
      have h8 : 8 * d / 8 = d := by omega
      have h80 : (8*d) % 8 = 0 := by omega
      by_cases hs : d % 4 = 1
      · have hc : clsOf 2 (8*d) = 4 := by simp [clsOf, h8, hs, h80]
        rw [hc, hv3]
        simp [clsDelta, clsTau, cutC, splitF, conductorCutoff, show (8*d) % 2 = 0 by omega,
          h80, h8, hs]
      · have hc : clsOf 2 (8*d) = 3 := by simp [clsOf, h8, hs, h80]
        rw [hc, hv3]
        simp [clsDelta, clsTau, cutC, splitF, conductorCutoff, show (8*d) % 2 = 0 by omega,
          h80, h8, hs]
  · have hle := odd_fact_le_one hp hp2 hf
    by_cases hdv : D % p = 0
    · have hc : clsOf p D = 2 := by simp [clsOf, hp2, hdv]
      have hpd : p ∣ D := Nat.dvd_of_mod_eq_zero hdv
      have hD0 : D ≠ 0 := by rintro rfl; exact hf.ne_zero (by simp)
      have h1 : D.factorization p = 1 := by
        have := hp.factorization_pos_of_dvd hD0 hpd; omega
      rw [hc, hv, h1]
      simp [clsDelta, clsTau, cutC, splitF, conductorCutoff, hp2, hdv, hpd]
    · have hpd : ¬ p ∣ D := fun h => hdv (Nat.mod_eq_zero_of_dvd h)
      rw [hv, Nat.factorization_eq_zero_of_not_dvd hpd]
      by_cases hs : powMod (p - D % p) ((p - 1) / 2) p = 1
      · have hc : clsOf p D = 0 := by simp [clsOf, hp2, hdv, hs]
        rw [hc]
        simp [clsDelta, clsTau, cutC, splitF, conductorCutoff, hp2, hdv, hpd, hs]
      · have hc : clsOf p D = 1 := by simp [clsOf, hp2, hdv, hs]
        rw [hc]
        simp [clsDelta, clsTau, cutC, splitF, conductorCutoff, hp2, hdv, hpd, hs]

theorem le_maxL {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ maxL l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [maxL]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem lw_le_lmVal {p e D c : ℕ} (hp : p.Prime) (hf : Int.IsFundamentalDiscr (-(D:ℤ)))
    (ht : localType p e c) : localWeighted p e D c false ≤ (lmVal p e (clsOf p D) : ℤ) := by
  rw [lwF_eq hp, lwF_cls hp e D c hf]
  have hc : c ∈ codes p e := by
    simp only [codes, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨localType_lt ht, ht⟩
  have h1 : (lwC p e (clsOf p D) c).toNat ≤ lmVal p e (clsOf p D) :=
    le_maxL (List.mem_map_of_mem (f := fun c => (lwC p e (clsOf p D) c).toNat) hc)
  calc lwC p e (clsOf p D) c ≤ ((lwC p e (clsOf p D) c).toNat : ℤ) := Int.self_le_toNat _
    _ ≤ _ := by exact_mod_cast h1

/-- Products of nonnegative factors are monotone. -/
theorem prod_le_prod_map {α : Type*} (l : List α) (f g : α → ℤ) (h0 : ∀ a ∈ l, 0 ≤ f a)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := h0 a (by simp)
    have hl : 0 ≤ (l.map f).prod := List.prod_nonneg (by
      intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; exact h0 b (by simp [hb]))
    exact mul_le_mul (h a (by simp)) (ih (fun b hb => h0 b (by simp [hb]))
      (fun b hb => h b (by simp [hb]))) hl (le_trans ha (h a (by simp)))

/-- A sum over `toFinset` is at most the list sum, for nonnegative terms. -/
theorem sum_toFinset_le {l : List ℕ} (f : ℕ → ℤ) (h0 : ∀ a ∈ l, 0 ≤ f a) :
    ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    have ih' := ih (fun b hb => h0 b (by simp [hb]))
    have ha := h0 a (by simp)
    by_cases hm : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem hm]; linarith
    · rw [Finset.sum_insert hm]; linarith

/-- The selection-free sum. -/
def TB (n : ℕ) (fs : List (ℕ × ℕ)) : ℕ :=
  ((discGen n fs).map fun D => classBound D * (fs.map fun pe => lmVal pe.1 pe.2 (clsOf pe.1 D)).prod).sum

theorem score_le_TB {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hn : 2 ≤ n) (c : ℕ → ℕ)
    (hc : evenSelection n c) : score n c ≤ (TB n fs : ℤ) := by
  classical
  rw [ScoreSound.score_eq n hn c hc, filter_eq h]
  have hmem : ∀ D ∈ discGen n fs, Int.IsFundamentalDiscr (-(D:ℤ)) := fun D hD =>
    ((disc_mem h D).mpr hD).2
  calc _ ≤ ((discGen n fs).map fun D => (classBound D : ℤ) *
          ∏ p ∈ n.primeFactors, localWeighted p (n.factorization p) D (c p) false).sum :=
        sum_toFinset_le _ (fun D _ => mul_nonneg (by positivity) (ScoreSound.prod_nonneg n D c))
    _ ≤ ((discGen n fs).map fun D => (classBound D : ℤ) * (fs.map fun pe =>
          (lmVal pe.1 pe.2 (clsOf pe.1 D) : ℤ)).prod).sum := by
        apply sum_le_sum_map
        intro D hD
        rw [fac_prod h (fun p e => localWeighted p e D (c p) false)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply prod_le_prod_map
        · intro pe _; exact LocalPositive.lw_nonneg _ _ _ _
        · intro pe hpe
          have ht := ((fac_forall h (fun p e => localType p e (c p))).mp hc.1) pe hpe
          exact lw_le_lmVal (h.prime pe hpe) (hmem D hD) ht
    _ = (TB n fs : ℤ) := by
        unfold TB
        rw [Nat.cast_list_sum, List.map_map]
        congr 1
        apply List.map_congr_left
        intro D _
        simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_list_prod, List.map_map]
        rfl

/-- `¬ flagged` from any upper bound of `TB`. -/
theorem not_flagged_of_TB {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hn : 2 ≤ n) {B : ℕ}
    (hB : TB n fs ≤ B) (hlt : 24 * (B : ℤ) < thrF n fs) : ¬ flagged n := by
  rintro (hle | ⟨c, hsel, hge⟩)
  · rw [thr_eq h] at hle; omega
  · have := score_le_TB h hn c hsel
    rw [thr_eq h] at hge
    have : (TB n fs : ℤ) ≤ B := by exact_mod_cast hB
    omega

/-! ## Closed forms of the local maxima at primes `q > 3` -/

theorem lmTab_one {q : ℕ} (hq : 3 < q) : lmTab q 1 = [2, 2, 1] := by
  have h2 : q ≠ 2 := by omega
  have hc : codes q 1 = [0, 2, 3] := by
    simp [codes, localType, h2, oddTypes, hq, List.range_succ, List.filter]
  simp [lmTab, lmVal, hc, nCls, h2, List.range_succ, lwC, lwCore, isum, localExactF, clsDelta,
    clsTau, cutC, norms, ratioF, maxL, mobiusSign, rho]

theorem lmTab_two {q : ℕ} (hq : 3 < q) : lmTab q 2 = [q+1, q+3, 2] := by
  have h2 : q ≠ 2 := by omega
  have hc : codes q 2 = [0, 2, 3, 4] := by
    simp [codes, localType, h2, oddTypes, hq, List.range_succ, List.filter]
  simp [lmTab, lmVal, hc, nCls, h2, List.range_succ, lwC, lwCore, isum, localExactF, clsDelta,
    clsTau, cutC, norms, ratioF, maxL, mobiusSign, rho]
  omega

end Paper60.FullScanWork.Cls69
