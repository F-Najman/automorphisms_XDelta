import Paper60.FullScanTargets
import Paper60.FullScanWork.LocalBound69
import Paper60.FullScanWork.ClassBound69
import Paper60.FullScanWork.Disc69
import Paper60.SectionSixClassNumbers.Lemma65
import Paper60.CMScanWork.DyadicValues

/-! # Uniform69: the uniform bound of Section 6.2 (`G(n) < 1` ⇒ the numerical criterion)

`uniform : n ≠ 0 → G n < 1 → (local types) → 24 · paperScore n c < threshold12 n`.

This is the paper's derivation of `G(N)` (display before Lemma 6.6), for the *displayed*
`B(χ)` (`paperScore`, exact field class numbers `#primitiveReducedForms D`):
* `h(-D) ≤ √D (log D + 2)/π ≤ √D (log n + 2)/π` (Lemma 6.5, `SectionSixClassNumbers.lemma65`);
* `E_p ≤ L_p` (`LocalBound69.lw_le_localSum`) and `√(p^{v_p D}) E_p ≤ gLoc p e c (v_p D)`
  (`local_le`), where `gLoc` collects the inner terms of `Λ_p(e)` for the local type `c`
  (both conductor-eight characters at `δ = 3` via the `max`);
* `D ↦ (v_p D)_p` is injective, so `∑_D ∏_p gLoc ≤ ∏_p ∑_δ gLoc ≤ ∏_p Λ_p(e)` (`sum_prod_le`);
* `ν₂, ν₃ ≤ 2^{ω(n)}` and `ψ = ∏ ψ(p^e)`; multiplying `G(n) < 1` by `ψ(n)`.
No parity hypothesis is needed here. -/

namespace Paper60.FullScanWork.Uniform69

open Paper60.CMScanSpec Paper60.FullScanSpec Finset TauCeti

/-- The inner terms of `Λ_p(e)` for the local type `c`, by valuation `δ = v_p(D)` (with the
weight `p^{δ/2}`). -/
noncomputable def gLoc (p e c δ : ℕ) : ℝ :=
  if p = 2 then
    (if δ = 0 then (unram 2 e (condTwo (c%2) (c/2)) : ℝ)
     else if δ = 2 then 2 * (localSum 2 e 2 .ram (condTwo ((c%2+1)%2) (c/2)) : ℝ)
     else if δ = 3 then Real.sqrt 8 * max (localSum 2 e 3 .ram (twistEight (c%2) (c/2) 0) : ℝ)
        (localSum 2 e 3 .ram (twistEight (c%2) (c/2) 1) : ℝ)
     else 0)
  else
    (if δ = 0 then (unram p e (c/2) : ℝ)
     else if δ = 1 then
       Real.sqrt p * (localSum p e 1 .ram (if c%2 = 1 then 0 else max (c/2) 1) : ℝ)
     else 0)

theorem gLoc_nonneg (p e c δ : ℕ) : 0 ≤ gLoc p e c δ := by
  unfold gLoc
  split_ifs <;> first | positivity | exact mul_nonneg (by positivity) (le_max_of_le_left (by positivity))

theorem sum_range_extendR {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → f x = 0) : ∑ x ∈ range a, f x = ∑ x ∈ range b, f x := by
  refine Finset.sum_subset (range_subset_range.mpr hab) fun x hx hx' => ?_
  rw [mem_range] at hx hx'
  exact h x (by omega) hx

theorem gLoc_high (p e c δ : ℕ) (h : 4 ≤ δ) : gLoc p e c δ = 0 := by
  unfold gLoc
  simp [show δ ≠ 0 by omega, show δ ≠ 1 by omega, show δ ≠ 2 by omega, show δ ≠ 3 by omega]

theorem sum4 (f : ℕ → ℝ) (e : ℕ) (he : 1 ≤ e) (hf : ∀ δ, 4 ≤ δ → f δ = 0) :
    ∑ δ ∈ range (e+1), f δ =
      f 0 + f 1 + (if 2 ≤ e then f 2 else 0) + (if 3 ≤ e then f 3 else 0) := by
  have hcase : e = 1 ∨ e = 2 ∨ 3 ≤ e := by omega
  rcases hcase with rfl | rfl | h3
  · simp [sum_range_succ]
  · simp [sum_range_succ]
  · rw [← sum_range_extendR (a := 4) (by omega) (fun x hx _ => hf x hx)]
    simp [sum_range_succ, h3, show 2 ≤ e by omega]

theorem sum_gLoc (p e c : ℕ) (he : 1 ≤ e) :
    ∑ δ ∈ range (e+1), gLoc p e c δ =
      if p = 2 then twoTerm e (c%2) (c/2) else oddTerm p e (c/2) (decide (c%2 = 1)) := by
  rw [sum4 _ e he (gLoc_high p e c)]
  by_cases hp : p = 2
  · subst hp
    simp only [gLoc, twoTerm, ite_true]
    simp only [show (1:ℕ) ≠ 0 by omega, show (1:ℕ) ≠ 2 by omega, show (1:ℕ) ≠ 3 by omega,
      show (2:ℕ) ≠ 0 by omega, show (3:ℕ) ≠ 0 by omega, show (3:ℕ) ≠ 2 by omega,
      ite_false, ite_true, add_zero, Nat.cast_max]
  · simp only [gLoc, oddTerm, hp, ite_false, ite_true]
    simp only [show (1:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega,
      show (3:ℕ) ≠ 0 by omega, show (3:ℕ) ≠ 1 by omega, ite_false, ite_true, ite_self, add_zero]
    congr 2
    by_cases hc : c % 2 = 1 <;> simp [hc]

theorem sum_gLoc_le_lam {p e c : ℕ} (he : 1 ≤ e) (ht : localType p e c) :
    ∑ δ ∈ range (e+1), gLoc p e c δ ≤ lam p e := by
  rw [sum_gLoc p e c he]
  unfold localType at ht
  unfold lam
  by_cases hp : p = 2
  · rw [if_pos hp] at ht ⊢
    rw [if_pos hp]
    have hm : twoTerm e (c%2) (c/2) ∈ (twoTypes e).map (fun t => twoTerm e t.1 t.2) :=
      List.mem_map.mpr ⟨_, ht, rfl⟩
    exact CMScanWork.DyadicValues.le_foldr_max _ _ hm
  · rw [if_neg hp] at ht ⊢
    rw [if_neg hp]
    have hm : oddTerm p e (c/2) (decide (c%2 = 1)) ∈
        (oddTypes p e).map (fun t => oddTerm p e t.1 t.2) :=
      List.mem_map.mpr ⟨_, ht, rfl⟩
    exact CMScanWork.DyadicValues.le_foldr_max _ _ hm

theorem sum_gLoc_nonneg (p e c : ℕ) : 0 ≤ ∑ δ ∈ range (e+1), gLoc p e c δ :=
  sum_nonneg fun _ _ => gLoc_nonneg _ _ _ _

/-! ### The local inequality `√(p^{v_p D}) E_p ≤ gLoc` -/

theorem fact_two_pow_mul {p k d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : d ≠ 0) :
    (2^k * d).factorization p = d.factorization p := by
  rw [Nat.factorization_mul (by positivity) hd, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, Nat.prime_two.factorization, Finsupp.single_apply]
  simp [Ne.symm hp2]

theorem fact_two_odd {k d : ℕ} (hd : Odd d) : (2^k * d).factorization 2 = k := by
  rw [Nat.factorization_mul (by positivity) (by rintro rfl; simp at hd), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
    Nat.factorization_eq_zero_of_not_dvd (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])]
  simp

theorem unram_ge (p e s : ℕ) (t : Splitting) (ht : t ≠ .ram) :
    (localSum p e 0 t s : ℝ) ≤ unram p e s := by
  unfold unram
  cases t with
  | split => exact_mod_cast le_max_left _ _
  | inert => exact_mod_cast le_max_right _ _
  | ram => exact absurd rfl ht

theorem lwR_le {p : ℕ} (hp : p.Prime) (e D c : ℕ) :
    (localWeighted p e D c false : ℝ) ≤
      (localSum p e (D.factorization p) (splitAt p D) (conductorCutoff p D c) : ℝ) := by
  exact_mod_cast LocalBound69.lw_le_localSum hp e D c

theorem lwR_nonneg (p e D c : ℕ) : 0 ≤ (localWeighted p e D c false : ℝ) := by
  exact_mod_cast LocalPositive.lw_nonneg p e D c

theorem local_le {p e D c : ℕ} (hp : p.Prime) (hf : Int.IsFundamentalDiscr (-(D:ℤ))) :
    Real.sqrt ((p:ℝ) ^ D.factorization p) * (localWeighted p e D c false : ℝ) ≤
      gLoc p e c (D.factorization p) := by
  obtain ⟨d, hodd, hsq, hD⟩ := (Disc69.fund_iff D).mp hf
  have hd0 : d ≠ 0 := by rintro rfl; simp at hodd
  have hlw := lwR_le hp e D c
  have hnn := lwR_nonneg p e D c
  by_cases hp2 : p = 2
  · subst hp2
    rcases hD with ⟨rfl, h3⟩ | ⟨rfl, h1⟩ | rfl
    · have hv : D.factorization 2 = 0 := by
        simpa using fact_two_odd (k := 0) hodd
      have hnd : ¬ 2 ∣ D := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
      have hsp : splitAt 2 D ≠ .ram := by unfold splitAt; simp [hnd]; split_ifs <;> simp
      have hcut : conductorCutoff 2 D c = condTwo (c%2) (c/2) := by
        unfold conductorCutoff
        have h8 : D % 8 ≠ 0 := by intro h; exact hnd (by omega)
        have h4 : D % 4 ≠ 0 := by intro h; exact hnd (by omega)
        simp [h8, h4]
      rw [hv] at hlw ⊢
      rw [hcut] at hlw
      simp only [pow_zero, Real.sqrt_one, one_mul, gLoc, ite_true]
      exact hlw.trans (unram_ge _ _ _ _ hsp)
    · have hv : (4*d).factorization 2 = 2 := by
        simpa using fact_two_odd (k := 2) hodd
      have h2d : 2 ∣ 4*d := ⟨2*d, by ring⟩
      have hsp : splitAt 2 (4*d) = .ram := by unfold splitAt; simp [h2d]
      have hcut : conductorCutoff 2 (4*d) c = condTwo ((c%2+1)%2) (c/2) := by
        unfold conductorCutoff
        have h8 : (4*d) % 8 ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
        simp [h8]
      rw [hv] at hlw ⊢
      rw [hcut, hsp] at hlw
      have hs : Real.sqrt (((2:ℕ):ℝ)^2) = 2 := by
        push_cast; rw [Real.sqrt_sq (by norm_num)]
      rw [hs]
      simp only [gLoc, ite_true, show (2:ℕ) ≠ 0 by omega, ite_false]
      exact mul_le_mul_of_nonneg_left hlw (by norm_num)
    · have hv : (8*d).factorization 2 = 3 := by
        simpa using fact_two_odd (k := 3) hodd
      have h2d : 2 ∣ 8*d := ⟨4*d, by ring⟩
      have hsp : splitAt 2 (8*d) = .ram := by unfold splitAt; simp [h2d]
      have hcut : conductorCutoff 2 (8*d) c = twistEight (c%2) (c/2)
          (if 8*d/8%4 = 1 then 1 else 0) := by
        unfold conductorCutoff; simp
      rw [hv] at hlw ⊢
      rw [hcut, hsp] at hlw
      have hs : Real.sqrt (((2:ℕ):ℝ)^3) = Real.sqrt 8 := by norm_num
      rw [hs]
      simp only [gLoc, ite_true, show (3:ℕ) ≠ 0 by omega, show (3:ℕ) ≠ 2 by omega, ite_false]
      refine mul_le_mul_of_nonneg_left (hlw.trans ?_) (Real.sqrt_nonneg _)
      split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _
  · have hv1 : D.factorization p ≤ 1 := by
      have : D.factorization p = d.factorization p := by
        rcases hD with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl
        · rfl
        · simpa using fact_two_pow_mul (k := 2) hp hp2 hd0
        · simpa using fact_two_pow_mul (k := 3) hp hp2 hd0
      rw [this]; exact hsq.natFactorization_le_one p
    have hD0 : D ≠ 0 := by
      rcases hD with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl <;> omega
    by_cases hpD : p ∣ D
    · have hv : D.factorization p = 1 := by
        have := (hp.dvd_iff_one_le_factorization hD0).mp hpD
        omega
      have hsp : splitAt p D = .ram := by unfold splitAt; simp [hpD]
      have hcut : conductorCutoff p D c = (if c%2 = 1 then 0 else max (c/2) 1) := by
        unfold conductorCutoff; simp [hp2, hpD]
      rw [hv] at hlw ⊢
      rw [hcut, hsp] at hlw
      simp only [pow_one, gLoc, hp2, ite_false, ite_true, show (1:ℕ) ≠ 0 by omega]
      exact mul_le_mul_of_nonneg_left hlw (Real.sqrt_nonneg _)
    · have hv : D.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpD
      have hsp : splitAt p D ≠ .ram := by unfold splitAt; simp [hpD, hp2]; split_ifs <;> simp
      have hcut : conductorCutoff p D c = c/2 := by
        unfold conductorCutoff; simp [hp2, hpD]
      rw [hv] at hlw ⊢
      rw [hcut] at hlw
      simp only [pow_zero, Real.sqrt_one, one_mul, gLoc, hp2, ite_false, ite_true]
      exact hlw.trans (unram_ge _ _ _ _ hsp)

/-! ### Summing over discriminants -/

theorem sum_prod_le {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (hS : ∀ D ∈ S, D ∣ n)
    (g : ℕ → ℕ → ℝ) (hg : ∀ p k, 0 ≤ g p k) :
    ∑ D ∈ S, ∏ p ∈ n.primeFactors, g p (D.factorization p) ≤
      ∏ p ∈ n.primeFactors, ∑ k ∈ range (n.factorization p + 1), g p k := by
  classical
  rw [Finset.prod_sum]
  let φ : ℕ → (∀ a ∈ n.primeFactors, ℕ) := fun D a _ => D.factorization a
  have hφ : ∀ D ∈ S, φ D ∈ n.primeFactors.pi (fun p => range (n.factorization p + 1)) := by
    intro D hD
    rw [Finset.mem_pi]
    intro a _
    rw [mem_range, Nat.lt_succ_iff]
    have hD0 : D ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd (hS 0 hD))
    exact (Nat.factorization_le_iff_dvd hD0 hn).mpr (hS D hD) a
  have hinj : Set.InjOn φ S := by
    intro D hD D' hD' h
    have hD0 : D ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd (hS 0 hD))
    have hD0' : D' ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd (hS 0 hD'))
    refine Nat.eq_of_factorization_eq hD0 hD0' fun p => ?_
    by_cases hp : p ∈ n.primeFactors
    · exact congrFun (congrFun h p) hp
    · have h1 := (Nat.factorization_le_iff_dvd hD0 hn).mpr (hS D hD) p
      have h2 := (Nat.factorization_le_iff_dvd hD0' hn).mpr (hS D' hD') p
      have h0 : n.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      omega
  calc ∑ D ∈ S, ∏ p ∈ n.primeFactors, g p (D.factorization p)
      = ∑ D ∈ S, ∏ x ∈ n.primeFactors.attach, g x.val (φ D x.val x.property) := by
        refine sum_congr rfl fun D _ => ?_
        exact (Finset.prod_attach n.primeFactors (fun p => g p (D.factorization p))).symm
    _ = ∑ y ∈ S.image φ, ∏ x ∈ n.primeFactors.attach, g x.val (y x.val x.property) :=
        (Finset.sum_image (f := fun y => ∏ x ∈ n.primeFactors.attach,
          g x.val (y x.val x.property)) hinj).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
          prod_nonneg fun _ _ => hg _ _
        intro y hy
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hy
        exact hφ D hD

theorem sqrt_D {n D : ℕ} (hn : n ≠ 0) (hDn : D ∣ n) :
    Real.sqrt D = ∏ p ∈ n.primeFactors, Real.sqrt ((p:ℝ) ^ D.factorization p) := by
  have hD0 : D ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hDn)
  have hprod : D = ∏ p ∈ n.primeFactors, p ^ D.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hD0]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_subset (Nat.primeFactors_mono hDn hn) fun p _ hp => ?_
    rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hp (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors ‹_›, h, hD0⟩)), pow_zero]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity)]
  congr 1
  conv_lhs => rw [hprod]
  push_cast
  rfl

theorem h_le {D : ℕ} (hD0 : 0 < D) (hf : Int.IsFundamentalDiscr (-(D:ℤ))) :
    ((primitiveReducedForms D).card : ℝ) ≤ Real.sqrt D * (Real.log D + 2) / Real.pi := by
  obtain ⟨m, _, hdisc⟩ := ClassBound69.exists_field D hf
  obtain ⟨hK, hTC⟩ := ClassBound69.kn_facts m
  have h := SectionSixClassNumbers.lemma65.{0} (ClassBound69.Kn m) hK D hD0 hdisc
  rw [BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdisc] at h
  exact h

/-! ### The displayed score against `Λ` -/

/-- `B(χ) ≤ (log n + 2)/π · ∏_p Λ_p(e_p)` for every selection of local types (eq. (6.1)). -/
theorem paperScore_le {n : ℕ} (hn : n ≠ 0) (c : ℕ → ℕ)
    (hc : ∀ p ∈ n.primeFactors, localType p (n.factorization p) (c p)) :
    (paperScore n c : ℝ) ≤
      (Real.log n + 2) / Real.pi * ∏ p ∈ n.primeFactors, lam p (n.factorization p) := by
  classical
  set S := n.divisors.filter (fun D : ℕ => Int.IsFundamentalDiscr (-(D:ℤ))) with hS
  have hSd : ∀ D ∈ S, D ∣ n := fun D hD => Nat.dvd_of_mem_divisors (mem_filter.mp hD).1
  have hps : (paperScore n c : ℝ) = ∑ D ∈ S, ((primitiveReducedForms D).card : ℝ) *
      ∏ p ∈ n.primeFactors, (localWeighted p (n.factorization p) D (c p) false : ℝ) := by
    unfold paperScore
    push_cast
    rfl
  have hL : 0 ≤ (Real.log n + 2) / Real.pi := by
    have := Real.log_natCast_nonneg n
    have := Real.pi_pos
    positivity
  rw [hps]
  calc ∑ D ∈ S, ((primitiveReducedForms D).card : ℝ) *
        ∏ p ∈ n.primeFactors, (localWeighted p (n.factorization p) D (c p) false : ℝ)
      ≤ ∑ D ∈ S, (Real.log n + 2) / Real.pi *
          ∏ p ∈ n.primeFactors, gLoc p (n.factorization p) (c p) (D.factorization p) := by
        refine sum_le_sum fun D hD => ?_
        have hDn := hSd D hD
        have hf := (mem_filter.mp hD).2
        have hD0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hDn))
        have hP : 0 ≤ ∏ p ∈ n.primeFactors,
            (localWeighted p (n.factorization p) D (c p) false : ℝ) :=
          prod_nonneg fun _ _ => lwR_nonneg _ _ _ _
        have hDle : D ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hDn
        have hlog : Real.log D ≤ Real.log n :=
          Real.log_le_log (by exact_mod_cast hD0) (by exact_mod_cast hDle)
        have hh : ((primitiveReducedForms D).card : ℝ) ≤
            Real.sqrt D * ((Real.log n + 2) / Real.pi) := by
          refine (h_le hD0 hf).trans ?_
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
        calc ((primitiveReducedForms D).card : ℝ) *
              ∏ p ∈ n.primeFactors, (localWeighted p (n.factorization p) D (c p) false : ℝ)
            ≤ Real.sqrt D * ((Real.log n + 2) / Real.pi) *
              ∏ p ∈ n.primeFactors, (localWeighted p (n.factorization p) D (c p) false : ℝ) :=
              mul_le_mul_of_nonneg_right hh hP
          _ = (Real.log n + 2) / Real.pi * ∏ p ∈ n.primeFactors,
              (Real.sqrt ((p:ℝ) ^ D.factorization p) *
                (localWeighted p (n.factorization p) D (c p) false : ℝ)) := by
              rw [prod_mul_distrib, ← sqrt_D hn hDn]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ hL
              refine Finset.prod_le_prod₀ (fun p _ => mul_nonneg (Real.sqrt_nonneg _)
                (lwR_nonneg _ _ _ _)) fun p hp => ?_
              exact local_le (Nat.prime_of_mem_primeFactors hp) hf
    _ = (Real.log n + 2) / Real.pi * ∑ D ∈ S,
          ∏ p ∈ n.primeFactors, gLoc p (n.factorization p) (c p) (D.factorization p) := by
        rw [mul_sum]
    _ ≤ (Real.log n + 2) / Real.pi * ∏ p ∈ n.primeFactors,
          ∑ k ∈ range (n.factorization p + 1), gLoc p (n.factorization p) (c p) k := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        exact sum_prod_le hn S hSd (fun p k => gLoc p (n.factorization p) (c p) k)
          (fun _ _ => gLoc_nonneg _ _ _ _)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        refine Finset.prod_le_prod₀ (fun p _ => sum_gLoc_nonneg _ _ _) fun p hp => ?_
        have he : 1 ≤ n.factorization p :=
          (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hn |>.mp
            (Nat.dvd_of_mem_primeFactors hp)
        exact sum_gLoc_le_lam he (hc p hp)

/-! ### The genus side and `G(n) < 1` -/

theorem psi_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (Levels.psi n : ℝ) = ∏ p ∈ n.primeFactors, (psiPP p (n.factorization p) : ℝ) := by
  unfold Levels.psi
  push_cast
  refine prod_congr rfl fun p hp => ?_
  have he : 1 ≤ n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hn |>.mp
      (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ : ∃ k, n.factorization p = k + 1 := ⟨_, (Nat.sub_add_cancel he).symm⟩
  unfold psiPP
  rw [hk]
  push_cast
  ring

/-- `ν₂, ν₃ ≤ 2^{ω(n)}`, so `threshold12 n ≥ ψ(n) - 7·2^{ω(n)} - 6 ν∞`. -/
theorem thr_ge (n : ℕ) :
    (Levels.psi n : ℤ) - 7 * ∏ p ∈ n.primeFactors, (2:ℤ) -
      6 * ∏ p ∈ n.primeFactors, (cuspsPP p (n.factorization p) : ℤ) ≤ threshold12 n := by
  have h2 : (if 4 ∣ n then 0 else ∏ p ∈ n.primeFactors,
      if p = 2 then 1 else if p % 4 = 1 then 2 else 0) ≤ ∏ p ∈ n.primeFactors, (2:ℕ) := by
    split_ifs
    · exact Nat.zero_le _
    · exact Finset.prod_le_prod fun p _ => by split_ifs <;> omega
  have h3 : (if 9 ∣ n then 0 else ∏ p ∈ n.primeFactors,
      if p = 3 then 1 else if p % 3 = 1 then 2 else 0) ≤ ∏ p ∈ n.primeFactors, (2:ℕ) := by
    split_ifs
    · exact Nat.zero_le _
    · exact Finset.prod_le_prod fun p _ => by split_ifs <;> omega
  have h2' : (((if 4 ∣ n then 0 else ∏ p ∈ n.primeFactors,
      if p = 2 then 1 else if p % 4 = 1 then 2 else 0 : ℕ)) : ℤ) ≤
      ((∏ p ∈ n.primeFactors, (2:ℕ) : ℕ) : ℤ) := by exact_mod_cast h2
  have h3' : (((if 9 ∣ n then 0 else ∏ p ∈ n.primeFactors,
      if p = 3 then 1 else if p % 3 = 1 then 2 else 0 : ℕ)) : ℤ) ≤
      ((∏ p ∈ n.primeFactors, (2:ℕ) : ℕ) : ℤ) := by exact_mod_cast h3
  unfold threshold12
  dsimp only
  push_cast at h2' h3' ⊢
  linarith

/-- **Uniform bound.** If `G(n) < 1` then `24 B(χ) < 12 (g(X₀(n)) - 1)` for every selection of
local types (in particular for every even character). -/
theorem uniform {n : ℕ} (hn : n ≠ 0) (hG : G n < 1) (c : ℕ → ℕ)
    (hc : ∀ p ∈ n.primeFactors, localType p (n.factorization p) (c p)) :
    24 * paperScore n c < threshold12 n := by
  have hψpos : ∀ p ∈ n.primeFactors, (0:ℝ) < (psiPP p (n.factorization p) : ℝ) := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    unfold psiPP; positivity
  have hΨ : 0 < ∏ p ∈ n.primeFactors, (psiPP p (n.factorization p) : ℝ) := prod_pos hψpos
  have hk : ∏ p ∈ n.primeFactors, kappa p (n.factorization p) =
      (∏ p ∈ n.primeFactors, lam p (n.factorization p)) /
        ∏ p ∈ n.primeFactors, (psiPP p (n.factorization p) : ℝ) := by
    rw [← prod_div_distrib]; rfl
  have ha : ∏ p ∈ n.primeFactors, (2:ℝ) / (psiPP p (n.factorization p) : ℝ) =
      (∏ p ∈ n.primeFactors, (2:ℝ)) /
        ∏ p ∈ n.primeFactors, (psiPP p (n.factorization p) : ℝ) := prod_div_distrib _ _
  have hb : ∏ p ∈ n.primeFactors,
      (cuspsPP p (n.factorization p) : ℝ) / (psiPP p (n.factorization p) : ℝ) =
      (∏ p ∈ n.primeFactors, (cuspsPP p (n.factorization p) : ℝ)) /
        ∏ p ∈ n.primeFactors, (psiPP p (n.factorization p) : ℝ) := prod_div_distrib _ _
  have hGΨ : G n * ∏ p ∈ n.primeFactors, (psiPP p (n.factorization p) : ℝ) =
      24 / Real.pi * (Real.log n + 2) * ∏ p ∈ n.primeFactors, lam p (n.factorization p) +
      7 * ∏ p ∈ n.primeFactors, (2:ℝ) +
      6 * ∏ p ∈ n.primeFactors, (cuspsPP p (n.factorization p) : ℝ) := by
    unfold G
    rw [hk, ha, hb]
    field_simp
  have h1 : G n * ∏ p ∈ n.primeFactors, (psiPP p (n.factorization p) : ℝ) <
      ∏ p ∈ n.primeFactors, (psiPP p (n.factorization p) : ℝ) :=
    mul_lt_of_lt_one_left hΨ hG
  have hps := paperScore_le hn c hc
  have hthr := (Int.cast_le (R := ℝ)).mpr (thr_ge n)
  push_cast at hthr
  rw [psi_eq_prod hn] at hthr
  have hR : ((24 * paperScore n c : ℤ) : ℝ) < (threshold12 n : ℝ) := by
    push_cast
    have e : 24 * ((Real.log n + 2) / Real.pi *
        ∏ p ∈ n.primeFactors, lam p (n.factorization p)) =
        24 / Real.pi * (Real.log n + 2) * ∏ p ∈ n.primeFactors, lam p (n.factorization p) := by
      ring
    linarith
  exact_mod_cast hR

end Paper60.FullScanWork.Uniform69
