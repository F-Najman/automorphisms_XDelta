import Paper60.FullScanWork.DefsSpec
import Paper60.CMScanWork.Lemma67
import Paper60.CMScanWork.OddOne
import Paper60.CMScanWork.RatioEstimate

/-! # Analytic inequalities behind the pruning rules of the Proposition 6.8 DFS

`G n = (24/π)(log n + 2)·K(n) + 7·A(n) + 6·B(n)` with multiplicative `K, A, B`.

* `G_mul_pow` : the effect of multiplying by a fresh prime power;
* `G_ext_le` : appending primes `≥ 11` never increases `G` (Lemma 6.7, `θ < 1`);
* `G_pow_le` : `G(x q^e) ≤ G(x q)` for a fresh prime `q ≥ 11` (Lemma 6.7, `θ_e ≤ θ_1`);
* `G_cutoff` : a bound for all `G(x m)` with every prime of `m` at least `Q`;
* `G_tail` : the exponent tail via `RatioEstimate` and monotonicity of `ratioBound`. -/

namespace Paper60.FullScanWork.Analytic

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs Finset Real

/-- Multiplicative function from local factors. -/
noncomputable def PF (f : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, f p (n.factorization p)

noncomputable def κf : ℕ → ℕ → ℝ := fun p e => kappa p e
noncomputable def αf : ℕ → ℕ → ℝ := fun p e => (2:ℝ) / (psiPP p e : ℝ)
noncomputable def βf : ℕ → ℕ → ℝ := fun p e => (cuspsPP p e : ℝ) / (psiPP p e : ℝ)

noncomputable def cG : ℝ := 24 / π

theorem G_eq (n : ℕ) :
    G n = cG * (Real.log n + 2) * PF κf n + 7 * PF αf n + 6 * PF βf n := rfl

theorem PF_one (f : ℕ → ℕ → ℝ) : PF f 1 = 1 := by simp [PF]

theorem PF_mul (f : ℕ → ℕ → ℝ) {a b : ℕ} (hab : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    PF f (a * b) = PF f a * PF f b := by
  unfold PF
  rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hpb : ¬ p ∣ b := fun h =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
        (Nat.Coprime.eq_one_of_dvd
          (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hab) h)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpb,
      add_zero]
  · apply prod_congr rfl
    intro p hp
    have hpa : ¬ p ∣ a := fun h =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
        (Nat.Coprime.eq_one_of_dvd
          (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hab.symm) h)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpa,
      zero_add]

theorem PF_pow (f : ℕ → ℕ → ℝ) {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) : PF f (p ^ e) = f p e := by
  unfold PF
  rw [Nat.primeFactors_prime_pow he hp, prod_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

theorem coprime_pow_of_not_dvd {q x : ℕ} (hq : q.Prime) (h : ¬ q ∣ x) (e : ℕ) :
    Nat.Coprime x (q ^ e) :=
  Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr h))

theorem log_mul_pow {x q : ℕ} (hx : 0 < x) (hq : 0 < q) (e : ℕ) :
    Real.log ((x * q ^ e : ℕ) : ℝ) = Real.log x + e * Real.log q := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

/-- Multiplying by a fresh prime power. -/
theorem G_mul_pow {x q e : ℕ} (hx : 0 < x) (hq : q.Prime) (hqx : ¬ q ∣ x) (he : e ≠ 0) :
    G (x * q ^ e) = cG * (Real.log x + 2 + e * Real.log q) * (PF κf x * kappa q e) +
      7 * (PF αf x * αf q e) + 6 * (PF βf x * βf q e) := by
  have hc := coprime_pow_of_not_dvd hq hqx e
  have h1 : x ≠ 0 := hx.ne'
  have h2 : q ^ e ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [G_eq, PF_mul _ hc h1 h2, PF_mul _ hc h1 h2, PF_mul _ hc h1 h2, PF_pow _ hq he,
    PF_pow _ hq he, PF_pow _ hq he, log_mul_pow hx hq.pos]
  simp only [κf]
  ring

/-! ### Elementary facts on the local factors -/

theorem kappa_nonneg (p e : ℕ) : 0 ≤ kappa p e := CMScanWork.Lemma67.kappa_nonneg p e

theorem psiF_pos {q : ℕ} (hq : 0 < q) (e : ℕ) : 0 < psiF q e := by
  unfold psiF; positivity

theorem psiF_succ (q e : ℕ) : psiF q (e+1) = q ^ e * (q + 1) := by
  unfold psiF; simp only [Nat.add_sub_cancel]; ring

theorem cuspsF_mul_le {q : ℕ} (hq : 1 ≤ q) {e : ℕ} (he : 1 ≤ e) :
    cuspsF q e * (q + 1) ≤ 2 * psiF q e := by
  obtain ⟨e, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [psiF_succ]
  rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
  · -- e+1 = 2m+1
    have h1 : cuspsF q (2*m+1) = 2 * q ^ m := by
      unfold cuspsF; simp only [show (2*m+1) % 2 = 1 by omega, show (2*m+1)/2 = m by omega]; simp
    rw [h1]
    have : q ^ m ≤ q ^ (2*m) := Nat.pow_le_pow_right hq (by omega)
    nlinarith
  · -- e+1 = 2m+2
    have h1 : cuspsF q (2*m+1+1) = q ^ m * (q + 1) := by
      unfold cuspsF
      simp only [show (2*m+1+1) % 2 = 0 by omega, show (2*m+1+1)/2 = m+1 by omega]
      simp only [show ¬ (2*m+1+1 = 0) by omega, ↓reduceIte, Nat.add_sub_cancel]
      simp; ring
    rw [h1]
    have h2 : q ^ (2*m+1) = q ^ m * q ^ (m+1) := by rw [← pow_add]; ring_nf
    have h3 : q ≤ q ^ (m+1) := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (m+1) := Nat.pow_le_pow_right hq (by omega)
    rw [h2]
    have h4 : q + 1 ≤ 2 * q ^ (m+1) := by omega
    have h5 : 0 ≤ q ^ m := Nat.zero_le _
    calc q ^ m * (q + 1) * (q + 1) = (q ^ m * (q+1)) * (q+1) := rfl
      _ ≤ (q ^ m * (2 * q ^ (m+1))) * (q+1) := by gcongr
      _ = 2 * (q ^ m * q ^ (m + 1) * (q + 1)) := by ring

theorem βf_eq {q : ℕ} (hq : q.Prime) (e : ℕ) : βf q e = (cuspsF q e : ℝ) / (psiF q e : ℝ) := by
  unfold βf; rw [DefsSpec.cuspsF_eq hq, DefsSpec.psiF_eq]

theorem αf_eq (q e : ℕ) : αf q e = (2:ℝ) / (psiF q e : ℝ) := rfl

theorem αf_nonneg (q e : ℕ) : 0 ≤ αf q e := by unfold αf; positivity
theorem βf_nonneg (q e : ℕ) : 0 ≤ βf q e := by unfold βf; positivity

theorem βf_le_two_div {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    βf q e ≤ 2 / ((q:ℝ) + 1) := by
  rw [βf_eq hq, div_le_div_iff₀ (by exact_mod_cast psiF_pos hq.pos e) (by positivity)]
  exact_mod_cast cuspsF_mul_le hq.one_lt.le he

theorem αf_le_two_div {q : ℕ} (hq : 0 < q) {e : ℕ} (he : 1 ≤ e) :
    αf q e ≤ 2 / ((q:ℝ) + 1) := by
  rw [αf_eq]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  obtain ⟨e, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [psiF_succ]
  have : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq
  have : (1:ℝ) ≤ (q:ℝ) ^ e := by exact_mod_cast this
  push_cast
  nlinarith

theorem αf_le_one {q : ℕ} (hq : 0 < q) {e : ℕ} (he : 1 ≤ e) : αf q e ≤ 1 := by
  refine (αf_le_two_div hq he).trans ?_
  rw [div_le_one (by positivity)]
  have : (1:ℝ) ≤ q := by exact_mod_cast hq
  linarith

theorem βf_le_one {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) : βf q e ≤ 1 :=
  (βf_le_two_div hq he).trans (by
    rw [div_le_one (by positivity)]
    have : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith)

theorem PF_nonneg {f : ℕ → ℕ → ℝ} (hf : ∀ p e, 0 ≤ f p e) (n : ℕ) : 0 ≤ PF f n :=
  prod_nonneg fun _ _ => hf _ _

theorem PFκ_nonneg (n : ℕ) : 0 ≤ PF κf n := PF_nonneg (fun p e => kappa_nonneg p e) n
theorem PFα_nonneg (n : ℕ) : 0 ≤ PF αf n := PF_nonneg αf_nonneg n
theorem PFβ_nonneg (n : ℕ) : 0 ≤ PF βf n := PF_nonneg βf_nonneg n

theorem cG_pos : 0 < cG := by unfold cG; positivity

theorem log_nat_nonneg (x : ℕ) : 0 ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hx)

theorem theta_eq (q e : ℕ) : theta q e = kappa q e * (1 + e * Real.log q / 2) := rfl

/-! ### Appending primes at least 11 -/

/-- One fresh prime power `q^e`, `q ≥ 11`, does not increase `G`. -/
theorem G_ext_step {x q e : ℕ} (hx : 0 < x) (hq : q.Prime) (h11 : 11 ≤ q) (hqx : ¬ q ∣ x)
    (he : 1 ≤ e) : G (x * q ^ e) ≤ G x := by
  rw [G_mul_pow hx hq hqx (by omega), G_eq x]
  have hθ := (CMScanWork.Lemma67.result q e hq h11 he).1
  rw [theta_eq] at hθ
  have hk := kappa_nonneg q e
  have hL := log_nat_nonneg q
  have hΛ := log_nat_nonneg x
  have he' : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have hK := PFκ_nonneg x
  have hA := PFα_nonneg x
  have hB := PFβ_nonneg x
  have hα := αf_le_one hq.pos he
  have hβ := βf_le_one hq he
  have hc := cG_pos
  have key : (Real.log x + 2 + e * Real.log q) * kappa q e ≤ Real.log x + 2 := by
    have h1 : (Real.log x + 2 + e * Real.log q) ≤ (Real.log x + 2) * (1 + e * Real.log q / 2) := by
      nlinarith [mul_nonneg he' hL, mul_nonneg hΛ (mul_nonneg he' hL)]
    calc (Real.log x + 2 + e * Real.log q) * kappa q e
        ≤ (Real.log x + 2) * (1 + e * Real.log q / 2) * kappa q e :=
          mul_le_mul_of_nonneg_right h1 hk
      _ = (Real.log x + 2) * (kappa q e * (1 + e * Real.log q / 2)) := by ring
      _ ≤ (Real.log x + 2) * 1 := mul_le_mul_of_nonneg_left hθ.le (by linarith)
      _ = Real.log x + 2 := mul_one _
  have t1 : cG * (Real.log x + 2 + e * Real.log q) * (PF κf x * kappa q e) ≤
      cG * (Real.log x + 2) * PF κf x := by
    have := mul_le_mul_of_nonneg_left key (mul_nonneg hc.le hK)
    nlinarith
  have t2 : 7 * (PF αf x * αf q e) ≤ 7 * PF αf x := by nlinarith
  have t3 : 6 * (PF βf x * βf q e) ≤ 6 * PF βf x := by nlinarith
  linarith

/-- Appending any `m` whose prime factors are all `≥ 11` does not increase `G`. -/
theorem G_ext_le : ∀ m : ℕ, 0 < m → (∀ p, p.Prime → p ∣ m → 11 ≤ p) →
    ∀ x : ℕ, 0 < x → Nat.Coprime x m → G (x * m) ≤ G x := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _ h11 x hx hco
    have hpx : ¬ p ∣ x := fun h =>
      hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
        (Nat.Coprime.coprime_dvd_left h (Nat.Coprime.coprime_dvd_right (dvd_pow_self p hn.ne') hco))
        (dvd_refl p))
    exact G_ext_step hx hp (h11 p hp (dvd_pow_self p hn.ne')) hpx hn
  | zero => intro h; omega
  | one => intro _ _ x _ _; simp
  | coprime a b ha hb hab iha ihb =>
    intro hm h11 x hx hco
    have hxa : Nat.Coprime x a := Nat.Coprime.coprime_dvd_right (dvd_mul_right a b) hco
    have hxb : Nat.Coprime x b := Nat.Coprime.coprime_dvd_right (dvd_mul_left b a) hco
    have h1 := ihb (by omega) (fun p hp hpb => h11 p hp (dvd_mul_of_dvd_right hpb a)) (x * a)
      (Nat.mul_pos hx (by omega)) (Nat.coprime_mul_iff_left.mpr ⟨hxb, hab⟩)
    have h2 := iha (by omega) (fun p hp hpa => h11 p hp (dvd_mul_of_dvd_left hpa b)) x hx hxa
    rw [← mul_assoc]
    exact h1.trans h2

theorem psiF_one (q : ℕ) : psiF q 1 = q + 1 := by unfold psiF; simp

theorem cuspsF_one (q : ℕ) : cuspsF q 1 = 2 := by unfold cuspsF; simp

theorem αf_one (q : ℕ) : αf q 1 = 2 / ((q:ℝ) + 1) := by
  rw [αf_eq, psiF_one]; push_cast; ring

theorem βf_one {q : ℕ} (hq : q.Prime) : βf q 1 = 2 / ((q:ℝ) + 1) := by
  rw [βf_eq hq, psiF_one, cuspsF_one]; push_cast; ring

/-- `G(x q^e) ≤ G(x q)` for a fresh prime `q ≥ 11`. -/
theorem G_pow_le {x q e : ℕ} (hx : 0 < x) (hq : q.Prime) (h11 : 11 ≤ q) (hqx : ¬ q ∣ x)
    (he : 1 ≤ e) : G (x * q ^ e) ≤ G (x * q ^ 1) := by
  rw [G_mul_pow hx hq hqx (by omega), G_mul_pow hx hq hqx one_ne_zero]
  have hθ := (CMScanWork.Lemma67.result q e hq h11 he).2
  rw [theta_eq, theta_eq] at hθ
  have hk := kappa_nonneg q e
  have hk1 := kappa_nonneg q 1
  have hL := log_nat_nonneg q
  have hΛ := log_nat_nonneg x
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hK := PFκ_nonneg x
  have hA := PFα_nonneg x
  have hB := PFβ_nonneg x
  have hc := cG_pos
  have hα : αf q e ≤ αf q 1 := by rw [αf_one]; exact αf_le_two_div hq.pos he
  have hβ : βf q e ≤ βf q 1 := by rw [βf_one hq]; exact βf_le_two_div hq he
  push_cast at hθ ⊢
  have hκ : kappa q e ≤ kappa q 1 := by
    have h1 : kappa q e * (1 + Real.log q / 2) ≤ kappa q e * (1 + e * Real.log q / 2) := by
      apply mul_le_mul_of_nonneg_left _ hk; nlinarith
    have h2 : kappa q e * (1 + Real.log q / 2) ≤ kappa q 1 * (1 + Real.log q / 2) := by
      simp only [one_mul] at hθ; linarith
    exact le_of_mul_le_mul_right h2 (by linarith)
  have key : (Real.log x + 2 + e * Real.log q) * kappa q e ≤
      (Real.log x + 2 + 1 * Real.log q) * kappa q 1 := by
    simp only [one_mul] at hθ ⊢
    nlinarith [mul_le_mul_of_nonneg_left hκ hΛ]
  have t1 : cG * (Real.log x + 2 + e * Real.log q) * (PF κf x * kappa q e) ≤
      cG * (Real.log x + 2 + 1 * Real.log q) * (PF κf x * kappa q 1) := by
    have := mul_le_mul_of_nonneg_left key (mul_nonneg hc.le hK)
    nlinarith
  have t2 : 7 * (PF αf x * αf q e) ≤ 7 * (PF αf x * αf q 1) := by nlinarith
  have t3 : 6 * (PF βf x * βf q e) ≤ 6 * (PF βf x * βf q 1) := by nlinarith
  linarith

/-- `κ(q,1) = (2+√q)/(q+1)` for primes `q ≥ 11`. -/
theorem kappa_one {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) :
    kappa q 1 = (2 + Real.sqrt q) / ((q:ℝ) + 1) := by
  unfold kappa
  rw [CMScanWork.OddOne.result q hq (by omega)]
  have h3 : (3:ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (11:ℝ) ≤ q := by exact_mod_cast h11
    linarith
  rw [max_eq_right (by linarith)]
  congr 1
  push_cast; simp

/-- `(Λ + log r)(2+√r)/(r+1) ≤ (Λ + log Q)(√Q+2)/Q` for `1 ≤ Q ≤ r`, `Λ ≥ 2`. -/
theorem cutoff_mono {Λ Q r : ℝ} (hΛ : 2 ≤ Λ) (hQ : 1 ≤ Q) (hQr : Q ≤ r) :
    (Λ + Real.log r) * (2 + Real.sqrt r) / (r + 1) ≤
      (Λ + Real.log Q) * (Real.sqrt Q + 2) / Q := by
  set a := Real.sqrt Q with ha
  set b := Real.sqrt r with hb
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_sqrt.mpr hQ
  have hab : a ≤ b := Real.sqrt_le_sqrt hQr
  have hQa : Q = a * a := (Real.mul_self_sqrt (by linarith)).symm
  have hrb : r = b * b := (Real.mul_self_sqrt (by linarith)).symm
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hlogQ : Real.log Q = 2 * Real.log a := by
    rw [hQa, Real.log_mul ha0.ne' ha0.ne']; ring
  have hlogr : Real.log r = 2 * Real.log b := by
    rw [hrb, Real.log_mul hb0.ne' hb0.ne']; ring
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha1
  -- log b ≤ log a + (b/a - 1)
  have hlb : Real.log b ≤ Real.log a + (b / a - 1) := by
    have : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hb0.ne' ha0.ne'] at this; linarith
  have g1 : (Λ + 2 * Real.log b) * a ≤ (Λ + 2 * Real.log a) * b := by
    have h1 : (Λ + 2 * Real.log b) * a ≤ (Λ + 2 * Real.log a + 2 * (b / a - 1)) * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha0.le
    have h2 : (Λ + 2 * Real.log a + 2 * (b / a - 1)) * a =
        (Λ + 2 * Real.log a) * a + 2 * (b - a) := by field_simp
    nlinarith
  have f1 : (Λ + 2 * Real.log b) / b ≤ (Λ + 2 * Real.log a) / a := by
    rw [div_le_div_iff₀ hb0 ha0]; linarith
  have f2 : (2 + b) / b ≤ (a + 2) / a := by
    rw [div_le_div_iff₀ hb0 ha0]; nlinarith
  have f3 : 0 ≤ (Λ + 2 * Real.log b) / b := by
    have : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
    positivity
  have f4 : 0 ≤ (Λ + 2 * Real.log a) / a := by positivity
  have hprod := mul_le_mul f1 f2 (by positivity) f4
  rw [hlogQ, hlogr]
  have hlb0 : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  calc (Λ + 2 * Real.log b) * (2 + b) / (r + 1)
      ≤ (Λ + 2 * Real.log b) * (2 + b) / r := by
        apply div_le_div_of_nonneg_left _ (by nlinarith) (by linarith)
        exact mul_nonneg (by linarith) (by linarith)
    _ = (Λ + 2 * Real.log b) / b * ((2 + b) / b) := by rw [hrb]; field_simp
    _ ≤ (Λ + 2 * Real.log a) / a * ((a + 2) / a) := hprod
    _ = (Λ + 2 * Real.log a) * (a + 2) / Q := by rw [hQa]; field_simp

/-- Analytic cutoff: every `m > 1` with all prime factors `≥ Q ≥ 11` satisfies this bound. -/
theorem G_cutoff {x Q m : ℕ} (hx : 0 < x) (h11 : 11 ≤ Q) (hm : 1 < m)
    (hmQ : ∀ p, p.Prime → p ∣ m → Q ≤ p) (hco : Nat.Coprime x m) :
    G (x * m) ≤ cG * PF κf x * (Real.log x + 2 + Real.log Q) * ((Real.sqrt Q + 2) / Q) +
      (7 * PF αf x + 6 * PF βf x) * (2 / ((Q:ℝ) + 1)) := by
  set r := m.minFac with hr
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrm : r ∣ m := Nat.minFac_dvd m
  have hQr : Q ≤ r := hmQ r hrp hrm
  have hm0 : m ≠ 0 := by omega
  set e := m.factorization r with he
  set m' := m / r ^ e with hm'
  have hdecomp : r ^ e * m' = m := Nat.ordProj_mul_ordCompl_eq_self m r
  have he1 : 1 ≤ e := hrp.factorization_pos_of_dvd hm0 hrm
  have hm'0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, mul_zero] at hdecomp; omega
    · exact h
  have hrm' : ¬ r ∣ m' := Nat.not_dvd_ordCompl hrp hm0
  have hm'm : m' ∣ m := ⟨r ^ e, by rw [← hdecomp]; ring⟩
  have hrx : ¬ r ∣ x := fun h =>
    hrp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
      (Nat.Coprime.coprime_dvd_left h (Nat.Coprime.coprime_dvd_right hrm hco)) (dvd_refl r))
  have hco' : Nat.Coprime (x * r ^ e) m' :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.coprime_dvd_right hm'm hco,
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hrp).mpr hrm')⟩
  have h1 : G (x * m) ≤ G (x * r ^ e) := by
    rw [← hdecomp, ← mul_assoc]
    exact G_ext_le m' hm'0 (fun p hp hpm => le_trans h11 (hmQ p hp (dvd_trans hpm hm'm))) _
      (Nat.mul_pos hx (pow_pos hrp.pos _)) hco'
  have h2 : G (x * r ^ e) ≤ G (x * r ^ 1) := G_pow_le hx hrp (by omega) hrx he1
  refine h1.trans (h2.trans ?_)
  rw [G_mul_pow hx hrp hrx one_ne_zero, kappa_one hrp (by omega), αf_one, βf_one hrp]
  have hK := PFκ_nonneg x
  have hA := PFα_nonneg x
  have hB := PFβ_nonneg x
  have hc := cG_pos
  have hΛ := log_nat_nonneg x
  have hQr' : (Q:ℝ) ≤ r := by exact_mod_cast hQr
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hmono := cutoff_mono (Λ := Real.log x + 2) (by linarith) hQ1 hQr'
  have hfrac : 2 / ((r:ℝ) + 1) ≤ 2 / ((Q:ℝ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  push_cast
  have e1 : cG * (Real.log x + 2 + 1 * Real.log r) * (PF κf x * ((2 + Real.sqrt r) / (r + 1))) =
      cG * PF κf x * ((Real.log x + 2 + Real.log r) * (2 + Real.sqrt r) / (r + 1)) := by ring
  have e2 : cG * PF κf x * (Real.log x + 2 + Real.log Q) * ((Real.sqrt Q + 2) / Q) =
      cG * PF κf x * ((Real.log x + 2 + Real.log Q) * (Real.sqrt Q + 2) / Q) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hmono (mul_nonneg hc.le hK)
  have h7 := mul_le_mul_of_nonneg_left hfrac hA
  have h6 := mul_le_mul_of_nonneg_left hfrac hB
  nlinarith

/-! ### The exponent tail -/

theorem ratioBound_succ_le {q e : ℕ} (hq : 11 ≤ q) (he : 2 ≤ e) :
    ratioBound q (e+1) ≤ ratioBound q e := by
  unfold ratioBound
  have hq11 : (11:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hsplit : (q:ℝ) ^ (-(((e+1 : ℕ) : ℝ) - 1) / 2) =
      (q:ℝ) ^ (-((e:ℝ) - 1) / 2) * (q:ℝ) ^ (-(1:ℝ) / 2) := by
    rw [← Real.rpow_add hqpos]; congr 1; push_cast; ring
  have hhalf : (q:ℝ) ^ (-(1:ℝ) / 2) = 1 / Real.sqrt q := by
    rw [show -(1:ℝ) / 2 = -(1/2) by ring, Real.rpow_neg hqpos.le, Real.sqrt_eq_rpow]
    simp
  rw [hsplit, hhalf]
  set X := (q:ℝ) ^ (-((e:ℝ) - 1) / 2)
  have hX : 0 ≤ X := Real.rpow_nonneg hqpos.le _
  have hs : (33/10 : ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) hqpos.le]
    have : (11:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hinv : 1 / Real.sqrt q ≤ 10 / 33 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have he' : (2:ℝ) ≤ e := by exact_mod_cast he
  have key : ((e:ℝ) + 1) * (((e:ℝ) + 1) ^ 2 + 4 * ((e:ℝ) + 1) + 1) * (1 / Real.sqrt q) ≤
      (e:ℝ) * ((e:ℝ) ^ 2 + 4 * e + 1) := by
    have hp : 0 ≤ ((e:ℝ) + 1) * (((e:ℝ) + 1) ^ 2 + 4 * ((e:ℝ) + 1) + 1) := by positivity
    calc ((e:ℝ) + 1) * (((e:ℝ) + 1) ^ 2 + 4 * ((e:ℝ) + 1) + 1) * (1 / Real.sqrt q)
        ≤ ((e:ℝ) + 1) * (((e:ℝ) + 1) ^ 2 + 4 * ((e:ℝ) + 1) + 1) * (10 / 33) :=
          mul_le_mul_of_nonneg_left hinv hp
      _ ≤ (e:ℝ) * ((e:ℝ) ^ 2 + 4 * e + 1) := by nlinarith [sq_nonneg ((e:ℝ) - 2)]
  push_cast
  have := mul_le_mul_of_nonneg_left key (show (0:ℝ) ≤ 11/10 * X by positivity)
  nlinarith

theorem ratioBound_le_of_le {q E e : ℕ} (hq : 11 ≤ q) (hE : 2 ≤ E) (he : E ≤ e) :
    ratioBound q e ≤ ratioBound q E := by
  have key : ∀ k : ℕ, ratioBound q (E + k) ≤ ratioBound q E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ratioBound_succ_le (e := E + k) hq (by omega)
      rw [show E + (k + 1) = E + k + 1 by omega]
      exact h.trans ih
  have := key (e - E)
  rwa [show E + (e - E) = e by omega] at this

/-- Exponent tail: for `e ≥ E+1 ≥ 2` the main term is controlled by `ratioBound q (E+1)·θ(q,1)`. -/
theorem G_tail {x q E e : ℕ} (hx : 0 < x) (hq : q.Prime) (h11 : 11 ≤ q) (hqx : ¬ q ∣ x)
    (hE : 1 ≤ E) (he : E + 1 ≤ e) :
    G (x * q ^ e) ≤ cG * (Real.log x + 2) * PF κf x * (ratioBound q (E+1) * theta q 1) +
      7 * (PF αf x * αf q e) + 6 * (PF βf x * βf q e) := by
  rw [G_mul_pow hx hq hqx (by omega)]
  have hk := kappa_nonneg q e
  have hL := log_nat_nonneg q
  have hΛ := log_nat_nonneg x
  have he' : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have hK := PFκ_nonneg x
  have hc := cG_pos
  have hR := CMScanWork.RatioEstimate.result q e hq h11 (by omega)
  have hmono := ratioBound_le_of_le (q := q) h11 (show 2 ≤ E + 1 by omega) he
  have hθ1 : 0 ≤ theta q 1 := CMScanWork.Lemma67.theta_nonneg q 1 (by omega)
  have h1 : (Real.log x + 2 + e * Real.log q) * kappa q e ≤ (Real.log x + 2) * theta q e := by
    rw [theta_eq]
    have : (Real.log x + 2 + e * Real.log q) ≤ (Real.log x + 2) * (1 + e * Real.log q / 2) := by
      nlinarith [mul_nonneg he' hL, mul_nonneg hΛ (mul_nonneg he' hL)]
    nlinarith
  have h2 : theta q e ≤ ratioBound q (E+1) * theta q 1 :=
    hR.trans (mul_le_mul_of_nonneg_right hmono hθ1)
  have h3 : (Real.log x + 2 + e * Real.log q) * kappa q e ≤
      (Real.log x + 2) * (ratioBound q (E+1) * theta q 1) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc.le hK)
  nlinarith

end Paper60.FullScanWork.Analytic
