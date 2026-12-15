import Paper60.CMBridgeWork.PrimeContraction
import TauCeti.Analysis.Normed.Ring.Ultra

/-! # Rational approximation on one side of a split prime

For a fixed embedding in a nonarchimedean field above p, one of the
two primes over p controls the norm. Modulo every power of that prime
the ordinary integers are surjective. A rational approximation can
therefore be required to be 1 modulo any prescribed integer prime to p. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {P Q : Ideal (𝓞 K)}

private theorem modEq_split_pow (hp : p.Prime) (hP : P.IsPrime) (hn : absNorm P = p)
    (hc : IsCoprime P Q) (he : span {(p : 𝓞 K)} = P * Q) (m n r : ℕ) :
    (n : 𝓞 K) - r ∈ P ^ m ↔ n ≡ r [MOD p ^ m] := by
  have h0 := absNorm_eq_zero_iff.not.mp (hn.trans_ne hp.ne_zero)
  have h := intCast_mem_prime_pow_iff P hP h0 hp Q (show 0 < 1 by decide) hc
    (by simpa using he) m ((n : ℤ) - r)
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd]
  simpa only [Int.cast_sub, Int.cast_natCast, Nat.add_sub_cancel, Nat.div_one] using h

/-- At a split prime, every integral residue modulo a prime power has a
representative in the interval from 0 to p^m - 1. -/
theorem exists_nat_mod_split_pow (hp : p.Prime) (hP : P.IsPrime) (hn : absNorm P = p)
    (hc : IsCoprime P Q) (he : span {(p : 𝓞 K)} = P * Q) (m : ℕ) (a : 𝓞 K) :
    ∃ r : ℕ, r < p ^ m ∧ a - r ∈ P ^ m := by
  let f : Fin (p ^ m) → 𝓞 K ⧸ P ^ m := fun i ↦ Ideal.Quotient.mk _ (i.val : 𝓞 K)
  have h0 := absNorm_eq_zero_iff.not.mp (hn.trans_ne hp.ne_zero)
  have : Finite (𝓞 K ⧸ P ^ m) := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero m h0)
  have hb : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · intro i j hij
      exact Fin.ext (((modEq_split_pow hp hP hn hc he m i j).mp
        (Ideal.Quotient.eq.mp hij)).eq_of_lt_of_lt i.isLt j.isLt)
    · rw [Nat.card_fin, ← absNorm_eq_natCard, map_pow, hn]
  obtain ⟨r, hr⟩ := hb.2 (Ideal.Quotient.mk _ a)
  exact ⟨r, r.isLt, Ideal.Quotient.eq.mp hr.symm⟩

/-- The extra congruence at M makes the determinant on the approximating
rational ideal explicit. The conclusion also applies at p = 2. -/
theorem exists_nat_approx_split (hp : p.Prime) (hP : P.IsPrime) (hn : absNorm P = p)
    (hc : IsCoprime P Q) (he : span {(p : 𝓞 K)} = P * Q) {M : ℕ} (hM : p.Coprime M)
    {a : 𝓞 K} (ha : a ∉ P) (m : ℕ) :
    ∃ n : ℕ, n ≠ 0 ∧ n.Coprime (M * p) ∧ n ≡ 1 [MOD M] ∧ a - n ∈ P ^ m := by
  obtain ⟨r, _, hr⟩ := exists_nat_mod_split_pow hp hP hn hc he (m+1) a
  obtain ⟨n, hnr, hnM⟩ := Nat.chineseRemainder (hM.pow_left (m+1)) r 1
  have h : a - n ∈ P ^ (m+1) := by
    rw [← Ideal.Quotient.eq]
    exact (Ideal.Quotient.eq.mpr hr).trans
      (Ideal.Quotient.eq.mpr ((modEq_split_pow hp hP hn hc he _ _ _).mpr hnr.symm))
  have hpn : ¬ p ∣ n := by
    intro hd
    apply ha
    have hh : (n : 𝓞 K) ∈ P := by
      have hle : span {(p : 𝓞 K)} ≤ P := he ▸ Ideal.mul_le_left
      exact hle (Ideal.mem_span_singleton.mpr (Nat.cast_dvd_cast hd))
    simpa using P.add_mem (Ideal.pow_le_self (Nat.succ_ne_zero m) h) hh
  have hcn : n.Coprime M := hnM.gcd_eq.trans (Nat.coprime_one_left M)
  exact ⟨n, fun e ↦ hpn (e ▸ dvd_zero _),
    hcn.mul_right (hp.coprime_iff_not_dvd.mpr hpn).symm, hnM,
    Ideal.pow_le_pow_right (Nat.le_succ m) h⟩

section Norm

variable {k : Type} [NormedField k] [IsUltrametricDist k] (t : 𝓞 K →+* k)

/-- The prime that induces the given embedding. The uniform estimate on
all powers follows from one element of norm one at the other prime. -/
def ControlsNorm (p : ℕ) (P : Ideal (𝓞 K)) : Prop :=
  ∀ (m : ℕ) (x : 𝓞 K), x ∈ P ^ m → ‖t x‖ ≤ ‖(p : k)‖ ^ m

omit [NumberField K] in
private theorem controlsNorm_of_unit (he : span {(p : 𝓞 K)} = P * Q)
    {y : 𝓞 K} (hy : y ∈ Q) (ht : 1 ≤ ‖t y‖) : ControlsNorm t p P := by
  intro m x hx
  have hm := Ideal.mul_mem_mul hx (Ideal.pow_mem_pow hy m)
  rw [← mul_pow, ← he, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  obtain ⟨z, hz⟩ := hm
  have hz' : ‖t z‖ ≤ 1 :=
    IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
      (z.isIntegral.map t.toIntAlgHom)
  calc
    ‖t x‖ ≤ ‖t x‖ * ‖t y‖ ^ m := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ht)
    _ = ‖(p : k)‖ ^ m * ‖t z‖ := by
      rw [← norm_pow, ← map_pow, ← norm_mul, ← map_mul, hz, map_mul, map_pow,
        map_natCast, norm_mul, norm_pow]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hz'

omit [NumberField K] in
/-- The place may be chosen before any approximation and independently of
the ray modulus. -/
theorem controlsNorm_or (hc : IsCoprime P Q) (he : span {(p : 𝓞 K)} = P * Q) :
    ControlsNorm t p P ∨ ControlsNorm t p Q := by
  obtain ⟨x, hx, y, hy, e⟩ := Ideal.isCoprime_iff_exists.mp hc
  have h := IsUltrametricDist.norm_add_le_max (t x) (t y)
  rw [← map_add, e, map_one, norm_one, le_max_iff] at h
  exact h.symm.imp (controlsNorm_of_unit t he hy)
    (controlsNorm_of_unit t (he.trans (mul_comm _ _)) hx)

end Norm

section Precision

variable {k : Type} [NormedField k] [IsUltrametricDist k] {ι : Type}

/-- If every accuracy is attainable by a labelling, a single labelling
attains all the identities. Each individual test should depend continuously
on the labelling, as happens for a product over finitely many prime factors. -/
theorem exists_labels_of_approx (F : (ℕ → Bool) → ι → k) (t : ι → k)
    (hF : ∀ i, Continuous fun l ↦ F l i)
    (h : ∀ ε : ℝ, 0 < ε → ∃ l, ∀ i, ‖F l i - t i‖ ≤ ε) :
    ∃ l, ∀ i, F l i = t i := by
  let E := {ε : ℝ // 0 < ε}
  let s : E → Set (ℕ → Bool) := fun ε ↦ ⋂ i, {l | ‖F l i - t i‖ ≤ ε.val}
  have hclosed (ε : E) : IsClosed (s ε) :=
    isClosed_iInter fun i ↦ isClosed_le ((hF i).sub continuous_const).norm continuous_const
  have hne (ε : E) : (s ε).Nonempty := by
    obtain ⟨l, hl⟩ := h _ ε.property
    exact ⟨l, Set.mem_iInter.mpr hl⟩
  have hm {ε δ : E} (h : ε.val ≤ δ.val) : s ε ⊆ s δ := fun _ h' ↦
    Set.mem_iInter.mpr fun i ↦ le_trans (Set.mem_iInter.mp h' i) h
  have hd : Directed (· ⊇ ·) s := fun ε δ ↦
    ⟨⟨min ε.val δ.val, lt_min ε.property δ.property⟩, hm (min_le_left _ _), hm (min_le_right _ _)⟩
  have : Nonempty E := ⟨⟨1, one_pos⟩⟩
  obtain ⟨l, hl⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    s hd hne (fun ε ↦ (hclosed ε).isCompact) hclosed
  refine ⟨l, fun i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ?_)⟩
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    rw [zero_add]
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hl ⟨ε,hε⟩) i

/-- Only residue-class dependence at each finite precision is required.
The auxiliary ideal b removes the bad primes. The exponent at the chosen
prime P and the labelling may both vary with the precision. -/
def FiniteRayPrecision (b f P : Ideal (𝓞 K)) (F : (ℕ → Bool) → 𝓞 K → k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (l : ℕ → Bool) (m : ℕ),
    ∀ a c : 𝓞 K, a ≠ 0 → span {a} ⊔ b = ⊤ → c ≠ 0 → span {c} ⊔ b = ⊤ →
      a - c ∈ f * P ^ m → ‖F l a - F l c‖ ≤ ε

/-- At the split place the rational determinant determines the infinity
type. At primes outside p one only uses the fixed finite ideal f. -/
theorem exists_labels_of_finiteRayPrecision {M : ℕ} (hp : p.Prime) (hM : p.Coprime M)
    (hP : P.IsPrime) (hn : absNorm P = p) (hc : IsCoprime P Q)
    (he : span {(p : 𝓞 K)} = P * Q) (t : 𝓞 K →+* k)
    (ht : ControlsNorm t p P) (hlt : ‖(p : k)‖ < 1)
    {f : Ideal (𝓞 K)} (hf : absNorm f ∣ M)
    (F : (ℕ → Bool) → 𝓞 K → k) (hF : ∀ a, Continuous fun l ↦ F l a)
    (hRat : ∀ l (n : ℕ), n ≠ 0 → n.Coprime (M * p) → n ≡ 1 [MOD M] → F l n = n)
    (h : FiniteRayPrecision (span {((M * p : ℕ) : 𝓞 K)}) f P F) :
    ∃ l, ∀ a : 𝓞 K, a ≠ 0 → span {a} ⊔ span {((M * p : ℕ) : 𝓞 K)} = ⊤ →
      a - 1 ∈ f → F l a = t a := by
  let b := span {((M * p : ℕ) : 𝓞 K)}
  let A := {a : 𝓞 K // a ≠ 0 ∧ span {a} ⊔ b = ⊤ ∧ a - 1 ∈ f}
  have hbp : b ≤ P := by
    unfold b
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, he]
    exact Ideal.mul_le_right.trans Ideal.mul_le_left
  have hfc : IsCoprime f P := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply absNorm_eq_one_iff.mp
    have hu := absNorm_dvd_absNorm_of_le (le_sup_left : f ≤ f ⊔ P)
    have hv := absNorm_dvd_absNorm_of_le (le_sup_right : P ≤ f ⊔ P)
    exact (hM.symm.coprime_dvd_left (hu.trans hf)).eq_one_of_dvd (hv.trans (dvd_of_eq hn))
  suffices ∃ l, ∀ a : A, F l a.val = t a.val by
    obtain ⟨l, hl⟩ := this
    exact ⟨l, fun a ha hb hf ↦ hl ⟨a, ha, hb, hf⟩⟩
  apply exists_labels_of_approx (fun l (a : A) ↦ F l a.val) (fun a ↦ t a.val) (fun a ↦ hF a.val)
  intro ε hε
  obtain ⟨l, m, hl⟩ := h ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨l, ?_⟩
  rintro ⟨a, ha, hab, haf⟩
  have hpa : a ∉ P := fun e ↦ hP.ne_top
    (top_unique (hab ▸ sup_le ((P.span_singleton_le_iff_mem).mpr e) hbp))
  obtain ⟨n, hn0, hn', hnM, han⟩ := exists_nat_approx_split hp hP hn hc he hM hpa (max m j)
  have hnf : (n : 𝓞 K) - 1 ∈ f := by
    have d := Nat.modEq_iff_dvd.mp (hnM.symm.of_dvd hf)
    have hd := f.mem_of_dvd (Int.cast_dvd_cast (α := 𝓞 K) _ _ d) (by simpa using absNorm_mem f)
    simpa using hd
  have hfp : a - n ∈ f * P ^ m := by
    rw [Ideal.mul_eq_inf_of_isCoprime hfc.pow_right]
    exact ⟨by simpa using f.sub_mem haf hnf, Ideal.pow_le_pow_right (le_max_left _ _) han⟩
  have hcn : span {(n : 𝓞 K)} ⊔ b = ⊤ := by
    apply Ideal.isCoprime_iff_sup_eq.mp
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    simpa using hn'.isCoprime.map (Int.castRingHom (𝓞 K))
  have h₁ := hl a n ha hab (Nat.cast_ne_zero.mpr hn0) hcn hfp
  rw [hRat l n hn0 hn' hnM] at h₁
  have h₂ := ht j _ (Ideal.pow_le_pow_right (le_max_right m j) han)
  rw [map_sub, map_natCast] at h₂
  change ‖F l a - t a‖ ≤ ε
  rw [← sub_sub_sub_cancel_right (F l a) (t a) (n : k)]
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg]
  exact max_le h₁ (h₂.trans hj.le)

end Precision

#print axioms exists_nat_mod_split_pow
#print axioms exists_nat_approx_split
#print axioms controlsNorm_or
#print axioms exists_labels_of_approx
#print axioms exists_labels_of_finiteRayPrecision

end Paper60.CMBridgeWork.IdealCharacters
