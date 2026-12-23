import Paper60.CMBridgeWork.IdealTuples
import Paper60.CMBridgeWork.PrimeContraction
import Paper60.CMBridgeWork.ProductUnits
import Paper60.CMBridgeWork.QuadraticPrimes
import Paper60.CMBridgeWork.TwoPrimePowers

/-! # Local conductor data in a quadratic number field

At an inert or ramified prime the second factor is the unit ideal. In the split
case the two primes may be ordered either way. All assertions include p = 2. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open LocalCharacterCount

variable {p D : ℕ}

private theorem mk_shape {t : LocalSplit} (P Q : Ideal (𝓞 K))
    (hP : P.IsPrime) (hQ : Q.IsPrime ∨ Q = 1) (hp0 : P ≠ 0) (hq0 : Q ≠ 0)
    (hc : IsCoprime P Q) (hQ' : Q = 1 → t ≠ .split)
    (hb : ∀ k, twoPrimePowers P Q (maxIndex k t) = span {((p : 𝓞 K)^k)})
    (hn : ∀ a, IsLocalIdeal t a → absNorm (twoPrimePowers P Q a) = p ^ normExp t a)
    (hu : ∀ a, IsLocalIdeal t a → Nat.card (𝓞 K ⧸ twoPrimePowers P Q a)ˣ = unitIndex p t a)
    (hz : ∀ a, IsLocalIdeal t a → ∀ z : ℤ,
      (z : 𝓞 K) ∈ twoPrimePowers P Q a ↔ ((p ^ vExp t a : ℕ) : ℤ) ∣ z) :
    Nonempty (LocalShape K p t) := by
  have hc' := Ideal.isCoprime_iff_sup_eq.mp hc
  exact ⟨{
    J := twoPrimePowers P Q
    anti := fun _ _ h ↦ Ideal.mul_mono (Ideal.pow_le_pow_right h.1) (Ideal.pow_le_pow_right h.2)
    inf := twoPrimePowers_inf P Q hp0 hq0 hc'
    sup := twoPrimePowers_sup P Q hc'
    inj := fun _ ha _ hb e ↦ twoPrimePowers_injective P Q hP hQ hp0 hq0 hc'
      (fun h ↦ Or.resolve_left ha (hQ' h)) (fun h ↦ Or.resolve_left hb (hQ' h)) e
    cover := fun _ _ _ h ↦ exists_twoPrimePowers_of_dvd P Q (.inl hP) hQ hp0 hq0
      (Ideal.dvd_iff_le.mpr h)
    base := hb
    norm := hn
    units := hu
    contraction := hz
    onto := fun _ _ h ↦ units_factor_pow_mul_surjective P Q hc h }⟩

private theorem nonzero_of_norm {P : Ideal (𝓞 K)} {m : ℕ} (hm : m ≠ 0) (h : absNorm P = m) :
    P ≠ ⊥ := by
  intro e; exact hm (h.symm.trans (absNorm_eq_zero_iff.mpr e))

theorem shape_inert (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : P.IsPrime)
    (hn : absNorm P = p^2) (he : span {(p : 𝓞 K)} = P) :
    Nonempty (LocalShape K p .inert) := by
  have h0 := nonzero_of_norm (pow_ne_zero _ hp.ne_zero) hn
  refine mk_shape P 1 hP (.inr rfl) h0 one_ne_zero isCoprime_one_right (by simp) ?_ ?_ ?_ ?_
  · intro k; simp [twoPrimePowers,maxIndex,← Ideal.span_singleton_pow,he]
  · intro a _; simp [twoPrimePowers,hn,normExp,pow_mul]
  · intro a _
    rw [twoPrimePowers_one_right,card_units_prime_pow P hP h0,hn,unitIndex]
    rw [← pow_mul,← pow_mul,show 2*(a.1-1) = 2*a.1-2 by omega]
  · intro a _ z
    rw [twoPrimePowers_one_right]
    simpa [vExp] using intCast_mem_prime_pow_iff P hP h0 hp 1
      (show 0 < 1 by decide) isCoprime_one_right (by simpa using he) a.1 z

theorem shape_ram (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : P.IsPrime)
    (hn : absNorm P = p) (he : span {(p : 𝓞 K)} = P^2) :
    Nonempty (LocalShape K p .ram) := by
  have h0 := nonzero_of_norm hp.ne_zero hn
  refine mk_shape P 1 hP (.inr rfl) h0 one_ne_zero isCoprime_one_right (by simp) ?_ ?_ ?_ ?_
  · intro k; simp [twoPrimePowers,maxIndex,← Ideal.span_singleton_pow,he,pow_mul]
  · intro a _; simp [twoPrimePowers,hn,normExp]
  · intro a _; rw [twoPrimePowers_one_right,card_units_prime_pow P hP h0,hn,unitIndex]
  · intro a _ z
    rw [twoPrimePowers_one_right]
    simpa [vExp,show a.1+2-1 = a.1+1 by omega] using
      intCast_mem_prime_pow_iff P hP h0 hp 1 (show 0 < 2 by decide)
        isCoprime_one_right (by simpa using he) a.1 z

private theorem units_norm_p (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : P.IsPrime)
    (hn : absNorm P = p) (a : ℕ) : Nat.card (𝓞 K ⧸ P^a)ˣ = (p^a).totient := by
  rw [card_units_prime_pow P hP (nonzero_of_norm hp.ne_zero hn),hn]
  cases a with
  | zero => simp
  | succ a =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.totient_prime_pow hp (Nat.succ_pos a),
      Nat.succ_sub_one,pow_succ,Nat.mul_sub,mul_one]

theorem shape_split (hp : p.Prime) (P Q : Ideal (𝓞 K)) (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hne : P ≠ Q) (hn : absNorm P = p) (hn' : absNorm Q = p) (he : span {(p : 𝓞 K)} = P*Q) :
    Nonempty (LocalShape K p .split) := by
  have h0 := nonzero_of_norm hp.ne_zero hn
  have h0' := nonzero_of_norm hp.ne_zero hn'
  have := hP.isMaximal h0
  have := hQ.isMaximal h0'
  have hc := Ideal.isCoprime_of_isMaximal hne
  refine mk_shape P Q hP (.inl hQ) h0 h0' hc (fun h ↦
    (hQ.ne_top (h.trans Ideal.one_eq_top)).elim) ?_ ?_ ?_ ?_
  · intro k; simp [twoPrimePowers,maxIndex,← Ideal.span_singleton_pow,he,mul_pow]
  · intro a _; simp [twoPrimePowers,hn,hn',normExp,pow_add]
  · intro a _
    rw [twoPrimePowers,card_units_mul_of_isCoprime _ _ hc.pow,units_norm_p hp P hP hn,
      units_norm_p hp Q hQ hn']
    rfl
  · intro a _ z
    rw [twoPrimePowers,Ideal.mul_eq_inf_of_isCoprime hc.pow,Submodule.mem_inf,
      intCast_mem_prime_pow_iff P hP h0 hp Q (show 0 < 1 by decide) hc (by simpa using he),
      intCast_mem_prime_pow_iff Q hQ h0' hp P (show 0 < 1 by decide) hc.symm
        (by simpa [mul_comm] using he)]
    simp only [vExp,Nat.add_sub_cancel,Nat.div_one]
    rcases le_total a.1 a.2 with h | h
    · rw [max_eq_right h]
      exact and_iff_right_of_imp fun e ↦ dvd_trans (Int.natCast_dvd_natCast.mpr
        (pow_dvd_pow p h)) e
    · rw [max_eq_left h]
      exact and_iff_left_of_imp fun e ↦ dvd_trans (Int.natCast_dvd_natCast.mpr
        (pow_dvd_pow p h)) e

theorem quadratic_shape (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (hp : p.Prime) :
    Nonempty (LocalShape K p (kind D p)) := by
  unfold kind
  cases ht : DimensionBridge.splitType D p with
  | inert =>
    obtain ⟨hP,hn⟩ := inert_prime_ideal hK hd hp ht
    exact shape_inert hp _ hP hn rfl
  | ram =>
    obtain ⟨P,hP,hn,he⟩ := ramified_prime_ideal hK hd hp ht
    exact shape_ram hp P hP hn he
  | split =>
    obtain ⟨P,Q,hP,hQ,hne,hn,hn',he⟩ := split_prime_ideals hK hd hp ht
    exact shape_split hp P Q hP hQ hne hn hn' he

end
end Paper60.CMBridgeWork.IdealCharacters
