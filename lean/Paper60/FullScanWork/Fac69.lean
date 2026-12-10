import Paper60.FullScanTargets
import Paper60.FullScanWork.FixedPoint

/-! # Factorization certificates for the Proposition 6.9 scan

`FacOK n fs` : `fs = [(p₁,e₁), …]` with strictly increasing primes, positive exponents and
`n = ∏ pᵢ^eᵢ`.  Under `FacOK`, products and sums over `n.primeFactors` evaluated at
`n.factorization p` become list products over `fs` (`fac_prod`, `fac_sum`).
`facB` is a kernel-checkable Boolean version (`facB_sound`). -/

namespace Paper60.FullScanWork.Fac69

open Paper60.FullScanWork.Checker Paper60.FullScanWork.FixedPoint

def FacOK (n : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  (fs.map Prod.fst).Pairwise (· < ·) ∧ (∀ pe ∈ fs, pe.1.Prime ∧ 1 ≤ pe.2) ∧
    n = (fs.map fun pe => pe.1 ^ pe.2).prod

theorem facOK_nil : FacOK 1 [] := by simp [FacOK]

theorem facOK_cons {n p e : ℕ} {fs : List (ℕ × ℕ)} :
    FacOK n ((p, e) :: fs) ↔ (∀ q ∈ fs.map Prod.fst, p < q) ∧ p.Prime ∧ 1 ≤ e ∧
      ∃ m, FacOK m fs ∧ n = p ^ e * m := by
  simp only [FacOK, List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
    List.prod_cons]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    exact ⟨h1, h3.1, h3.2, _, ⟨h2, h4, rfl⟩, h5⟩
  · rintro ⟨h1, h3, h3', m, ⟨h2, h4, rfl⟩, h5⟩
    exact ⟨⟨h1, h2⟩, ⟨⟨h3, h3'⟩, h4⟩, h5⟩

theorem FacOK.pos {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) : 0 < n := by
  induction fs generalizing n with
  | nil => simp [FacOK] at h; omega
  | cons pe fs ih =>
    obtain ⟨p, e⟩ := pe
    obtain ⟨-, hp, -, m, hm, rfl⟩ := facOK_cons.mp h
    exact Nat.mul_pos (pow_pos hp.pos _) (ih hm)

theorem FacOK.not_dvd {m p : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK m fs) (hp : p.Prime)
    (hlt : ∀ q ∈ fs.map Prod.fst, p < q) : ¬ p ∣ m := by
  induction fs generalizing m with
  | nil => simp [FacOK] at h; subst h; exact hp.not_dvd_one
  | cons pe fs ih =>
    obtain ⟨q, e⟩ := pe
    obtain ⟨-, hq, -, m', hm', rfl⟩ := facOK_cons.mp h
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hlt
    intro hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1); omega
    · exact ih hm' hlt.2 h1

theorem FacOK.primeFactors {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) :
    n.primeFactors = (fs.map Prod.fst).toFinset := by
  induction fs generalizing n with
  | nil => simp [FacOK] at h; subst h; simp
  | cons pe fs ih =>
    obtain ⟨p, e⟩ := pe
    obtain ⟨-, hp, he, m, hm, rfl⟩ := facOK_cons.mp h
    rw [Nat.primeFactors_mul (pow_pos hp.pos _).ne' hm.pos.ne', Nat.primeFactors_prime_pow
      (by omega) hp, ih hm]
    ext q; simp

theorem FacOK.factorization {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) :
    ∀ pe ∈ fs, n.factorization pe.1 = pe.2 := by
  induction fs generalizing n with
  | nil => simp
  | cons pe fs ih =>
    obtain ⟨p, e⟩ := pe
    obtain ⟨hlt, hp, he, m, hm, rfl⟩ := facOK_cons.mp h
    have hm0 := hm.pos
    rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hm0.ne', hp.factorization_pow]
    intro qe hqe
    simp only [List.mem_cons] at hqe
    rcases hqe with rfl | hqe
    · simp [Nat.factorization_eq_zero_of_not_dvd (hm.not_dvd hp hlt)]
    · have hq : p < qe.1 := hlt _ (List.mem_map_of_mem hqe)
      simp [hq.ne, ih hm qe hqe]

theorem FacOK.nodup {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) :
    (fs.map Prod.fst).Nodup :=
  h.1.imp (fun h => ne_of_lt h)

theorem fac_prod {M : Type*} [CommMonoid M] {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs)
    (f : ℕ → ℕ → M) :
    ∏ p ∈ n.primeFactors, f p (n.factorization p) = (fs.map fun pe => f pe.1 pe.2).prod := by
  rw [h.primeFactors, List.prod_toFinset _ h.nodup, List.map_map]
  congr 1
  apply List.map_congr_left
  intro pe hpe
  simp [h.factorization pe hpe]

theorem fac_sum {M : Type*} [AddCommMonoid M] {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs)
    (f : ℕ → ℕ → M) :
    ∑ p ∈ n.primeFactors, f p (n.factorization p) = (fs.map fun pe => f pe.1 pe.2).sum := by
  rw [h.primeFactors, List.sum_toFinset _ h.nodup, List.map_map]
  congr 1
  apply List.map_congr_left
  intro pe hpe
  simp [h.factorization pe hpe]

theorem fac_forall {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (P : ℕ → ℕ → Prop) :
    (∀ p ∈ n.primeFactors, P p (n.factorization p)) ↔ ∀ pe ∈ fs, P pe.1 pe.2 := by
  rw [h.primeFactors]
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · intro H pe hpe
    have := H pe.1 ⟨pe, hpe, rfl⟩
    rwa [h.factorization pe hpe] at this
  · rintro H p ⟨pe, hpe, rfl⟩
    rw [h.factorization pe hpe]; exact H pe hpe

theorem FacOK.prime {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) :
    ∀ pe ∈ fs, pe.1.Prime := fun pe hpe => (h.2.1 pe hpe).1

/-! ## Boolean check -/

def primeB (p : ℕ) : Bool := p == 2 || isPrimeB p

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  unfold primeB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · exact isPrimeB_sound h

/-- All primes in the list exceed `b`. -/
def facAux : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | b, (p, e) :: fs => b < p && primeB p && 1 ≤ e && facAux p fs

def facB (n : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  facAux 0 fs && n == (fs.map fun pe => pe.1 ^ pe.2).prod

theorem facAux_sound : ∀ (fs : List (ℕ × ℕ)) (b : ℕ), facAux b fs = true →
    (∀ q ∈ fs.map Prod.fst, b < q) ∧ FacOK (fs.map fun pe => pe.1 ^ pe.2).prod fs
  | [], b, _ => ⟨by simp, facOK_nil⟩
  | (p, e) :: fs, b, h => by
    simp only [facAux, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hbp, hp⟩, he⟩, hr⟩ := h
    obtain ⟨h1, h2⟩ := facAux_sound fs p hr
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hbp, fun q hq => lt_trans hbp (h1 q hq)⟩
    · rw [facOK_cons]
      exact ⟨h1, primeB_sound hp, he, _, h2, by simp⟩

theorem facB_sound {n : ℕ} {fs : List (ℕ × ℕ)} (h : facB n fs = true) : FacOK n fs := by
  unfold facB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.2]
  exact (facAux_sound fs 0 h.1).2

end Paper60.FullScanWork.Fac69
