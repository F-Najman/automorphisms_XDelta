import CheckRealTwistSetup
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # Fourier support under inert Hecke vanishing -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.RealTwist

open CongruenceSubgroup ModularFormClass HeckeRing.GL2 TauCeti

private theorem exists_inert_prime_dvd (d : ℤ) (n : ℕ) (hn : 0 < n)
    (hs : kroneckerSym d (n : ℤ) = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ kroneckerSym d (q : ℤ) = -1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn₁ : n ≠ 1 := by
      rintro rfl
      simp at hs
    obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd hn₁
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    rw [Nat.cast_mul, kroneckerSym_mul_right d (by exact_mod_cast hq.ne_zero)
      (by exact_mod_cast hm.ne')] at hs
    rcases kroneckerSym_trichotomy d (q : ℤ) with hzero | hone | hneg
    · simp [hzero] at hs
    · have hlt : m < q * m := by
        simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hm
      obtain ⟨r, hr, hrd, hrs⟩ := ih m hlt hm (by simpa [hone] using hs)
      exact ⟨r, hr, hrd.trans (dvd_mul_left m q), hrs⟩
    · exact ⟨q, hq, dvd_mul_right q m, hneg⟩

private theorem inertKernel_diamond {N : ℕ} [NeZero N] {d : ℤ} {B : Finset ℕ}
    {f : CuspForm (Gamma1 N) 2} (hf : InertKernel d B f) (u : (ZMod N)ˣ) :
    InertKernel d B (diamondOpCusp 2 u f) := by
  intro q hq hqN hqB hs
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcomm := DFunLike.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 q u).eq f
  change heckeTCuspNat 2 q (diamondOpCusp 2 u f) = diamondOpCusp 2 u (heckeTCuspNat 2 q f) at hcomm
  rw [hcomm, hf q hq hqN hqB hs, map_zero]

/-- At indices prime to the level and the exceptional primes, a form killed by
the inert Hecke operators has zero coefficient whenever its Kronecker symbol is `-1`. -/
theorem coeff_zero_of_inertKernel {N : ℕ} [NeZero N] {d : ℤ} {B : Finset ℕ}
    {f : CuspForm (Gamma1 N) 2} (hf : InertKernel d B f)
    (n : ℕ) (hn : 0 < n) (hnN : n.Coprime N)
    (hnB : ∀ q : ℕ, q.Prime → q ∣ n → q ∉ B)
    (hs : kroneckerSym d (n : ℤ) = -1) : qCoeff f n = 0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    obtain ⟨q, hq, hqn, hqs⟩ := exists_inert_prime_dvd d n hn hs
    have hqN := hnN.coprime_dvd_left hqn
    have hT := hf q hq hqN (hnB q hq hqn) hqs
    obtain ⟨m, rfl⟩ := hqn
    let u := ZMod.unitOfCoprime q hqN
    have hcoeff := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hq f m
    change qCoeff (heckeSlashGamma1CuspFormEnd 2 (diagCosetGamma1 N q) f) m =
      qCoeff f (q * m) +
        if q ∣ m then (q : ℂ) ^ ((2 : ℤ) - 1) * qCoeff (diamondOpCuspNat 2 q f) (m / q)
        else 0 at hcoeff
    have : NeZero q := ⟨hq.ne_zero⟩
    rw [← heckeTCuspNat_def, hT, diamondOpCuspNat_of_coprime 2 hqN] at hcoeff
    have hz : qCoeff (0 : CuspForm (Gamma1 N) 2) m = 0 := by
      simp [qCoeff, UpperHalfPlane.qExpansion_zero]
    rw [hz] at hcoeff
    by_cases hqm : q ∣ m
    · obtain ⟨l, rfl⟩ := hqm
      have hlpos : 0 < l := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hn)
      have hlD : l ∣ q * (q * l) := (dvd_mul_left l q).trans (dvd_mul_left (q * l) q)
      have hlN := hnN.coprime_dvd_left hlD
      have hlB : ∀ r : ℕ, r.Prime → r ∣ l → r ∉ B :=
        fun r hr hrl => hnB r hr (hrl.trans hlD)
      have hlt : l < q * (q * l) := by
        have h₁ : l < q * l := by
          simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hlpos
        have h₂ : q * l < q * (q * l) := by
          simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (Nat.mul_pos hq.pos hlpos)
        exact h₁.trans h₂
      have hls : kroneckerSym d (l : ℤ) = -1 := by
        have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
        have hlz : (l : ℤ) ≠ 0 := by exact_mod_cast hlpos.ne'
        rw [Nat.cast_mul, Nat.cast_mul, kroneckerSym_mul_right d hqz (mul_ne_zero hqz hlz),
          kroneckerSym_mul_right d hqz hlz, hqs, neg_one_mul, neg_one_mul, neg_neg] at hs
        exact hs
      have hi := ih l hlt (inertKernel_diamond hf u) hlpos hlN hlB hls
      simpa [ite_eq_left (dvd_mul_right q l), Nat.mul_div_cancel_left l hq.pos, u, hi] using hcoeff.symm
    · simpa [hqm] using hcoeff.symm

#print axioms coeff_zero_of_inertKernel

end Paper60.OggPort.RealTwist
