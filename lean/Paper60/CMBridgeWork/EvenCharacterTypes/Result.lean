import Mathlib
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
import Paper60.FullScanTargets

/-! # Stage EvenCharacterTypes (parent C11)

See `HANDOFF.md` for the statement, the hypotheses and the audit. -/

set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace Paper60.CMBridgeWork.EvenCharacterTypes

open TauCeti Paper60.FullScanSpec Paper60.CMScanSpec

noncomputable section

/-! ## 0. Verbatim copies of the DimensionBridge semantics (manuscript lines 401–430) -/

inductive LocalSplit
  | split
  | inert
  | ram
  deriving DecidableEq

def splitType (D p : ℕ) : LocalSplit :=
  if kroneckerSym (-(D : ℤ)) p = 1 then .split
  else if kroneckerSym (-(D : ℤ)) p = -1 then .inert else .ram

def normExp : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => g.1 + g.2
  | .inert, g => 2 * g.1
  | .ram, g => g.1

def vExp : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => max g.1 g.2
  | .inert, g => g.1
  | .ram, g => (g.1 + 1) / 2

def unitIndex (p : ℕ) : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => Nat.totient (p ^ g.1) * Nat.totient (p ^ g.2)
  | .inert, g => if g.1 = 0 then 1 else p ^ (2 * g.1) - p ^ (2 * g.1 - 2)
  | .ram, g => if g.1 = 0 then 1 else p ^ g.1 - p ^ (g.1 - 1)

def rLocal (p : ℕ) (t : LocalSplit) (s : ℕ) (g : ℕ × ℕ) : ℕ :=
  if s ≤ vExp t g then unitIndex p t g / Nat.totient (p ^ vExp t g) else 0

def eLocal (p : ℕ) (t : LocalSplit) (s : ℕ) (f : ℕ × ℕ) : ℤ :=
  ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range (if t = .split then 2 else 1),
    if a ≤ f.1 ∧ b ≤ f.2 then (-1) ^ (a + b) * (rLocal p t s (f.1 - a, f.2 - b) : ℤ) else 0

def localIdeals (e δ : ℕ) (t : LocalSplit) : Finset (ℕ × ℕ) :=
  (Finset.range (e + 1) ×ˢ Finset.range (if t = .split then e + 1 else 1)).filter
    (fun g ↦ δ + normExp t g ≤ e)

open Classical in
def epsChar (N D : ℕ) : DirichletCharacter ℂ N :=
  if h : Int.IsFundamentalDiscr (-(D : ℤ)) ∧ D ∣ N then
    DirichletCharacter.changeLevel (show (-(D : ℤ)).natAbs ∣ N by simpa using h.2)
      (kroneckerChar ℂ (-(D : ℤ)) h.1.emod_four_eq_zero_or_one h.1.ne_zero)
  else 1

def condExp (N D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) : ℕ :=
  (DirichletCharacter.conductor (MulChar.ofUnitHom χ * epsChar N D)).factorization p

def EFactor (N D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) : ℤ :=
  ∑ f ∈ localIdeals (N.factorization p) (D.factorization p) (splitType D p),
    eLocal p (splitType D p) (condExp N D χ p) f *
      ((N.factorization p - D.factorization p - normExp (splitType D p) f + 1 : ℕ) : ℤ)

def classNum (D : ℕ) : ℕ := (primitiveReducedForms D).card

open Classical in
def discSet (N : ℕ) : Finset ℕ :=
  N.divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ)))

/-- DimensionBridge's `B(χ)` (verbatim copy). -/
def B (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) : ℤ :=
  ∑ D ∈ discSet N, (classNum D : ℤ) * ∏ p ∈ N.primeFactors, EFactor N D χ p

def IsEvenChar {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) : Prop := χ (-1) = 1

/-! ## 1. Actual local components (Chinese remainder theorem) -/

/-- `(ℤ/N)ˣ ≅ ∏_{p ∣ N} (ℤ/p^{v_p N})ˣ`. -/
def unitsEquivPi (N : ℕ) [NeZero N] :
    (ZMod N)ˣ ≃* Π p : N.primeFactors, (ZMod ((p : ℕ) ^ N.factorization p))ˣ :=
  (Units.mapEquiv (ZMod.equivPi N (NeZero.ne N)).toMulEquiv).trans MulEquiv.piUnits

/-- `(ℤ/p^e)ˣ ↪ (ℤ/N)ˣ`, the unit that is `u` at `p` and `1` at the other primes. -/
def localEmb (N : ℕ) [NeZero N] (p : N.primeFactors) :
    (ZMod ((p : ℕ) ^ N.factorization p))ˣ →* (ZMod N)ˣ :=
  (unitsEquivPi N).symm.toMonoidHom.comp
    (MonoidHom.mulSingle (fun q : N.primeFactors ↦ (ZMod ((q : ℕ) ^ N.factorization q))ˣ) p)

/-- **The local component `χ_p`** of a character `χ` of `(ℤ/N)ˣ`, a character modulo
`p ^ v_p(N)` (trivial if `p ∤ N`). -/
def localChar (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) :
    DirichletCharacter ℂ (p ^ N.factorization p) :=
  if h : p ∈ N.primeFactors then MulChar.ofUnitHom (χ.comp (localEmb N ⟨p, h⟩)) else 1

/-- Conductor exponent at `p`. -/
def cexp (p : ℕ) {n : ℕ} (ψ : DirichletCharacter ℂ n) : ℕ := ψ.conductor.factorization p

/-! ## 2. The actual local twisting characters -/

/-- `χ_{-4}` at level `2^e` (`e ≥ 2`), trivial otherwise. -/
def chiM4 (p e : ℕ) : DirichletCharacter ℂ (p ^ e) :=
  if h : p = 2 ∧ 2 ≤ e then
    DirichletCharacter.changeLevel (show 4 ∣ p ^ e by
      obtain ⟨rfl, h⟩ := h; exact Nat.pow_dvd_pow 2 h) (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
  else 1

/-- `χ_8 = (2/·)` at level `2^e` (`e ≥ 3`), trivial otherwise. -/
def chi8 (p e : ℕ) : DirichletCharacter ℂ (p ^ e) :=
  if h : p = 2 ∧ 3 ≤ e then
    DirichletCharacter.changeLevel (show 8 ∣ p ^ e by
      obtain ⟨rfl, h⟩ := h; exact Nat.pow_dvd_pow 2 h) (ZMod.χ₈.ringHomComp (Int.castRingHom ℂ))
  else 1

/-- `χ_{-8} = (-2/·)`, defined as the product `χ_{-4} χ_8` at level `2^e` (`e ≥ 3`). This is the
identity `ZMod.χ₈'_eq_χ₄_mul_χ₈`; the comparison with `ZMod.χ₈'` itself is not used. -/
def chiM8 (p e : ℕ) : DirichletCharacter ℂ (p ^ e) := chiM4 p e * chi8 p e

/-- The quadratic character of `(ℤ/p)ˣ` at level `p^e` (`p` prime, `e ≥ 1`), trivial otherwise. -/
def quadLocal (p e : ℕ) : DirichletCharacter ℂ (p ^ e) :=
  if h : p.Prime ∧ 1 ≤ e then
    haveI := Fact.mk h.1
    DirichletCharacter.changeLevel (dvd_pow_self p (by omega))
      ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
  else 1

/-- The `p`-component `ε_{F,p}` of `ε_F = (-D/·)`, as determined by `v_p(D)` and, for
`v_2(D) = 3`, by `D/8 mod 4` (`χ_{-8}` if `D/8 ≡ 1`, `χ_8` if `D/8 ≡ 3`). -/
def epsLocal (p e D : ℕ) : DirichletCharacter ℂ (p ^ e) :=
  if p = 2 then
    (if D % 8 = 0 then (if D / 8 % 4 = 1 then chiM8 p e else chi8 p e)
     else if D % 4 = 0 then chiM4 p e else 1)
  else if p ∣ D then quadLocal p e else 1

/-! ## 3. The local type of an actual local character -/

open Classical in
/-- **Local type code** of `ψ = χ_p`, in the encoding of `FullScanSpec.localType`.
* odd `p`: `2a + q`, `a` the conductor exponent, `q = 1` iff `a = 1` and `ψ` is the quadratic
  character;
* `p = 2`: `u + 2k` with `ψ = χ_{-4}^u ψ'`, `ψ'` trivial on `-1`, `u = 1` iff `ψ` is odd, and
  `2^{k+2}` the conductor of `ψ'` (`k = 0` if `ψ'` is trivial). -/
def localCode (p e : ℕ) (ψ : DirichletCharacter ℂ (p ^ e)) : ℕ :=
  if p = 2 then
    (if ψ (-1) = -1 then 1 else 0) +
      2 * (cexp p (ψ * chiM4 p e ^ (if ψ (-1) = -1 then 1 else 0)) - 2)
  else 2 * cexp p ψ + (if cexp p ψ = 1 ∧ ψ = quadLocal p e then 1 else 0)

/-- The selection of local types of an actual character `χ` modulo `N`. -/
def code (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) : ℕ → ℕ :=
  fun p ↦ localCode p (N.factorization p) (localChar N χ p)

/-! ## 4. The semantic `B(χ)` with local conductor exponents -/

/-- `s_p(D, χ)`: the conductor exponent of the local character `χ_p ε_{F,p}`. -/
def sExp (N : ℕ) [NeZero N] (D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) : ℕ :=
  cexp p (localChar N χ p * localChar N (epsChar N D).toUnitHom p)

def EFacSem (N : ℕ) [NeZero N] (D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) : ℤ :=
  ∑ f ∈ localIdeals (N.factorization p) (D.factorization p) (splitType D p),
    eLocal p (splitType D p) (sExp N D χ p) f *
      ((N.factorization p - D.factorization p - normExp (splitType D p) f + 1 : ℕ) : ℤ)

def BSem (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) : ℤ :=
  ∑ D ∈ discSet N, (classNum D : ℤ) * ∏ p ∈ N.primeFactors, EFacSem N D χ p

/-! ## 5. Conductor exponents at prime-power level -/

section Cexp

variable {p e : ℕ}

theorem conductor_eq_pow (hp : p.Prime) (ψ : DirichletCharacter ℂ (p ^ e)) :
    ψ.conductor = p ^ cexp p ψ ∧ cexp p ψ ≤ e := by
  obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow hp).1 ψ.conductor_dvd_level
  have hc : cexp p ψ = i := by
    simp [cexp, h, Nat.factorization_pow, hp.factorization_self]
  exact ⟨by rw [hc, h], hc ▸ hi⟩

theorem factorsThrough_iff_cexp (hp : p.Prime) (ψ : DirichletCharacter ℂ (p ^ e)) {j : ℕ}
    (hj : j ≤ e) : ψ.FactorsThrough (p ^ j) ↔ cexp p ψ ≤ j := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← DirichletCharacter.mem_conductorSet_iff,
    DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ (Nat.pow_dvd_pow p hj),
    (conductor_eq_pow hp ψ).1, Nat.pow_dvd_pow_iff_le_right hp.one_lt]

theorem cexp_eq_zero_iff (hp : p.Prime) (ψ : DirichletCharacter ℂ (p ^ e)) :
    cexp p ψ = 0 ↔ ψ = 1 := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one, (conductor_eq_pow hp ψ).1, Nat.pow_eq_one]
  simp [hp.ne_one]

theorem cexp_one (p n : ℕ) [NeZero n] : cexp p (1 : DirichletCharacter ℂ n) = 0 := by
  simp [cexp, DirichletCharacter.conductor_one]

theorem cexp_mul_le (hp : p.Prime) (ψ φ : DirichletCharacter ℂ (p ^ e)) :
    cexp p (ψ * φ) ≤ max (cexp p ψ) (cexp p φ) := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor ψ φ
  rw [(conductor_eq_pow hp (ψ * φ)).1, (conductor_eq_pow hp ψ).1, (conductor_eq_pow hp φ).1] at h
  have h2 : Nat.lcm (p ^ cexp p ψ) (p ^ cexp p φ) ∣ p ^ max (cexp p ψ) (cexp p φ) :=
    Nat.lcm_dvd (Nat.pow_dvd_pow p (le_max_left _ _)) (Nat.pow_dvd_pow p (le_max_right _ _))
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (h.trans h2)

theorem cexp_inv (ψ : DirichletCharacter ℂ n) : cexp p ψ⁻¹ = cexp p ψ := by
  simp [cexp, DirichletCharacter.conductor_inv]

theorem cexp_mul_of_lt (hp : p.Prime) {ψ φ : DirichletCharacter ℂ (p ^ e)}
    (h : cexp p φ < cexp p ψ) : cexp p (ψ * φ) = cexp p ψ := by
  have h1 := cexp_mul_le hp ψ φ
  have h2 := cexp_mul_le hp (ψ * φ) φ⁻¹
  rw [mul_inv_cancel_right, cexp_inv] at h2
  rw [max_eq_left h.le] at h1
  rcases le_max_iff.1 h2 with h3 | h3
  · omega
  · omega

theorem changeLevel_apply_neg_one {n m : ℕ} (hm : n ∣ m) (φ : DirichletCharacter ℂ n) :
    DirichletCharacter.changeLevel hm φ (-1) = φ (-1) := by
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd φ hm (-1)
  simpa [ZMod.cast_neg hm, ZMod.cast_one hm] using this

theorem apply_neg_one_sq {n : ℕ} (ψ : DirichletCharacter ℂ n) : ψ (-1) * ψ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

theorem changeLevel_quad_mul_self {n m : ℕ} (hm : n ∣ m) (φ : MulChar (ZMod n) ℤ)
    (hφ : φ.IsQuadratic) :
    DirichletCharacter.changeLevel hm (φ.ringHomComp (Int.castRingHom ℂ)) *
      DirichletCharacter.changeLevel hm (φ.ringHomComp (Int.castRingHom ℂ)) = 1 := by
  have h := (hφ.comp (Int.castRingHom ℂ)).inv
  calc _ = DirichletCharacter.changeLevel hm (φ.ringHomComp (Int.castRingHom ℂ) *
        (φ.ringHomComp (Int.castRingHom ℂ))⁻¹) := by rw [h, map_mul]
    _ = 1 := by rw [mul_inv_cancel, map_one]

end Cexp

/-! ## 6. The prime `2`: `χ_{-4}`, `χ_8`, `χ_{-8}` -/

section Two

variable {e : ℕ}

theorem neg_one_of_cexp_le_one (ψ : DirichletCharacter ℂ (2 ^ e)) (h : cexp 2 ψ ≤ 1) :
    ψ (-1) = 1 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have : (-1 : ZMod (2 ^ 0)) = 1 := by decide
    rw [this, map_one]
  · have hf := (factorsThrough_iff_cexp Nat.prime_two ψ (j := 1) he).2 h
    rw [hf.eq_changeLevel, changeLevel_apply_neg_one]
    have : (-1 : ZMod (2 ^ 1)) = 1 := by decide
    rw [this, map_one]

theorem two_le_of_odd (ψ : DirichletCharacter ℂ (2 ^ e)) (h : ψ (-1) = -1) : 2 ≤ e := by
  by_contra he
  have := neg_one_of_cexp_le_one ψ (by have := (conductor_eq_pow Nat.prime_two ψ).2; omega)
  rw [h] at this
  norm_num at this

theorem eq_one_of_even_of_cexp_le_two (ψ : DirichletCharacter ℂ (2 ^ e)) (hev : ψ (-1) = 1)
    (h : cexp 2 ψ ≤ 2) : ψ = 1 := by
  by_cases he : 2 ≤ e
  · have hf := (factorsThrough_iff_cexp Nat.prime_two ψ he).2 h
    rw [hf.eq_changeLevel]
    have h0 : hf.χ₀ (-1) = 1 := by rw [← changeLevel_apply_neg_one hf.dvd, ← hf.eq_changeLevel, hev]
    have h1 : hf.χ₀ = 1 := by
      ext u
      rw [MulChar.one_apply_coe]
      have hu : ∀ v : (ZMod (2 ^ 2))ˣ, v = 1 ∨ v = -1 := by decide
      rcases hu u with rfl | rfl
      · simp
      · simp [h0]
    rw [h1, map_one]
  · ext u
    rw [MulChar.one_apply_coe]
    have hu : u = 1 := by
      interval_cases e <;> (revert u; decide)
    simp [hu]

theorem even_cexp_cases (ψ : DirichletCharacter ℂ (2 ^ e)) (hev : ψ (-1) = 1) :
    cexp 2 ψ = 0 ∨ 3 ≤ cexp 2 ψ := by
  by_contra h
  push Not at h
  have := eq_one_of_even_of_cexp_le_two ψ hev (by omega)
  rw [this, cexp_one] at h
  omega

theorem chiM4_mul_self (p e : ℕ) : chiM4 p e * chiM4 p e = 1 := by
  unfold chiM4
  split_ifs
  · exact changeLevel_quad_mul_self _ _ ZMod.isQuadratic_χ₄
  · simp

theorem chi8_mul_self (p e : ℕ) : chi8 p e * chi8 p e = 1 := by
  unfold chi8
  split_ifs
  · exact changeLevel_quad_mul_self _ _ ZMod.isQuadratic_χ₈
  · simp

theorem chiM4_neg_one (he : 2 ≤ e) : chiM4 2 e (-1) = -1 := by
  unfold chiM4
  rw [dif_pos ⟨rfl, he⟩, changeLevel_apply_neg_one, MulChar.ringHomComp_apply]
  have : ZMod.χ₄ (-1) = -1 := by decide
  simp [this]

theorem chi8_neg_one (he : 3 ≤ e) : chi8 2 e (-1) = 1 := by
  unfold chi8
  rw [dif_pos ⟨rfl, he⟩, changeLevel_apply_neg_one, MulChar.ringHomComp_apply]
  have : ZMod.χ₈ (-1) = 1 := by decide
  simp [this]

theorem cexp_chiM4_le : cexp 2 (chiM4 2 e) ≤ 2 := by
  by_cases he : 2 ≤ e
  · rw [← factorsThrough_iff_cexp Nat.prime_two _ he]
    unfold chiM4
    rw [dif_pos ⟨rfl, he⟩]
    exact DirichletCharacter.changeLevel_factorsThrough _ _
  · unfold chiM4
    rw [dif_neg (by omega)]
    haveI : NeZero (2 ^ e) := ⟨by positivity⟩
    rw [cexp_one]
    omega

theorem cexp_chiM4 (he : 2 ≤ e) : cexp 2 (chiM4 2 e) = 2 := by
  have h1 := cexp_chiM4_le (e := e)
  by_contra h
  have := neg_one_of_cexp_le_one (chiM4 2 e) (by omega)
  rw [chiM4_neg_one he] at this
  norm_num at this

theorem chi8_ne_one (he : 3 ≤ e) : chi8 2 e ≠ 1 := by
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  unfold chi8
  rw [dif_pos ⟨rfl, he⟩, Ne, DirichletCharacter.changeLevel_eq_one_iff]
  intro h
  have h3 := congrArg (fun χ : MulChar (ZMod 8) ℂ ↦ χ 3) h
  have hu : IsUnit (3 : ZMod 8) := IsUnit.of_mul_eq_one (3 : ZMod 8) (by decide)
  have : ZMod.χ₈ 3 = -1 := by decide
  simp only [MulChar.ringHomComp_apply, MulChar.one_apply hu, this] at h3
  norm_num at h3

theorem cexp_chi8 (he : 3 ≤ e) : cexp 2 (chi8 2 e) = 3 := by
  have hle : cexp 2 (chi8 2 e) ≤ 3 := by
    rw [← factorsThrough_iff_cexp Nat.prime_two _ he]
    unfold chi8
    rw [dif_pos ⟨rfl, he⟩]
    exact DirichletCharacter.changeLevel_factorsThrough _ _
  rcases even_cexp_cases _ (chi8_neg_one he) with h | h
  · exact absurd ((cexp_eq_zero_iff Nat.prime_two _).1 h) (chi8_ne_one he)
  · omega

/-- The only even characters of conductor dividing `8` are `1` and `χ_8`. -/
theorem even_cexp_le_three (he : 3 ≤ e) (φ : DirichletCharacter ℂ (2 ^ e)) (hev : φ (-1) = 1)
    (h : cexp 2 φ ≤ 3) : φ = 1 ∨ φ = chi8 2 e := by
  have hf := (factorsThrough_iff_cexp Nat.prime_two φ he).2 h
  set φ₀ := hf.χ₀ with hφ₀
  have heq : φ = DirichletCharacter.changeLevel hf.dvd φ₀ := hf.eq_changeLevel
  have h7 : φ₀ 7 = 1 := by
    rw [show (7 : ZMod (2 ^ 3)) = -1 by decide, ← changeLevel_apply_neg_one hf.dvd, ← heq, hev]
  have h33 : φ₀ 3 * φ₀ 3 = 1 := by rw [← map_mul, show (3 : ZMod (2 ^ 3)) * 3 = 1 by decide, map_one]
  have h5 : φ₀ 5 = φ₀ 3 := by
    rw [show (5 : ZMod (2 ^ 3)) = 3 * 7 by decide, map_mul, h7, mul_one]
  have hu : ∀ v : (ZMod (2 ^ 3))ˣ, (v : ZMod (2 ^ 3)) = 1 ∨ (v : ZMod (2 ^ 3)) = 3 ∨
      (v : ZMod (2 ^ 3)) = 5 ∨ (v : ZMod (2 ^ 3)) = 7 := by decide
  rcases mul_self_eq_one_iff.1 h33 with h3 | h3
  · left
    rw [heq]
    have : φ₀ = 1 := by
      ext v
      rw [MulChar.one_apply_coe]
      rcases hu v with hv | hv | hv | hv <;> simp [hv, h3, h5, h7]
    rw [this, map_one]
  · right
    rw [heq]
    unfold chi8
    rw [dif_pos ⟨rfl, he⟩]
    congr 1
    ext v
    have c1 : ZMod.χ₈ 1 = 1 := by decide
    have c3 : ZMod.χ₈ 3 = -1 := by decide
    have c5 : ZMod.χ₈ 5 = -1 := by decide
    have c7 : ZMod.χ₈ 7 = 1 := by decide
    rcases hu v with hv | hv | hv | hv <;>
      simp only [hv, MulChar.ringHomComp_apply, map_one, h3, h5, h7] <;>
      first
      | (rw [show (3 : ZMod (2 ^ 3)) = (3 : ZMod 8) from rfl, c3]; simp)
      | (rw [show (5 : ZMod (2 ^ 3)) = (5 : ZMod 8) from rfl, c5]; simp)
      | (rw [show (7 : ZMod (2 ^ 3)) = (7 : ZMod 8) from rfl, c7]; simp)
      | simp

open Classical in
/-- The parity bit `u` of a character modulo `2^e`. -/
def uOf (ψ : DirichletCharacter ℂ (2 ^ e)) : ℕ := if ψ (-1) = -1 then 1 else 0

theorem localCode_two (ψ : DirichletCharacter ℂ (2 ^ e)) :
    localCode 2 e ψ = uOf ψ + 2 * (cexp 2 (ψ * chiM4 2 e ^ uOf ψ) - 2) := by
  unfold localCode uOf
  rw [if_pos rfl]

theorem uOf_le (ψ : DirichletCharacter ℂ (2 ^ e)) : uOf ψ ≤ 1 := by
  unfold uOf; split_ifs <;> omega

theorem two_le_of_uOf (ψ : DirichletCharacter ℂ (2 ^ e)) (h : uOf ψ = 1) : 2 ≤ e := by
  unfold uOf at h
  split_ifs at h with h'
  · exact two_le_of_odd ψ h'

theorem twisted_even (ψ : DirichletCharacter ℂ (2 ^ e)) :
    (ψ * chiM4 2 e ^ uOf ψ) (-1) = 1 := by
  unfold uOf
  split_ifs with h
  · rw [pow_one, MulChar.mul_apply, h, chiM4_neg_one (two_le_of_odd ψ h)]
    norm_num
  · rw [pow_zero, mul_one]
    rcases mul_self_eq_one_iff.1 (apply_neg_one_sq ψ) with h' | h'
    · exact h'
    · exact absurd h' h

theorem pow_uOf_mul_self (ψ : DirichletCharacter ℂ (2 ^ e)) :
    chiM4 2 e ^ uOf ψ * chiM4 2 e ^ uOf ψ = 1 := by
  rw [← mul_pow, chiM4_mul_self, one_pow]

theorem eq_twisted_mul (ψ : DirichletCharacter ℂ (2 ^ e)) :
    ψ = (ψ * chiM4 2 e ^ uOf ψ) * chiM4 2 e ^ uOf ψ := by
  rw [mul_assoc, pow_uOf_mul_self, mul_one]

theorem cexp_pow_chiM4_le (w : ℕ) (hw : w ≤ 1) : cexp 2 (chiM4 2 e ^ w) ≤ 2 := by
  interval_cases w
  · haveI : NeZero (2 ^ e) := ⟨by positivity⟩
    rw [pow_zero, cexp_one]; omega
  · rw [pow_one]; exact cexp_chiM4_le

/-- Untwisted and `χ_{-4}`-twisted conductor exponent of `φ χ_{-4}^w`, `φ` even. -/
theorem cexp_condTwo (φ : DirichletCharacter ℂ (2 ^ e)) (hev : φ (-1) = 1) (w : ℕ) (hw : w ≤ 1)
    (hw2 : w = 1 → 2 ≤ e) : cexp 2 (φ * chiM4 2 e ^ w) = condTwo w (cexp 2 φ - 2) := by
  rcases even_cexp_cases φ hev with h0 | h3
  · rw [h0, (cexp_eq_zero_iff Nat.prime_two φ).1 h0, one_mul]
    interval_cases w
    · haveI : NeZero (2 ^ e) := ⟨by positivity⟩
      simp [cexp_one, condTwo]
    · simp [cexp_chiM4 (hw2 rfl), condTwo]
  · rw [cexp_mul_of_lt Nat.prime_two (by have := cexp_pow_chiM4_le (e := e) w hw; omega)]
    unfold condTwo
    rw [if_neg (by omega)]
    omega

/-- Conductor exponent of `φ χ_8 χ_{-4}^w`, `φ` even (the two conductor-eight twists). -/
theorem cexp_eight (he : 3 ≤ e) (φ : DirichletCharacter ℂ (2 ^ e)) (hev : φ (-1) = 1) (w : ℕ)
    (hw : w ≤ 1) :
    cexp 2 (φ * chi8 2 e * chiM4 2 e ^ w) =
      if cexp 2 φ - 2 = 0 then 3 else if cexp 2 φ - 2 = 1 then 2 * w else cexp 2 φ - 2 + 2 := by
  have hm := cexp_pow_chiM4_le (e := e) w hw
  have h8 := cexp_chi8 he
  rcases even_cexp_cases φ hev with h0 | h3
  · rw [h0, (cexp_eq_zero_iff Nat.prime_two φ).1 h0, one_mul,
      cexp_mul_of_lt Nat.prime_two (by omega), h8]
    simp
  · by_cases h33 : cexp 2 φ = 3
    · rcases even_cexp_le_three he φ hev h33.le with h1 | h1
      · haveI : NeZero (2 ^ e) := ⟨by positivity⟩
        rw [h1, cexp_one] at h33; omega
      · rw [h33, h1, chi8_mul_self, one_mul]
        interval_cases w
        · haveI : NeZero (2 ^ e) := ⟨by positivity⟩
          simp [cexp_one]
        · simp [cexp_chiM4 (e := e) (by omega)]
    · rw [cexp_mul_of_lt Nat.prime_two (by rw [cexp_mul_of_lt Nat.prime_two (by omega)]; omega),
        cexp_mul_of_lt Nat.prime_two (by omega)]
      rw [if_neg (by omega), if_neg (by omega)]
      omega

end Two

/-! ## 7. Odd primes: the quadratic character, `p = 3` and `p = 5` -/

section Odd

variable {p e : ℕ}

/-- The quadratic character of `(ℤ/p)ˣ`, with complex values. -/
def quad0 (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem quadLocal_eq [hp : Fact p.Prime] (he : 1 ≤ e) :
    quadLocal p e = DirichletCharacter.changeLevel (dvd_pow_self p (by omega)) (quad0 p) := by
  unfold quadLocal quad0
  rw [dif_pos ⟨hp.out, he⟩]

theorem quad0_ne_one [hp : Fact p.Prime] (hp2 : p ≠ 2) : quad0 p ≠ 1 := by
  intro h
  apply quadraticChar_ne_one (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  ext a
  have := congrArg (fun χ : DirichletCharacter ℂ p ↦ χ (a : ZMod p)) h
  simp only [quad0, MulChar.ringHomComp_apply, MulChar.one_apply_coe, eq_intCast,
    Int.cast_eq_one] at this
  rw [MulChar.one_apply_coe]
  exact this

theorem quad0_mul_self [Fact p.Prime] : quad0 p * quad0 p = 1 := by
  have h := ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).inv
  unfold quad0
  conv_lhs => arg 2; rw [← h]
  exact mul_inv_cancel _

theorem quad0_neg_one [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    quad0 p (-1) = if p % 4 = 3 then -1 else 1 := by
  unfold quad0
  rw [MulChar.ringHomComp_apply, quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; exact hp2),
    ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two hp2)
  rw [if_neg (by omega)]
  by_cases h3 : p % 4 = 3
  · rw [if_neg (by omega), if_pos h3]; simp
  · rw [if_pos (by omega), if_neg h3]; simp

theorem quadLocal_mul_self (hp : p.Prime) (he : 1 ≤ e) : quadLocal p e * quadLocal p e = 1 := by
  haveI := Fact.mk hp
  rw [quadLocal_eq he, ← map_mul, quad0_mul_self, map_one]

theorem cexp_quadLocal (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) : cexp p (quadLocal p e) = 1 := by
  haveI := Fact.mk hp
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hle : cexp p (quadLocal p e) ≤ 1 := by
    rw [← factorsThrough_iff_cexp hp _ he, pow_one, quadLocal_eq he]
    exact DirichletCharacter.changeLevel_factorsThrough _ _
  have hne : cexp p (quadLocal p e) ≠ 0 := by
    rw [Ne, cexp_eq_zero_iff hp, quadLocal_eq he, DirichletCharacter.changeLevel_eq_one_iff]
    exact quad0_ne_one hp2
  omega

theorem dirichlet_mod3_val (χ : DirichletCharacter ℂ 3) (h : χ ≠ 1) : χ 2 = -1 := by
  have hu : ∀ v : (ZMod 3)ˣ, (v : ZMod 3) = 1 ∨ (v : ZMod 3) = 2 := by decide
  have hsq : χ 2 * χ 2 = 1 := by rw [← map_mul, show (2 : ZMod 3) * 2 = 1 by decide, map_one]
  rcases mul_self_eq_one_iff.1 hsq with h2 | h2
  · exfalso; apply h; ext v; rw [MulChar.one_apply_coe]; rcases hu v with hv | hv <;> simp [hv, h2]
  · exact h2

theorem dirichlet_mod3_eq (χ φ : DirichletCharacter ℂ 3) (h1 : χ ≠ 1) (h2 : φ ≠ 1) : χ = φ := by
  have hu : ∀ v : (ZMod 3)ˣ, (v : ZMod 3) = 1 ∨ (v : ZMod 3) = 2 := by decide
  ext v
  rcases hu v with hv | hv <;> simp [hv, dirichlet_mod3_val χ h1, dirichlet_mod3_val φ h2]

theorem dirichlet_mod5_ext (χ φ : DirichletCharacter ℂ 5) (h : χ 2 = φ 2) : χ = φ := by
  have hu : ∀ v : (ZMod 5)ˣ, (v : ZMod 5) = 1 ∨ (v : ZMod 5) = 2 ∨ (v : ZMod 5) = 2 * 2 ∨
      (v : ZMod 5) = 2 * 2 * 2 := by decide
  ext v
  rcases hu v with hv | hv | hv | hv <;> simp [hv, h]

theorem dirichlet_mod5_odd (χ q : DirichletCharacter ℂ 5) (h1 : χ ≠ 1) (hq1 : q ≠ 1)
    (hq4 : q (-1) = 1) (hne : χ ≠ q) : χ (-1) = -1 := by
  rcases mul_self_eq_one_iff.1 (apply_neg_one_sq χ) with h | h
  · exfalso
    have hsq : ∀ ψ : DirichletCharacter ℂ 5, ψ (-1) = 1 → ψ 2 = 1 ∨ ψ 2 = -1 := by
      intro ψ hψ
      apply mul_self_eq_one_iff.1
      rw [← map_mul, show (2 : ZMod 5) * 2 = -1 by decide, hψ]
    have h2u : IsUnit (2 : ZMod 5) := IsUnit.of_mul_eq_one (a := (2 : ZMod 5)) 3 (by decide)
    rcases hsq χ h with hχ | hχ
    · exact h1 (dirichlet_mod5_ext _ _ (by rw [hχ, MulChar.one_apply h2u]))
    · rcases hsq q hq4 with hq | hq
      · exact hq1 (dirichlet_mod5_ext _ _ (by rw [hq, MulChar.one_apply h2u]))
      · exact hne (dirichlet_mod5_ext _ _ (by rw [hχ, hq]))
  · exact h

/-- A character of conductor exponent `≤ 1` comes from level `p`. -/
theorem factorsThrough_p (hp : p.Prime) (he : 1 ≤ e) (ψ : DirichletCharacter ℂ (p ^ e))
    (h : cexp p ψ ≤ 1) : ψ.FactorsThrough p := by
  have := (factorsThrough_iff_cexp hp ψ he).2 h
  rwa [pow_one] at this

end Odd

/-! ## 8. Local types and parities of actual local characters -/

theorem localType_parity_two {e : ℕ} (ψ : DirichletCharacter ℂ (2 ^ e)) :
    localType 2 e (localCode 2 e ψ) ∧ parityAllowed 2 (localCode 2 e ψ) (decide (ψ (-1) = -1)) := by
  rw [localCode_two]
  set u := uOf ψ with hu
  set ψ' := ψ * chiM4 2 e ^ u
  have hu1 : u ≤ 1 := uOf_le ψ
  have hmod : (u + 2 * (cexp 2 ψ' - 2)) % 2 = u := by omega
  have hdiv : (u + 2 * (cexp 2 ψ' - 2)) / 2 = cexp 2 ψ' - 2 := by omega
  have hle := (conductor_eq_pow Nat.prime_two ψ').2
  have hcases := even_cexp_cases ψ' (twisted_even ψ)
  refine ⟨?_, ?_⟩
  · unfold localType twoTypes
    rw [if_pos rfl, hmod, hdiv]
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, Prod.mk.injEq,
      List.not_mem_nil, or_false]
    rcases hcases with h0 | h3
    · rw [h0]
      interval_cases u
      · simp
      · simp [two_le_of_uOf ψ hu.symm]
    · right
      refine ⟨cexp 2 ψ' - 3, by omega, ?_⟩
      interval_cases u
      · left; omega
      · right; omega
  · unfold parityAllowed
    rw [if_pos rfl, hmod]
    unfold u uOf
    split_ifs with h <;> simp [h]

theorem localType_parity_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ψ : DirichletCharacter ℂ (p ^ e)) :
    localType p e (localCode p e ψ) ∧ parityAllowed p (localCode p e ψ) (decide (ψ (-1) = -1)) := by
  haveI := Fact.mk hp
  have hle := (conductor_eq_pow hp ψ).2
  unfold localType parityAllowed localCode
  simp only [if_neg hp2]
  set a := cexp p ψ with ha
  by_cases h0 : a = 0
  · have hψ : ψ = 1 := (cexp_eq_zero_iff hp ψ).1 h0
    rw [h0]
    refine ⟨by simp [oddTypes], ?_⟩
    rw [hψ, MulChar.one_apply isUnit_one.neg]
    simp [show (1 : ℂ) ≠ -1 by norm_num]
  by_cases h1 : a = 1
  · have he : 1 ≤ e := by omega
    have hf := factorsThrough_p hp he ψ (by omega)
    have heq : ψ = DirichletCharacter.changeLevel hf.dvd hf.χ₀ := hf.eq_changeLevel
    have hχ₀ : hf.χ₀ ≠ 1 := by
      intro h; apply h0; rw [cexp_eq_zero_iff hp, heq, h, map_one]
    by_cases hq : ψ = quadLocal p e
    · rw [if_pos ⟨h1, hq⟩, h1]
      refine ⟨by simp [oddTypes]; omega, ?_⟩
      rw [hq, quadLocal_eq he, changeLevel_apply_neg_one, quad0_neg_one hp2]
      by_cases h : p % 4 = 3 <;> simp [h, show (1 : ℂ) ≠ -1 by norm_num]
    · rw [if_neg (fun h ↦ hq h.2), h1]
      have hq0 : hf.χ₀ ≠ quad0 p := by
        intro h; apply hq; rw [heq, h, quadLocal_eq he]
      have hp3 : p ≠ 3 := by
        rintro rfl
        exact hq0 (dirichlet_mod3_eq _ _ hχ₀ (quad0_ne_one hp2))
      refine ⟨?_, ?_⟩
      · have : 3 < p := by
          have := hp.two_le; omega
        simp [oddTypes, this]; omega
      · simp only [show 2 * 1 + 0 = 2 from rfl, if_neg (by norm_num : (2 : ℕ) ≠ 0),
          if_neg (by norm_num : (2 : ℕ) ≠ 3), true_and]
        split_ifs with hp5
        · subst hp5
          rw [heq, changeLevel_apply_neg_one,
            dirichlet_mod5_odd _ (quad0 5) hχ₀ (quad0_ne_one hp2)
              (by rw [quad0_neg_one hp2]; norm_num) hq0]
          simp
        all_goals trivial
  · rw [if_neg (fun h ↦ h1 h.1)]
    refine ⟨?_, ?_⟩
    · simp only [oddTypes, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        Prod.mk.injEq, List.not_mem_nil, or_false]
      right
      refine ⟨a - 2, by omega, by omega, by simp⟩
    · simp only [if_neg (by omega : 2 * a + 0 ≠ 0), if_neg (by omega : 2 * a + 0 ≠ 3)]
      split_ifs <;> first | omega | trivial

theorem localType_parity {p e : ℕ} (hp : p.Prime) (ψ : DirichletCharacter ℂ (p ^ e)) :
    localType p e (localCode p e ψ) ∧ parityAllowed p (localCode p e ψ) (decide (ψ (-1) = -1)) := by
  by_cases hp2 : p = 2
  · subst hp2; exact localType_parity_two ψ
  · exact localType_parity_odd hp hp2 ψ

/-! ## 9. The local twists `χ_p ε_{F,p}` and `conductorCutoff` -/

theorem twist_two {e D : ℕ} (h4 : D % 4 = 0 → 2 ≤ e) (h8 : D % 8 = 0 → 3 ≤ e)
    (ψ : DirichletCharacter ℂ (2 ^ e)) :
    cexp 2 (ψ * epsLocal 2 e D) = conductorCutoff 2 D (localCode 2 e ψ) := by
  rw [localCode_two]
  set u := uOf ψ with hu
  set ψ' := ψ * chiM4 2 e ^ u with hψ'
  have hu1 : u ≤ 1 := uOf_le ψ
  have hev : ψ' (-1) = 1 := twisted_even ψ
  have hψ : ψ = ψ' * chiM4 2 e ^ u := eq_twisted_mul ψ
  have hmod : (u + 2 * (cexp 2 ψ' - 2)) % 2 = u := by omega
  have hdiv : (u + 2 * (cexp 2 ψ' - 2)) / 2 = cexp 2 ψ' - 2 := by omega
  have hm2 : chiM4 2 e ^ u * chiM4 2 e = chiM4 2 e ^ ((u + 1) % 2) := by
    interval_cases u
    · simp
    · simp [chiM4_mul_self]
  unfold epsLocal conductorCutoff
  simp only [↓reduceIte, hmod, hdiv]
  by_cases hD8 : D % 8 = 0
  · have he3 := h8 hD8
    simp only [if_pos hD8]
    by_cases hs : D / 8 % 4 = 1
    · simp only [if_pos hs]
      have : ψ * chiM8 2 e = ψ' * chi8 2 e * chiM4 2 e ^ ((u + 1) % 2) := by
        unfold chiM8
        rw [hψ, ← hm2]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      rw [this, cexp_eight he3 ψ' hev _ (by omega)]
      unfold twistEight
      rfl
    · simp only [if_neg hs]
      have : ψ * chi8 2 e = ψ' * chi8 2 e * chiM4 2 e ^ u := by
        rw [hψ, mul_right_comm]
      rw [this, cexp_eight he3 ψ' hev _ hu1]
      unfold twistEight
      simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : u < 2)]
  · simp only [if_neg hD8]
    by_cases hD4 : D % 4 = 0
    · simp only [if_pos hD4]
      have : ψ * chiM4 2 e = ψ' * chiM4 2 e ^ ((u + 1) % 2) := by
        rw [hψ, mul_assoc, hm2]
      rw [this, cexp_condTwo ψ' hev _ (by omega) (fun _ ↦ h4 hD4)]
    · simp only [if_neg hD4]
      rw [mul_one]
      conv_lhs => rw [hψ]
      rw [cexp_condTwo ψ' hev _ hu1 (fun h ↦ two_le_of_uOf ψ (hu ▸ h))]

theorem twist_odd {p e D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (ψ : DirichletCharacter ℂ (p ^ e)) :
    cexp p (ψ * epsLocal p e D) = conductorCutoff p D (localCode p e ψ) := by
  haveI := Fact.mk hp
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold epsLocal conductorCutoff localCode
  simp only [if_neg hp2]
  set a := cexp p ψ with ha
  have hq1 := cexp_quadLocal hp hp2 he
  have hqq := quadLocal_mul_self hp he
  by_cases hD : p ∣ D
  · simp only [if_pos hD]
    by_cases hq : a = 1 ∧ ψ = quadLocal p e
    · rw [if_pos hq, hq.2, hqq, cexp_one]
      simp
    · rw [if_neg hq]
      simp only [Nat.add_zero, Nat.mul_mod_right, show (0 : ℕ) ≠ 1 by norm_num, if_false,
        Nat.mul_div_cancel_left a (by norm_num : 0 < 2)]
      by_cases h0 : a = 0
      · rw [h0, (cexp_eq_zero_iff hp ψ).1 h0, one_mul, hq1]
        simp
      by_cases h1 : a = 1
      · have hle := cexp_mul_le hp ψ (quadLocal p e)
        have hne : cexp p (ψ * quadLocal p e) ≠ 0 := by
          rw [Ne, cexp_eq_zero_iff hp]
          intro h
          apply hq
          refine ⟨h1, ?_⟩
          calc ψ = ψ * quadLocal p e * quadLocal p e := by rw [mul_assoc, hqq, mul_one]
            _ = quadLocal p e := by rw [h, one_mul]
        rw [← ha, h1, hq1] at hle
        rw [h1]
        simp only [max_self] at hle ⊢
        omega
      · rw [cexp_mul_of_lt hp (by omega)]
        omega
  · simp only [if_neg hD, mul_one]
    split_ifs <;> omega

theorem twist {p e D : ℕ} (hp : p.Prime) (he : 1 ≤ e) (h4 : p = 2 → D % 4 = 0 → 2 ≤ e)
    (h8 : p = 2 → D % 8 = 0 → 3 ≤ e) (ψ : DirichletCharacter ℂ (p ^ e)) :
    cexp p (ψ * epsLocal p e D) = conductorCutoff p D (localCode p e ψ) := by
  by_cases hp2 : p = 2
  · subst hp2; exact twist_two (h4 rfl) (h8 rfl) ψ
  · exact twist_odd hp hp2 he ψ

end

end Paper60.CMBridgeWork.EvenCharacterTypes

namespace Paper60.CMBridgeWork.EvenCharacterTypes

open TauCeti Paper60.FullScanSpec Paper60.CMScanSpec

noncomputable section

/-! ## 10. The semantic local factor equals `FullScanSpec.localWeighted` -/

def toSplitting : LocalSplit → Splitting
  | .split => .split
  | .inert => .inert
  | .ram => .ram

theorem vExp_eq (t : LocalSplit) (g : ℕ × ℕ) : vExp t g = (norms (toSplitting t) g.1 g.2).1 := by
  cases t <;> rfl

theorem normExp_eq (t : LocalSplit) (g : ℕ × ℕ) :
    normExp t g = (norms (toSplitting t) g.1 g.2).2 := by
  cases t <;> rfl

theorem pow_succ_sub_pow' (p m : ℕ) (hp : 1 ≤ p) : p ^ (m + 1) - p ^ m = p ^ m * (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

/-- `#(O_{F,p}^×/U(𝔤)) / φ(p^v)` is the integer `ratio` used by the scan. -/
theorem unitIndex_div {p : ℕ} (hp : p.Prime) (t : LocalSplit) (g : ℕ × ℕ) :
    unitIndex p t g / Nat.totient (p ^ vExp t g) = ratio p (toSplitting t) g.1 g.2 := by
  obtain ⟨x, y⟩ := g
  have hφ : ∀ k, 0 < Nat.totient (p ^ k) := fun k ↦ Nat.totient_pos.2 (pow_pos hp.pos k)
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  cases t
  · simp only [unitIndex, vExp, toSplitting, ratio]
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.mul_div_cancel _ (hφ y)]
    · rw [max_eq_left h, min_eq_right h, Nat.mul_div_cancel_left _ (hφ x)]
  · simp only [unitIndex, vExp, toSplitting, ratio]
    rcases x with _ | k
    · simp [rho]
    · rw [if_neg (Nat.succ_ne_zero k), Nat.totient_prime_pow_succ hp]
      have : p ^ (2 * (k + 1)) - p ^ (2 * (k + 1) - 2) =
          (p ^ k * (p + 1)) * (p ^ k * (p - 1)) := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
        rw [show 2 * (k + 1) - 2 = 2 * k by omega, Nat.add_sub_cancel]
        apply Nat.sub_eq_of_eq_add
        ring
      rw [this, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hp.pos _) hp1)]
      simp [rho]
  · simp only [unitIndex, vExp, toSplitting, ratio]
    rcases x with _ | m
    · simp
    · rw [if_neg (Nat.succ_ne_zero m)]
      obtain ⟨w, hw⟩ : ∃ w, (m + 1 + 1) / 2 = w + 1 := ⟨(m + 2) / 2 - 1, by omega⟩
      rw [hw, Nat.totient_prime_pow_succ hp, Nat.add_sub_cancel,
        pow_succ_sub_pow' p m hp.one_lt.le]
      have : p ^ m = p ^ ((m + 1) / 2) * p ^ w := by rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hp.pos _) hp1)]

theorem neg_one_pow_eq_mobiusSign (n : ℕ) : (-1 : ℤ) ^ n = mobiusSign n := by
  unfold mobiusSign
  split_ifs with h
  · exact Even.neg_one_pow (Nat.even_iff.2 h)
  · exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))

/-- `e_p(𝔣_p)` (Möbius sum of `r(𝔤)`) is the scan's `localExact … false`. -/
theorem eLocal_eq_localExact {p : ℕ} (hp : p.Prime) (t : LocalSplit) (s x y : ℕ) :
    eLocal p t s (x, y) = localExact p (toSplitting t) x y s false := by
  have hr : ∀ g : ℕ × ℕ, (rLocal p t s g : ℤ) = if s ≤ (norms (toSplitting t) g.1 g.2).1 then
      (ratio p (toSplitting t) g.1 g.2 : ℤ) else 0 := by
    intro g
    unfold rLocal
    rw [← vExp_eq, ← unitIndex_div hp]
    split_ifs <;> simp
  have hrange : (if t = .split then 2 else 1) = (if toSplitting t = .split then 2 else 1) := by
    cases t <;> rfl
  unfold eLocal localExact
  rw [hrange]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [hr, neg_one_pow_eq_mobiusSign]
  split_ifs <;> simp_all

theorem sum_localIdeals_eq {p : ℕ} (hp : p.Prime) (t : LocalSplit) (e δ s : ℕ) :
    ∑ f ∈ localIdeals e δ t, eLocal p t s f * ((e - δ - normExp t f + 1 : ℕ) : ℤ) =
      ∑ x ∈ Finset.range (e + 1), ∑ y ∈ Finset.range (if toSplitting t = .split then e + 1 else 1),
        (if δ + (norms (toSplitting t) x y).2 ≤ e then
          ((e - δ - (norms (toSplitting t) x y).2 + 1 : ℕ) : ℤ) *
            localExact p (toSplitting t) x y s false else 0) := by
  unfold localIdeals
  rw [Finset.sum_filter, Finset.sum_product]
  have hrange : (if t = .split then e + 1 else 1) = (if toSplitting t = .split then e + 1 else 1) := by
    cases t <;> rfl
  rw [hrange]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [normExp_eq, eLocal_eq_localExact hp]
  split_ifs <;> ring

/-- The splitting type read off the Kronecker symbol agrees with the scan's `splitAt`. -/
theorem splitAt_eq {p D : ℕ} (hp : p.Prime) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    splitAt p D = toSplitting (splitType D p) := by
  unfold splitAt splitType
  by_cases hpD : p ∣ D
  · rw [if_pos hpD]
    have h0 : kroneckerSym (-(D : ℤ)) p = 0 := by
      rw [kroneckerSym_eq_zero_iff, Int.neg_gcd, Int.gcd_natCast_natCast, Nat.gcd_eq_right hpD]
      exact hp.ne_one
    rw [h0]
    rfl
  · rw [if_neg hpD]
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl]
      have h4 := hD.emod_four_eq_zero_or_one
      have hodd : D % 2 = 1 := by omega
      rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
      by_cases h7 : D % 8 = 7
      · have h1 : (-(D : ℤ)) % 8 = 1 := by omega
        have h2 : (-(D : ℤ)) % 2 ≠ 0 := by omega
        rw [if_pos h7, if_neg h2, if_pos (Or.inl h1)]
        rfl
      · have h1 : (-(D : ℤ)) % 8 = 5 := by omega
        have h2 : (-(D : ℤ)) % 2 ≠ 0 := by omega
        rw [if_neg h7, if_neg h2,
          if_neg (show ¬((-(D : ℤ)) % 8 = 1 ∨ (-(D : ℤ)) % 8 = 7) by omega)]
        rfl
    · rw [if_neg hp2]
      haveI := Fact.mk hp
      haveI : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
      rw [kroneckerSym_eq_legendreSym _ p hp2]
      have hne : ((-(D : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_neg]
        exact fun h ↦ hpD (by exact_mod_cast h)
      have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
      have hcast : (((p - D % p) ^ ((p - 1) / 2) : ℕ) : ZMod p) =
          ((-(D : ℤ) : ℤ) : ZMod p) ^ (p / 2) := by
        rw [Nat.cast_pow, Nat.cast_sub (Nat.mod_lt D hp.pos).le, ZMod.natCast_self,
          ZMod.natCast_mod, show (p - 1) / 2 = p / 2 by omega]
        push_cast
        ring
      have key : ∀ x : ℕ, ((x : ZMod p) = 1 ↔ x % p = 1) := fun x ↦ by
        have := ZMod.natCast_eq_natCast_iff' x 1 p
        rw [Nat.cast_one, Nat.mod_eq_of_lt hp.one_lt] at this
        exact this
      have hiff : (p - D % p) ^ ((p - 1) / 2) % p = 1 ↔
          (legendreSym p (-(D : ℤ)) : ZMod p) = 1 := by
        rw [legendreSym.eq_pow, ← hcast, key]
      rcases legendreSym.eq_one_or_neg_one p hne with h | h
      · rw [if_pos (hiff.2 (by rw [h]; simp)), h]
        rfl
      · have hn : ¬ (p - D % p) ^ ((p - 1) / 2) % p = 1 := by
          intro h'
          have := hiff.1 h'
          rw [h] at this
          push_cast at this
          exact ZMod.neg_one_ne_one this
        rw [if_neg hn, h]
        rfl

/-- **Local comparison**: with the splitting type of `ℚ(√-D)` and `s = conductorCutoff`, the
semantic factor `E_p(D, χ)` is the scan's uncorrected local factor. -/
theorem sum_eq_localWeighted {p D : ℕ} (hp : p.Prime) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (e c : ℕ) :
    ∑ f ∈ localIdeals e (D.factorization p) (splitType D p),
      eLocal p (splitType D p) (conductorCutoff p D c) f *
        ((e - D.factorization p - normExp (splitType D p) f + 1 : ℕ) : ℤ) =
      localWeighted p e D c false := by
  rw [sum_localIdeals_eq hp]
  simp only [localWeighted]
  rw [splitAt_eq hp hD]

/-! ## 11. From an actual even character to `evenSelection` -/

theorem unitsEquivPi_neg_one (N : ℕ) [NeZero N] : unitsEquivPi N (-1) = -1 := by
  funext q
  apply Units.ext
  show (ZMod.equivPi N (NeZero.ne N) (-1)) q = -1
  rw [map_neg, map_one]
  rfl

theorem localChar_neg_one (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (q : N.primeFactors) :
    localChar N χ q (-1) = ((χ (localEmb N q (-1)) : ℂˣ) : ℂ) := by
  unfold localChar
  rw [dif_pos q.2]
  have : (-1 : ZMod ((q : ℕ) ^ N.factorization q)) =
      ((-1 : (ZMod ((q : ℕ) ^ N.factorization q))ˣ) : ZMod _) := by simp
  rw [this, MulChar.ofUnitHom_coe]
  rfl

/-- `∏_{p ∣ N} χ_p(-1) = χ(-1)`. -/
theorem prod_localChar_neg_one (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    ∏ p ∈ N.primeFactors, localChar N χ p (-1) = ((χ (-1) : ℂˣ) : ℂ) := by
  rw [← Finset.prod_coe_sort]
  simp_rw [localChar_neg_one]
  rw [← Units.coe_prod, ← map_prod]
  congr 2
  simp only [localEmb, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.mulSingle_apply]
  rw [← map_prod, Finset.univ_prod_mulSingle (fun _ ↦ -1), MulEquiv.symm_apply_eq,
    unitsEquivPi_neg_one]
  rfl

/-- **An actual even character modulo `N` gives an even selection of local types.** -/
theorem evenSelection_code (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (hχ : IsEvenChar χ) :
    evenSelection N (code N χ) := by
  have hloc : ∀ p ∈ N.primeFactors, localType p (N.factorization p) (code N χ p) ∧
      parityAllowed p (code N χ p) (decide (localChar N χ p (-1) = -1)) :=
    fun p hp ↦ localType_parity (Nat.prime_of_mem_primeFactors hp) (localChar N χ p)
  refine ⟨fun p hp ↦ (hloc p hp).1, fun p ↦ decide (localChar N χ p (-1) = -1),
    fun p hp ↦ (hloc p hp).2, ?_⟩
  have hval : ∀ p, localChar N χ p (-1) =
      (-1 : ℂ) ^ (decide (localChar N χ p (-1) = -1)).toNat := by
    intro p
    rcases mul_self_eq_one_iff.1 (apply_neg_one_sq (localChar N χ p)) with h | h
    · simp [h, show (1 : ℂ) ≠ -1 by norm_num]
    · simp [h]
  have hprod := prod_localChar_neg_one N χ
  rw [show χ (-1) = 1 from hχ, Units.val_one,
    Finset.prod_congr rfl fun p _ ↦ hval p, Finset.prod_pow_eq_pow_sum] at hprod
  exact Nat.even_iff.1 ((neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).1 hprod)

/-! ## 12. `B(χ)` and `paperScore`; named inputs -/

theorem mem_discSet {N D : ℕ} :
    D ∈ discSet N ↔ (D ∣ N ∧ N ≠ 0) ∧ Int.IsFundamentalDiscr (-(D : ℤ)) := by
  classical
  simp [discSet]

/-- **Named input (local components of `ε_F`).** For a fundamental `-D` with `D ∣ N` and `p ∣ N`,
the `p`-component of `ε_F = (-D/·)` (raised to level `N`) is the explicit local character
`epsLocal`: trivial if `p ∤ D`, the quadratic character mod `p` for odd `p ∣ D`, `χ_{-4}` if
`v_2(D) = 2`, and `χ_{-8}` resp. `χ_8` if `v_2(D) = 3` and `D/8 ≡ 1` resp. `3 (mod 4)`. -/
def EpsLocalId : Prop :=
  ∀ (N : ℕ) [NeZero N] (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) → D ∣ N →
    ∀ p ∈ N.primeFactors, localChar N (epsChar N D).toUnitHom p = epsLocal p (N.factorization p) D

/-- **Named input (conductor is local).** `v_p(cond ψ)` is the conductor exponent of `ψ_p`. -/
def ConductorLocal : Prop :=
  ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N), ∀ p ∈ N.primeFactors,
    ψ.conductor.factorization p = cexp p (localChar N ψ.toUnitHom p)

theorem sExp_eq (H : EpsLocalId) (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) {D : ℕ}
    (hD : D ∈ discSet N) {p : ℕ} (hp : p ∈ N.primeFactors) :
    sExp N D χ p = conductorCutoff p D (code N χ p) := by
  obtain ⟨⟨hDN, hN0⟩, hfund⟩ := mem_discSet.1 hD
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ N.factorization p :=
    (hpr.dvd_iff_one_le_factorization hN0).1 (Nat.dvd_of_mem_primeFactors hp)
  unfold sExp code
  rw [H N D hfund hDN p hp]
  refine twist hpr he (fun h2 h4 ↦ ?_) (fun h2 h8 ↦ ?_) _
  · subst h2
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hN0).1
      (dvd_trans (by norm_num; exact Nat.dvd_of_mod_eq_zero h4) hDN)
  · subst h2
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hN0).1
      (dvd_trans (by norm_num; exact Nat.dvd_of_mod_eq_zero h8) hDN)

/-- **Semantic `B(χ)` = `paperScore`** of the selection of local types of `χ`. -/
theorem BSem_eq_paperScore (H : EpsLocalId) (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    BSem N χ = paperScore N (code N χ) := by
  unfold BSem paperScore
  refine Finset.sum_congr (by ext D; simp [discSet]) fun D hD ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  unfold EFacSem
  rw [sExp_eq H N χ hD hp]
  exact sum_eq_localWeighted (Nat.prime_of_mem_primeFactors hp) (mem_discSet.1 hD).2 _ _

theorem localChar_mul (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (ε : DirichletCharacter ℂ N)
    (p : ℕ) : localChar N (MulChar.ofUnitHom χ * ε).toUnitHom p =
      localChar N χ p * localChar N ε.toUnitHom p := by
  unfold localChar
  split_ifs with hp
  · apply MulChar.ext
    intro u
    simp [MulChar.ofUnitHom_coe]
  · simp

theorem condExp_eq_sExp (HC : ConductorLocal) (N : ℕ) [NeZero N] (D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    {p : ℕ} (hp : p ∈ N.primeFactors) : condExp N D χ p = sExp N D χ p := by
  unfold condExp sExp
  rw [HC N _ p hp, localChar_mul]

/-- DimensionBridge's `B(χ)` (global conductor valuations) equals the local semantic `B(χ)`. -/
theorem B_eq_BSem (HC : ConductorLocal) (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    B N χ = BSem N χ := by
  unfold B BSem
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  unfold EFactor EFacSem
  rw [condExp_eq_sExp HC N D χ hp]

/-! ## 13. The typed bridge to `Global69Bound` -/

/-- Typed bridge: `Goal.Global69Bound` (proved as `FullScanWork.Global69Bound.result`) applied to
the selection of local types of an actual even character. -/
theorem global_bound (HG : Goal.Global69Bound) (N : ℕ) [NeZero N] (h200 : 200 < N)
    (hN : N ∉ Levels.exactLevels) (χ : (ZMod N)ˣ →* ℂˣ) (hχ : IsEvenChar χ) :
    2 * paperScore N (code N χ) + 1 < (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ) :=
  HG N h200 hN _ (evenSelection_code N χ hχ)

/-! ## 14. Both conductor-eight twists, stated explicitly -/

theorem conductor_eight_twists {e : ℕ} (he : 3 ≤ e) (ψ : DirichletCharacter ℂ (2 ^ e)) :
    cexp 2 (ψ * chi8 2 e) = twistEight (localCode 2 e ψ % 2) (localCode 2 e ψ / 2) 0 ∧
    cexp 2 (ψ * chiM8 2 e) = twistEight (localCode 2 e ψ % 2) (localCode 2 e ψ / 2) 1 := by
  have h24 := twist_two (D := 24) (fun _ ↦ by omega) (fun _ ↦ he) ψ
  have h8 := twist_two (D := 8) (fun _ ↦ by omega) (fun _ ↦ he) ψ
  unfold epsLocal conductorCutoff at h24 h8
  simp only [↓reduceIte, show (24 : ℕ) % 8 = 0 from rfl, show (24 : ℕ) / 8 % 4 = 3 from rfl,
    show (8 : ℕ) % 8 = 0 from rfl, show (8 : ℕ) / 8 % 4 = 1 from rfl] at h24 h8
  exact ⟨h24, h8⟩

/-! ## 15. Stage endpoint -/

/-- **Stage EvenCharacterTypes endpoint.**
1. Every actual even character `χ` of `(ℤ/N)ˣ` gives, through the local types of its CRT local
   components `χ_p`, a selection `code N χ` with `FullScanSpec.evenSelection N (code N χ)`.
2. For every actual local character `ψ` modulo `p^e`, the conductor exponent of `ψ ε_{F,p}`
   (`ε_{F,p} = epsLocal p e D`) is the scan's `conductorCutoff p D (localCode p e ψ)`.
3. Both conductor-eight twists (`χ_8` and `χ_{-8}`) are given by `twistEight … 0` and `… 1`.
4. The semantic local factor `E_p(D, χ)` (Möbius sum over local ideals, with the splitting
   read off the Kronecker symbol) is the scan's `localWeighted … false`.
5. Given `EpsLocalId`, the semantic `B(χ)` equals `paperScore N (code N χ)`; given
   `ConductorLocal`, DimensionBridge's `B(χ)` equals the semantic one.
6. Typed bridge: from `Goal.Global69Bound` (= `FullScanWork.Global69Bound.result`), above
   level 200 outside `Levels.exactLevels`, `2 B(χ) + 1 < g(X₀(N))`, and every `d ≤ B(χ)` (such as
   `dim S₂(N, χ)^CM` from DimensionBridge) satisfies `2 d + 1 < g(X₀(N))`. -/
theorem result :
    (∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ), IsEvenChar χ → evenSelection N (code N χ)) ∧
    (∀ (p e D : ℕ) (ψ : DirichletCharacter ℂ (p ^ e)), p.Prime → 1 ≤ e →
      (p = 2 → D % 4 = 0 → 2 ≤ e) → (p = 2 → D % 8 = 0 → 3 ≤ e) →
      cexp p (ψ * epsLocal p e D) = conductorCutoff p D (localCode p e ψ)) ∧
    (∀ (e : ℕ) (ψ : DirichletCharacter ℂ (2 ^ e)), 3 ≤ e →
      cexp 2 (ψ * chi8 2 e) = twistEight (localCode 2 e ψ % 2) (localCode 2 e ψ / 2) 0 ∧
      cexp 2 (ψ * chiM8 2 e) = twistEight (localCode 2 e ψ % 2) (localCode 2 e ψ / 2) 1) ∧
    (∀ (p D e c : ℕ), p.Prime → Int.IsFundamentalDiscr (-(D : ℤ)) →
      ∑ f ∈ localIdeals e (D.factorization p) (splitType D p),
        eLocal p (splitType D p) (conductorCutoff p D c) f *
          ((e - D.factorization p - normExp (splitType D p) f + 1 : ℕ) : ℤ) =
        localWeighted p e D c false) ∧
    (EpsLocalId → ∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ),
      BSem N χ = paperScore N (code N χ)) ∧
    (ConductorLocal → ∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ), B N χ = BSem N χ) ∧
    (Goal.Global69Bound → ∀ (N : ℕ) [NeZero N], 200 < N → N ∉ Levels.exactLevels →
      ∀ χ : (ZMod N)ˣ →* ℂˣ, IsEvenChar χ →
        2 * paperScore N (code N χ) + 1 < (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ) ∧
        (EpsLocalId → 2 * BSem N χ + 1 < (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ)) ∧
        (EpsLocalId → ConductorLocal → ∀ d : ℤ, d ≤ B N χ →
          2 * d + 1 < (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ))) := by
  refine ⟨fun N _ χ hχ ↦ evenSelection_code N χ hχ,
    fun p e D ψ hp he h4 h8 ↦ twist hp he h4 h8 ψ,
    fun e ψ he ↦ conductor_eight_twists he ψ,
    fun p D e c hp hD ↦ sum_eq_localWeighted hp hD e c,
    fun H N _ χ ↦ BSem_eq_paperScore H N χ,
    fun HC N _ χ ↦ B_eq_BSem HC N χ, ?_⟩
  intro HG N _ h200 hN χ hχ
  have hg := global_bound HG N h200 hN χ hχ
  refine ⟨hg, fun H ↦ ?_, fun H HC d hd ↦ ?_⟩
  · rw [BSem_eq_paperScore H]; exact hg
  · rw [B_eq_BSem HC, BSem_eq_paperScore H] at hd
    linarith

end

end Paper60.CMBridgeWork.EvenCharacterTypes
