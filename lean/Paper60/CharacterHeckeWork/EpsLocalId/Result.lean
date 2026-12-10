import Paper60.CharacterHeckeWork.ConductorLocal.Result
import Paper60.CMBridgeWork.BridgeAssembly.Result

/-! # Stage EpsLocalId (parent C11)

The CRT local components of the Kronecker character `ε_F = (-D/·)` of a fundamental
discriminant `-D` (raised to level `N`, `D ∣ N`) are the explicit local characters
`EvenCharacterTypes.epsLocal`: trivial at `p ∤ D`, the quadratic character mod `p` at odd `p ∣ D`,
`χ_{-4}` if `v_2(D) = 2`, and `χ_{-8}` resp. `χ_8` if `v_2(D) = 3` and `D/8 ≡ 1` resp. `3 (mod 4)`.

Proof: evaluate at the CRT lift `n` of `localEmb u` (`n ≡ u mod p^{v_p N}`, `n ≡ 1` at the other
primes, so `n ≡ 1 mod D/p^{v_p D}`), split `-D = d₀ · m` with `d₀ ∈ {p^*, -4, -8, 8}` and `m` a
discriminant of modulus `D/p^{v_p D}`, kill `(m/n)` by periodicity, and evaluate `(p^*/n)` by
quadratic reciprocity (`kroneckerSym_eq_jacobiSym_natAbs`) and `(-4/n), (±8/n)` by the
supplementary laws. See `HANDOFF.md`. -/

set_option linter.deprecated false
set_option linter.style.haveILetI false

namespace Paper60.CharacterHeckeWork.EpsLocalId

open TauCeti ZMod

noncomputable section

/-! ## 1. Kronecker-symbol evaluations (quadratic reciprocity and supplementary laws) -/

/-- A discriminant symbol `(m/·)` is `1` at `n ≡ 1 (mod m)` (periodicity modulo `|m|`). -/
theorem kron_eq_one_of_dvd {m : ℤ} (hm : m % 4 = 0 ∨ m % 4 = 1) {n : ℤ} (h : m ∣ n - 1) :
    kroneckerSym m n = 1 := by
  have hm' : m ≡ 0 [ZMOD 4] ∨ m ≡ 1 [ZMOD 4] := hm
  rw [kroneckerSym_mod_right' hm' (Int.modEq_iff_dvd.mpr h).symm, kroneckerSym_one_right]

/-- Splitting `ps · m` with `ps ≡ 1 (mod 4)` and `n ≡ 1 (mod m)`: `(ps m / n) = J(n | |ps|)`
(quadratic reciprocity in the form `kroneckerSym_eq_jacobiSym_natAbs`). -/
theorem kron_split {ps m : ℤ} (hps : ps % 4 = 1) (hm0 : m ≠ 0)
    (hD : (ps * m) % 4 = 0 ∨ (ps * m) % 4 = 1) {n : ℤ} (hn : m ∣ n - 1) :
    kroneckerSym (ps * m) n = jacobiSym n ps.natAbs := by
  have hps0 : ps ≠ 0 := by rintro rfl; simp at hps
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 := by
    rwa [Int.mul_emod, hps, one_mul, Int.emod_emod] at hD
  rw [kroneckerSym_mul_left hps0 hm0, kron_eq_one_of_dvd hm4 hn, mul_one,
    kroneckerSym_eq_jacobiSym_natAbs (show ps ≡ 1 [ZMOD 4] from hps)]

theorem two_gcd_odd {n : ℕ} (hn : Odd n) : ((2 : ℤ)).gcd n = 1 := by
  have : Nat.gcd 2 n = 1 := by
    rw [Nat.gcd_comm]; exact Nat.coprime_two_right.mpr hn
  simpa [Int.gcd] using this

theorem jacobi_neg_four {n : ℕ} (hn : Odd n) : jacobiSym (-4) n = χ₄ n := by
  rw [show (-4 : ℤ) = -1 * 2 ^ 2 by norm_num, jacobiSym.mul_left,
    jacobiSym.sq_one' (two_gcd_odd hn), mul_one, jacobiSym.at_neg_one hn]

theorem jacobi_neg_eight {n : ℕ} (hn : Odd n) : jacobiSym (-8) n = χ₄ n * χ₈ n := by
  rw [show (-8 : ℤ) = -1 * 2 * 2 ^ 2 by norm_num, jacobiSym.mul_left,
    jacobiSym.sq_one' (two_gcd_odd hn), mul_one, jacobiSym.mul_left, jacobiSym.at_neg_one hn,
    jacobiSym.at_two hn]

theorem jacobi_eight {n : ℕ} (hn : Odd n) : jacobiSym 8 n = χ₈ n := by
  rw [show (8 : ℤ) = 2 * 2 ^ 2 by norm_num, jacobiSym.mul_left,
    jacobiSym.sq_one' (two_gcd_odd hn), mul_one, jacobiSym.at_two hn]

/-- **Odd `p ∣ D`.** For `n ≡ 1 (mod D/p)`, `(-D/n) = J(n | p) = (n/p)`. -/
theorem kron_odd_prime {D p : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpD : p ∣ D) {n : ℤ} (hn : ((D / p : ℕ) : ℤ) ∣ n - 1) :
    kroneckerSym (-(D : ℤ)) n = jacobiSym n p := by
  obtain ⟨D', rfl⟩ := hpD
  have hD0 : D' ≠ 0 := by
    rintro rfl; exact hD.ne_zero (by simp)
  rw [Nat.mul_div_cancel_left _ hp.pos] at hn
  have hD4 := hD.emod_four_eq_zero_or_one
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
  · have := kron_split (ps := p) (m := -D') (by omega) (by simpa using hD0)
      (by push_cast at hD4 ⊢; rwa [mul_neg]) (n := n) (by rwa [Int.neg_dvd])
    push_cast at this ⊢
    rwa [mul_neg, Int.natAbs_natCast] at this
  · have := kron_split (ps := -p) (m := D') (by omega) (by simpa using hD0)
      (by push_cast at hD4 ⊢; rwa [neg_mul]) (n := n) hn
    push_cast at this ⊢
    rwa [neg_mul, Int.natAbs_neg, Int.natAbs_natCast] at this

/-- **`v_2(D) = 2`.** For odd `n ≡ 1 (mod D/4)`, `(-D/n) = χ_{-4}(n)`. -/
theorem kron_two_four {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (h4 : D % 4 = 0)
    (h8 : D % 8 ≠ 0) {n : ℕ} (hn : Odd n) (h : ((D / 4 : ℕ) : ℤ) ∣ n - 1) :
    kroneckerSym (-(D : ℤ)) n = χ₄ n := by
  obtain ⟨k, rfl⟩ : 4 ∣ D := Nat.dvd_of_mod_eq_zero h4
  rw [Nat.mul_div_cancel_left _ (by norm_num)] at h
  have hk := (hD.2.1 (-(k : ℤ)) (by push_cast; ring)).2
  have hk0 : k ≠ 0 := by omega
  rw [show (-((4 * k : ℕ) : ℤ)) = -4 * k by push_cast; ring,
    kroneckerSym_mul_left (by norm_num) (by exact_mod_cast hk0), kron_eq_one_of_dvd (by omega) h,
    mul_one, kroneckerSym_eq_jacobiSym _ hn, jacobi_neg_four hn]

/-- **`v_2(D) = 3`, both conductor-eight characters.** For odd `n ≡ 1 (mod D/8)`,
`(-D/n) = χ_{-8}(n) = χ_{-4}(n) χ_8(n)` if `D/8 ≡ 1 (mod 4)` and `χ_8(n)` if `D/8 ≡ 3 (mod 4)`. -/
theorem kron_two_eight {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (h8 : D % 8 = 0)
    {n : ℕ} (hn : Odd n) (h : ((D / 8 : ℕ) : ℤ) ∣ n - 1) :
    kroneckerSym (-(D : ℤ)) n = if D / 8 % 4 = 1 then χ₄ n * χ₈ n else χ₈ n := by
  obtain ⟨k, rfl⟩ : 8 ∣ D := Nat.dvd_of_mod_eq_zero h8
  rw [Nat.mul_div_cancel_left _ (by norm_num)] at h ⊢
  have hk := (hD.2.1 (-(2 * k : ℤ)) (by push_cast; ring)).1
  have hk0 : k ≠ 0 := by omega
  split_ifs with h1
  · rw [show (-((8 * k : ℕ) : ℤ)) = -8 * k by push_cast; ring,
      kroneckerSym_mul_left (by norm_num) (by exact_mod_cast hk0),
      kron_eq_one_of_dvd (by omega) h, mul_one, kroneckerSym_eq_jacobiSym _ hn,
      jacobi_neg_eight hn]
  · have h3 : k % 4 = 3 := by
      by_contra h3
      exact hk ⟨-(k / 2), by omega⟩
    rw [show (-((8 * k : ℕ) : ℤ)) = 8 * (-k) by push_cast; ring,
      kroneckerSym_mul_left (by norm_num) (by simpa using hk0),
      kron_eq_one_of_dvd (m := -(k : ℤ)) (by omega) (by rwa [Int.neg_dvd]),
      mul_one, kroneckerSym_eq_jacobiSym _ hn, jacobi_eight hn]

/-! ## 2. Valuations of fundamental discriminants -/

theorem factorization_two_mul_odd (a : ℕ) {k : ℕ} (hk : Odd k) :
    (2 ^ a * k).factorization 2 = a := by
  rw [Nat.factorization_mul (by positivity) hk.pos.ne', Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by
      rintro ⟨c, rfl⟩; exact (Nat.not_even_iff_odd.mpr hk) (even_two_mul c)),
    add_zero]

theorem factorization_odd_prime {D p : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hp : p.Prime) (hp2 : p ≠ 2) (hpD : p ∣ D) : D.factorization p = 1 := by
  have hD0 : D ≠ 0 := by rintro rfl; exact hD.ne_zero (by simp)
  have h1 : 1 ≤ D.factorization p := (hp.dvd_iff_one_le_factorization hD0).mp hpD
  have h2 : ¬ 2 ≤ D.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hD0]
    intro h
    apply hD.2.2 p hp (hp.odd_of_ne_two hp2)
    rw [Int.dvd_neg]; exact_mod_cast h
  omega

theorem odd_div_four {D : ℕ} (h4 : D % 4 = 0) (h8 : D % 8 ≠ 0) : Odd (D / 4) :=
  Nat.odd_iff.mpr (by omega)

theorem odd_div_eight {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (h8 : D % 8 = 0) :
    Odd (D / 8) := by
  have hk := (hD.2.1 (-(2 * ((D / 8 : ℕ) : ℤ))) (by push_cast; omega)).1
  exact Nat.odd_iff.mpr (by by_contra h; exact hk ⟨-((D / 8 : ℕ) / 2 : ℕ), by push_cast; omega⟩)

theorem two_pow_dvd_factorization {N a : ℕ} [NeZero N] (h : 2 ^ a ∣ N) :
    a ≤ N.factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne N)).mp h

/-! ## 3. The CRT lift of `localEmb u` -/

open Paper60.CMBridgeWork.EvenCharacterTypes Paper60.CharacterHeckeWork.ConductorLocal

/-- `ε_{F,p}(u) = (-D / n)` for the CRT lift `n = (localEmb u).val`. -/
theorem localChar_epsChar_apply {N : ℕ} [NeZero N] {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hDN : D ∣ N) {p : ℕ} (hp : p ∈ N.primeFactors)
    (u : (ZMod (p ^ N.factorization p))ˣ) :
    localChar N (epsChar N D).toUnitHom p u =
      ((kroneckerSym (-(D : ℤ)) ((localEmb N ⟨p, hp⟩ u : ZMod N).val : ℤ) : ℤ) : ℂ) := by
  simp only [localChar, dif_pos hp, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MulChar.coe_toUnitHom]
  rw [epsChar, dif_pos ⟨hD, hDN⟩, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    ← ZMod.natCast_val]
  exact kroneckerChar_natCast (R := ℂ) _ _ _

/-- The lift `n` is `u` modulo `p ^ v_p(N)`. -/
theorem localEmb_val_cast {N : ℕ} [NeZero N] {p : ℕ} (hp : p ∈ N.primeFactors)
    (u : (ZMod (p ^ N.factorization p))ˣ) :
    (((localEmb N ⟨p, hp⟩ u : ZMod N).val : ℕ) : ZMod (p ^ N.factorization p)) = u := by
  have h := localEmb_cast N ⟨p, hp⟩ u ⟨p, hp⟩
  rw [Pi.mulSingle_eq_same, ← ZMod.natCast_zmod_val (localEmb N ⟨p, hp⟩ u : ZMod N),
    map_natCast] at h
  exact h

/-- The lift `n` is `1` modulo the prime-to-`p` part `D / p ^ v_p(D)` of `D`. -/
theorem localEmb_val_dvd {N : ℕ} [NeZero N] {D : ℕ} (hDN : D ∣ N) (hD0 : D ≠ 0) {p : ℕ}
    (hp : p ∈ N.primeFactors) (u : (ZMod (p ^ N.factorization p))ˣ) :
    ((D / p ^ D.factorization p : ℕ) : ℤ) ∣ ((localEmb N ⟨p, hp⟩ u : ZMod N).val : ℤ) - 1 := by
  set d := D / p ^ D.factorization p with hd_def
  set w := (localEmb N ⟨p, hp⟩ u : ZMod N) with hw
  have hd : d ∣ N := (Nat.ordCompl_dvd D p).trans hDN
  have hd0 : d ≠ 0 := (Nat.ordCompl_pos p hD0).ne'
  have hfac : d.factorization = D.factorization.erase p := Nat.factorization_ordCompl D p
  have key : ZMod.castHom hd (ZMod d) w = 1 := by
    rw [castHom_eq_one_iff hd hd0]
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      have h0 : q ^ d.factorization q = 1 := by rw [hfac, Finsupp.erase_same, pow_zero]
      rw [castHom_eq_one_congr h0 _ (one_dvd N)]
      exact Subsingleton.elim _ _
    · have hle : d.factorization q ≤ N.factorization q := by
        rw [hfac, Finsupp.erase_ne hqp]
        exact (Nat.factorization_le_iff_dvd hD0 (NeZero.ne N)).mpr hDN q
      rw [← castHom_castHom (Nat.ordProj_dvd N q) (pow_dvd_pow q hle), hw]
      erw [localEmb_cast N ⟨p, hp⟩ u ⟨q, hq⟩]
      rw [Pi.mulSingle_eq_of_ne (by simpa using hqp), Units.val_one, map_one]
  have h3 : ((w.val : ℕ) : ZMod d) = 1 := by
    have := key
    rwa [← ZMod.natCast_zmod_val w, map_natCast] at this
  have h2 : ((1 : ℤ) : ZMod d) = ((w.val : ℤ) : ZMod d) := by
    rw [Int.cast_one, Int.cast_natCast, h3]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ d).mp h2

/-! ## 4. Values of the explicit local characters -/

theorem chiM4_apply {e : ℕ} (he : 2 ≤ e) (u : (ZMod (2 ^ e))ˣ) {n : ℕ}
    (hn : (n : ZMod (2 ^ e)) = u) : chiM4 2 e u = ((χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
  rw [chiM4, dif_pos ⟨rfl, he⟩, DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hn,
    ZMod.cast_natCast (show 4 ∣ 2 ^ e from (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_dvd_pow 2 he),
    MulChar.ringHomComp_apply, eq_intCast]

theorem chi8_apply {e : ℕ} (he : 3 ≤ e) (u : (ZMod (2 ^ e))ˣ) {n : ℕ}
    (hn : (n : ZMod (2 ^ e)) = u) : chi8 2 e u = ((χ₈ (n : ZMod 8) : ℤ) : ℂ) := by
  rw [chi8, dif_pos ⟨rfl, he⟩, DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hn,
    ZMod.cast_natCast (show 8 ∣ 2 ^ e from (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_dvd_pow 2 he),
    MulChar.ringHomComp_apply, eq_intCast]

theorem quadLocal_apply {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (u : (ZMod (p ^ e))ˣ) {n : ℕ}
    (hn : (n : ZMod (p ^ e)) = u) : quadLocal p e u = ((jacobiSym n p : ℤ) : ℂ) := by
  haveI := Fact.mk hp
  rw [quadLocal, dif_pos ⟨hp, he⟩, DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hn,
    ZMod.cast_natCast (dvd_pow_self p (by omega)), MulChar.ringHomComp_apply, eq_intCast,
    ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]

theorem odd_of_cast_unit {e n : ℕ} (he : 1 ≤ e) (u : (ZMod (2 ^ e))ˣ)
    (hn : (n : ZMod (2 ^ e)) = u) : Odd n := by
  have h := (ZMod.isUnit_iff_coprime n (2 ^ e)).mp (hn ▸ u.isUnit)
  exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) h)

/-! ## 5. Stage endpoint -/

/-- **EpsLocalId.** For every fundamental discriminant `-D` with `D ∣ N` and every prime `p ∣ N`,
the CRT `p`-component of `ε_F = (-D/·)` is `epsLocal p (v_p N) D`. -/
theorem result : Paper60.CMBridgeWork.EvenCharacterTypes.EpsLocalId := by
  intro N _ D hD hDN p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hD0 : D ≠ 0 := by rintro rfl; exact hD.ne_zero (by simp)
  have hD4 := hD.emod_four_eq_zero_or_one
  apply MulChar.ext
  intro u
  rw [localChar_epsChar_apply hD hDN hp u]
  have hcast := localEmb_val_cast hp u
  have hdvd := localEmb_val_dvd hDN hD0 hp u
  set n := (localEmb N ⟨p, hp⟩ u : ZMod N).val
  -- the case `p ∤ D`: `n ≡ 1 (mod D)`
  have coprime_case : ¬ p ∣ D → (kroneckerSym (-(D : ℤ)) n : ℂ) =
      (1 : DirichletCharacter ℂ (p ^ N.factorization p)) (u : ZMod (p ^ N.factorization p)) := by
    intro hpD
    rw [Nat.factorization_eq_zero_of_not_dvd hpD, pow_zero, Nat.div_one] at hdvd
    rw [MulChar.one_apply_coe, kron_eq_one_of_dvd hD4 (by rwa [Int.neg_dvd]), Int.cast_one]
  unfold epsLocal
  split_ifs with h2 h8 h81 h4 hpD
  · -- `v_2(D) = 3`, `D/8 ≡ 1 (mod 4)`: `χ_{-8}`
    subst h2
    have he : 3 ≤ N.factorization 2 := two_pow_dvd_factorization
      ((show 2 ^ 3 ∣ D from Nat.dvd_of_mod_eq_zero (by omega)).trans hDN)
    have hodd := odd_div_eight hD h8
    have hv : D.factorization 2 = 3 := by
      have := factorization_two_mul_odd 3 hodd
      rwa [show 2 ^ 3 * (D / 8) = D by omega] at this
    rw [hv, show 2 ^ 3 = 8 by norm_num] at hdvd
    rw [kron_two_eight hD h8 (odd_of_cast_unit (by omega) u hcast) hdvd, if_pos h81, chiM8,
      MulChar.mul_apply, chiM4_apply (by omega) u hcast, chi8_apply he u hcast]
    push_cast; rfl
  · -- `v_2(D) = 3`, `D/8 ≡ 3 (mod 4)`: `χ_8`
    subst h2
    have he : 3 ≤ N.factorization 2 := two_pow_dvd_factorization
      ((show 2 ^ 3 ∣ D from Nat.dvd_of_mod_eq_zero (by omega)).trans hDN)
    have hodd := odd_div_eight hD h8
    have hv : D.factorization 2 = 3 := by
      have := factorization_two_mul_odd 3 hodd
      rwa [show 2 ^ 3 * (D / 8) = D by omega] at this
    rw [hv, show 2 ^ 3 = 8 by norm_num] at hdvd
    rw [kron_two_eight hD h8 (odd_of_cast_unit (by omega) u hcast) hdvd, if_neg h81,
      chi8_apply he u hcast]
  · -- `v_2(D) = 2`: `χ_{-4}`
    subst h2
    have he : 2 ≤ N.factorization 2 := two_pow_dvd_factorization
      ((show 2 ^ 2 ∣ D from Nat.dvd_of_mod_eq_zero (by omega)).trans hDN)
    have hodd := odd_div_four h4 h8
    have hv : D.factorization 2 = 2 := by
      have := factorization_two_mul_odd 2 hodd
      rwa [show 2 ^ 2 * (D / 4) = D by omega] at this
    rw [hv, show 2 ^ 2 = 4 by norm_num] at hdvd
    rw [kron_two_four hD h4 h8 (odd_of_cast_unit (by omega) u hcast) hdvd,
      chiM4_apply he u hcast]
  · -- `D` odd: trivial at `2`
    subst h2
    exact coprime_case (by omega)
  · -- odd `p ∣ D`: the quadratic character mod `p`
    have he : 1 ≤ N.factorization p :=
      (hpp.dvd_iff_one_le_factorization (NeZero.ne N)).mp (Nat.dvd_of_mem_primeFactors hp)
    rw [factorization_odd_prime hD hpp h2 hpD, pow_one] at hdvd
    rw [kron_odd_prime hD hpp h2 hpD hdvd, quadLocal_apply hpp he u hcast]
  · -- odd `p ∤ D`: trivial
    exact coprime_case hpD

/-! ## 6. Downstream compositions (partial results, separate names) -/

open Paper60.FullScanSpec Paper60.CMBridgeWork

/-- `s_p(D, χ) = conductorCutoff p D (code N χ p)`, unconditionally. -/
theorem sExp_eq' (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) {D : ℕ}
    (hD : D ∈ EvenCharacterTypes.discSet N) {p : ℕ} (hp : p ∈ N.primeFactors) :
    EvenCharacterTypes.sExp N D χ p = conductorCutoff p D (EvenCharacterTypes.code N χ p) :=
  EvenCharacterTypes.sExp_eq result N χ hD hp

/-- The semantic `B(χ)` equals the scan's `paperScore` of the local types, unconditionally. -/
theorem BSem_eq_paperScore (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    EvenCharacterTypes.BSem N χ = paperScore N (EvenCharacterTypes.code N χ) :=
  EvenCharacterTypes.BSem_eq_paperScore result N χ

/-- DimensionBridge's `B(χ)` (manuscript Prop. 6.3) equals the scan's `paperScore`,
unconditionally (`EpsLocalId` from this stage, `ConductorLocal` from stage ConductorLocal). -/
theorem DB_B_eq_paperScore (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    DimensionBridge.B N χ = paperScore N (EvenCharacterTypes.code N χ) := by
  rw [BridgeAssembly.B_eq_EC, ConductorLocal.B_eq_BSem, BSem_eq_paperScore]

/-- Proposition 6.3's bound in scan form, keeping `RibetHeckeCount` explicit:
`dim S₂(N, χ)^CM ≤ paperScore N (code N χ)` for even `χ`. -/
theorem finrank_cm_le_paperScore (HR : DimensionBridge.RibetHeckeCount) (N : ℕ) [NeZero N]
    (χ : (ZMod N)ˣ →* ℂˣ) (hχ : DimensionBridge.IsEvenChar χ) :
    (Module.finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) ≤
      paperScore N (EvenCharacterTypes.code N χ) := by
  rw [← DB_B_eq_paperScore]
  exact (DimensionBridge.result HR N χ hχ).2.1

/-- Composition with `Global69Bound` and BridgeAssembly, with `RibetHeckeCount` explicit:
`2 dim S₂(N, χ)^CM + 1 < g(X₀(N))` for even `χ`, `N > 200`, `N ∉ exactLevels`. The other two
inputs (`EpsLocalId`, `ConductorLocal`) are discharged. -/
theorem cm_genus_bound_of_even (HG : Goal.Global69Bound) (HR : DimensionBridge.RibetHeckeCount)
    (N : ℕ) [NeZero N] (h200 : 200 < N) (hN : N ∉ Levels.exactLevels) (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : DimensionBridge.IsEvenChar χ) :
    2 * (Module.finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) + 1 <
      (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ) :=
  BridgeAssembly.two_mul_finrank_add_one_lt_genus_of_even HG result ConductorLocal.result HR N
    h200 hN χ hχ

/-- The hypothesis `2 M(N) < g(X₀(N)) − 1` of Lemma 6.6 for every character, from
`Global69Bound` and BridgeAssembly's `CMInputs` (which implies `RibetHeckeCount`). -/
theorem cm_genus_bound (HG : Goal.Global69Bound) (H : BridgeAssembly.CMInputs) (N : ℕ)
    [NeZero N] (h200 : 200 < N) (hN : N ∉ Levels.exactLevels) (χ : (ZMod N)ˣ →* ℂˣ) :
    2 * (Module.finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) + 1 <
      (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ) :=
  BridgeAssembly.two_mul_finrank_add_one_lt_genus HG result ConductorLocal.result H N h200 hN χ

end

end Paper60.CharacterHeckeWork.EpsLocalId
