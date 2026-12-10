import NormalizerDelta.StatementsStar
import Paper60.Congruence

/-!
# Remark 9.3: no Atkin–Lehner failure for square-free `N < 65`

For square-free `0 < N < 65`, every subgroup `Δ ≤ (ℤ/Nℤ)ˣ` with `-1 ∈ Δ` and every exact divisor
`Q ∥ N`, the CRT involution `ι_Q` (inversion on the `Q`-components of `(ℤ/N)ˣ ≅ (ℤ/Q)ˣ × (ℤ/(N/Q))ˣ`)
maps `Δ` onto itself.  By normalizer-lean's criterion `al_mem_normG_iff` (and, for the Zemel form,
`conj_mem_normG_iff` with `h*_Δ = 1`), every Atkin–Lehner element `w_Q` of level `N` normalizes
`Γ_Δ(N)`.

Proof strategy (no subgroup enumeration is needed):

* Reduction: it suffices that for every unit `d`, `ι_Q(d) ∈ ⟨-1, d⟩`, i.e. `ι_Q(d) = ±d^j` for some
  `j`.  Then `ι_Q(Δ) ⊆ Δ` for every `Δ ∋ -1`, and the reverse inclusion follows from uniqueness of
  `ι_Q(d)` (CRT) and symmetry.  (`isIotaStable_of_closure`.)  This condition is also necessary
  (take `Δ = ⟨-1, d⟩`), so the check is exactly the statement for all signed `Δ`.
* Exhaustive computation: `okLevel N` searches, for every exact divisor `Q` and every residue
  `a` coprime to `N`, the powers `±a^j mod N` (`j < N`) for one satisfying the defining congruences of
  `ι_Q(a)` modulo `Q` and `N/Q`.  `check_lt_65` evaluates it in the kernel (`decide +kernel`, no
  `native_decide`) for all square-free `N < 65`.
* Soundness: `okLevel_sound` turns a successful search into the `ZMod` statement.
-/

open Matrix MatrixGroups NormalizerLean

namespace Paper60.IndependentWork.FirstFailure65

/-! ## The finite evaluator -/

/-- Boolean square-freeness test: no `p ∈ [2, N)` with `p² ∣ N`. -/
def sqfBool (N : ℕ) : Bool :=
  (List.range N).all fun p => decide (p < 2) || N % (p * p) != 0

/-- `x` satisfies the defining congruences of `ι_Q(a)`: `x·a ≡ 1 (mod Q)`, `x ≡ a (mod N/Q)`. -/
def okPair (N Q a x : ℕ) : Bool :=
  (x * a) % Q == 1 % Q && x % (N / Q) == a % (N / Q)

/-- Search `±x, ±x·a, ±x·a², …` (`k` steps, reduced mod `N`, `-1` represented by `N - 1`). -/
def okGo (N Q a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => okPair N Q a x || okPair N Q a ((N - 1) * x % N) || okGo N Q a k (x * a % N)

/-- `Q ∥ N`. -/
def isExact (N Q : ℕ) : Bool := N % Q == 0 && Nat.gcd Q (N / Q) == 1

/-- For every exact divisor `Q` of `N` and every residue `a` prime to `N`, `ι_Q(a) ∈ ⟨-1, a⟩`. -/
def okLevel (N : ℕ) : Bool :=
  (List.range (N + 1)).all fun Q => !isExact N Q ||
    (List.range N).all fun a => Nat.gcd a N != 1 || okGo N Q a N 1

/-- **The exhaustive check**, evaluated by the kernel, for the frozen strict range `N < 65`. -/
theorem check_lt_65 :
    (List.range 65).all (fun N => N == 0 || !sqfBool N || okLevel N) = true := by
  decide +kernel

/-! ## Soundness of the evaluator -/

theorem sqfBool_of_squarefree {N : ℕ} (h : Squarefree N) : sqfBool N = true := by
  unfold sqfBool
  rw [List.all_eq_true]
  intro p _
  by_cases hp : p < 2
  · simp [hp]
  · have hmod : ¬ N % (p * p) = 0 := by
      intro h0
      have hu := h p (Nat.dvd_of_mod_eq_zero h0)
      rw [Nat.isUnit_iff] at hu
      omega
    simp [hp, hmod]

theorem okLevel_of_lt_65 {N : ℕ} (h0 : 0 < N) (h65 : N < 65) (hsq : Squarefree N) :
    okLevel N = true := by
  have := List.all_eq_true.1 check_lt_65 N (List.mem_range.2 h65)
  have h1 : (N == 0) = false := by simp; omega
  rw [h1, sqfBool_of_squarefree hsq] at this
  simpa using this

theorem natCast_sub_one_eq_neg_one (N : ℕ) [NeZero N] : ((N - 1 : ℕ) : ZMod N) = -1 := by
  have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  rw [Nat.cast_sub h1, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- A successful `okPair` is the relation `u = ι_Q(d)` (`IsIota`). -/
theorem isIota_of_okPair {N Q : ℕ} [NeZero N] (hQ : Q ∣ N) (d u : (ZMod N)ˣ) (x : ℕ)
    (hx : (u : ZMod N) = (x : ZMod N)) (h : okPair N Q (d : ZMod N).val x = true) :
    IsIota N Q d u := by
  unfold okPair at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hd : (d : ZMod N) = (((d : ZMod N).val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val _).symm
  have hK : N / Q ∣ N := Nat.div_dvd_of_dvd hQ
  unfold IsIota
  rw [hx, hd, ZMod.cast_natCast hQ, ZMod.cast_natCast hQ, ZMod.cast_natCast hK,
    ZMod.cast_natCast hK]
  refine ⟨?_, (ZMod.natCast_eq_natCast_iff' _ _ _).2 h2⟩
  have := (ZMod.natCast_eq_natCast_iff' (x * (d : ZMod N).val) 1 Q).2 h1
  push_cast at this
  exact this

/-- Soundness of the power search. -/
theorem okGo_sound {N Q : ℕ} [NeZero N] (hQ : Q ∣ N) (d : (ZMod N)ˣ) :
    ∀ (k x j : ℕ), (x : ZMod N) = ((d ^ j : (ZMod N)ˣ) : ZMod N) →
      okGo N Q (d : ZMod N).val k x = true →
      ∃ (s : (ZMod N)ˣ) (i : ℕ), (s = 1 ∨ s = -1) ∧ IsIota N Q d (s * d ^ i) := by
  intro k
  induction k with
  | zero => intro x j _ h; simp [okGo] at h
  | succ k ih =>
    intro x j hx h
    simp only [okGo, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact ⟨1, j, Or.inl rfl, isIota_of_okPair hQ d _ x (by rw [one_mul, hx]) h⟩
    · refine ⟨-1, j, Or.inr rfl, isIota_of_okPair hQ d _ _ ?_ h⟩
      rw [ZMod.natCast_mod, Nat.cast_mul, natCast_sub_one_eq_neg_one, hx, Units.val_mul,
        Units.val_neg, Units.val_one]
    · refine ih _ (j + 1) ?_ h
      rw [ZMod.natCast_mod, Nat.cast_mul, hx, ZMod.natCast_zmod_val, pow_succ, Units.val_mul]

/-- **Soundness of `okLevel`**: for every exact divisor `Q` and every unit `d`,
`ι_Q(d) = ±dⁱ` for some `i`. -/
theorem okLevel_sound {N : ℕ} [NeZero N] (hN : okLevel N = true) {Q : ℕ} (hQ : Q ∣ N)
    (hc : Nat.Coprime Q (N / Q)) (d : (ZMod N)ˣ) :
    ∃ (s : (ZMod N)ˣ) (i : ℕ), (s = 1 ∨ s = -1) ∧ IsIota N Q d (s * d ^ i) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hQle : Q ≤ N := Nat.le_of_dvd hN0 hQ
  have hall := List.all_eq_true.1 hN Q (List.mem_range.2 (Nat.lt_succ_of_le hQle))
  have hex : isExact N Q = true := by
    simp [isExact, Nat.mod_eq_zero_of_dvd hQ, Nat.Coprime.gcd_eq_one hc]
  rw [hex] at hall
  simp only [Bool.not_true, Bool.false_or] at hall
  have ha := List.all_eq_true.1 hall (d : ZMod N).val (List.mem_range.2 (ZMod.val_lt _))
  have hcop : Nat.gcd (d : ZMod N).val N = 1 := ZMod.val_coe_unit_coprime d
  simp only [hcop, bne_self_eq_false, Bool.false_or] at ha
  exact okGo_sound hQ d N 1 0 (by simp) ha

/-! ## From the elementwise condition to all signed `Δ` -/

/-- If `ι_Q(d) ∈ ⟨-1, d⟩` for every unit `d`, then `ι_Q(Δ) = Δ` for every `Δ ∋ -1`. -/
theorem isIotaStable_of_closure {N Q : ℕ} [NeZero N] (hQ : Q ∣ N) (hc : Nat.Coprime Q (N / Q))
    (H : ∀ d : (ZMod N)ˣ, ∃ (s : (ZMod N)ˣ) (i : ℕ), (s = 1 ∨ s = -1) ∧ IsIota N Q d (s * d ^ i))
    {Δ : Subgroup (ZMod N)ˣ} (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) :
    ∀ u, u ∈ Δ ↔ ∃ d ∈ Δ, IsIota N Q d u := by
  have hmem : ∀ d ∈ Δ, ∀ (s : (ZMod N)ˣ) (i : ℕ), (s = 1 ∨ s = -1) → s * d ^ i ∈ Δ := by
    intro d hd s i hs
    refine Δ.mul_mem ?_ (Δ.pow_mem hd i)
    rcases hs with rfl | rfl
    · exact Δ.one_mem
    · exact hΔ
  intro u
  constructor
  · intro hu
    obtain ⟨s, i, hs, hι⟩ := H u
    exact ⟨s * u ^ i, hmem u hu s i hs, isIota_symm.1 hι⟩
  · rintro ⟨d, hd, hdu⟩
    obtain ⟨s, i, hs, hι⟩ := H d
    rw [isIota_unique hQ hc hdu hι]
    exact hmem d hd s i hs

/-! ## Zemel's form: `h*_Δ = 1` and `ι*_Q = ι_Q` for square-free `N` -/

theorem hStar_eq_one_of_squarefree {N : ℕ} [NeZero N] (hsq : Squarefree N)
    (Δ : Subgroup (ZMod N)ˣ) : hStar N Δ = 1 := by
  obtain ⟨-, hdvd, -, -⟩ := isHStar_hStar N Δ
  have := hsq (hStar N Δ) (by rw [← pow_two]; exact hdvd)
  exact Nat.isUnit_iff.1 this

theorem nStar_eq_of_squarefree {N : ℕ} [NeZero N] (hsq : Squarefree N)
    (Δ : Subgroup (ZMod N)ˣ) : nStar N Δ = N := by
  rw [nStar, hStar_eq_one_of_squarefree hsq]; simp

theorem Dstar_eq_one_of_squarefree {N : ℕ} [NeZero N] (hsq : Squarefree N)
    (Δ : Subgroup (ZMod N)ˣ) : Dstar N Δ = 1 := by
  apply Subtype.ext
  rw [Dstar, hStar_eq_one_of_squarefree hsq, coe_projSL _ (by simp)]
  simp [Matrix.one_fin_two]

/-- For `h*_Δ = 1`, `IsIotaStable` (Part 7) is the `ι_Q`-stability of Part 2. -/
theorem isIotaStable_iff {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} (h : hStar N Δ = 1)
    {Q : ℕ} (hQ : Q ∣ N) (hc : Nat.Coprime Q (N / Q)) :
    IsIotaStable N Δ Q ↔ ∀ u, u ∈ Δ ↔ ∃ d ∈ Δ, IsIota N Q d u := by
  have hL : N / hStar N Δ = N := by simp [h]
  unfold IsIotaStable
  simp only [isIotaStar_iff_of_eq hL, forall_primePow_iff_isIota hQ hc]

/-! ## The project's `Γ_Δ(N)` -/

theorem gammaDeltaReal_eq_GammaDeltaR (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    Paper60.gammaDeltaReal N Δ = GammaDeltaR N Δ := by
  unfold Paper60.gammaDeltaReal GammaDeltaR toR
  rw [show Paper60.gammaDelta N Δ = GammaDelta N Δ from
    Subgroup.ext fun _ => Paper60.mem_gammaDelta_iff]

/-! ## The endpoint -/

/-- Stability for one level, from a successful evaluator run (reusable at any `N`). -/
theorem stable_of_okLevel {N : ℕ} [NeZero N] (hN : okLevel N = true)
    {Δ : Subgroup (ZMod N)ˣ} (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) {Q : ℕ} (hQ : Q ∣ N)
    (hc : Nat.Coprime Q (N / Q)) : ∀ u, u ∈ Δ ↔ ∃ d ∈ Δ, IsIota N Q d u :=
  isIotaStable_of_closure hQ hc (okLevel_sound hN hQ hc) hΔ

/-- **Remark 9.3, exclusion below 65.**  For square-free `0 < N < 65`, every `Δ ≤ (ℤ/Nℤ)ˣ` with
`-1 ∈ Δ` and every exact divisor `Q ∥ N`:
1. `ι_Q(Δ) = Δ` (normalizer-lean's `IsIota`, CRT form);
2. the same in Zemel's form `IsIotaStable N Δ Q`, with `h*_Δ = 1`, `n*_Δ = N`;
3. every Atkin–Lehner element `w_Q` of level `N` normalizes the project's `Γ_Δ(N)` in `SL₂(ℝ)`. -/
theorem result :
    ∀ N : ℕ, 0 < N → N < 65 → Squarefree N →
    ∀ Δ : Subgroup (ZMod N)ˣ, (-1 : (ZMod N)ˣ) ∈ Δ →
    ∀ Q : ℕ, Q ∣ N → Nat.Coprime Q (N / Q) →
      (∀ u : (ZMod N)ˣ, u ∈ Δ ↔ ∃ d ∈ Δ, IsIota N Q d u) ∧
      (hStar N Δ = 1 ∧ nStar N Δ = N ∧ IsIotaStable N Δ Q) ∧
      ∀ w : SL(2, ℝ), IsAtkinLehner N Q w →
        w ∈ Subgroup.normalizer (Paper60.gammaDeltaReal N Δ : Set SL(2, ℝ)) := by
  intro N h0 h65 hsq Δ hΔ Q hQ hc
  have : NeZero N := ⟨h0.ne'⟩
  have hstab := stable_of_okLevel (okLevel_of_lt_65 h0 h65 hsq) hΔ hQ hc
  have hh := hStar_eq_one_of_squarefree hsq Δ
  refine ⟨hstab, ⟨hh, nStar_eq_of_squarefree hsq Δ, (isIotaStable_iff hh hQ hc).2 hstab⟩,
    fun w hw => ?_⟩
  rw [gammaDeltaReal_eq_GammaDeltaR]
  exact (al_mem_normG_iff hQ hc hw Δ).2 hstab

/-- Cross-check through Zemel's criterion `conj_mem_normG_iff` (with `D* = 1`, `n* = N`). -/
theorem mem_normalizer_via_conj_mem_normG_iff {N : ℕ} (h0 : 0 < N) (h65 : N < 65)
    (hsq : Squarefree N) {Δ : Subgroup (ZMod N)ˣ} (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) {Q : ℕ}
    (hQ : Q ∣ N) (hc : Nat.Coprime Q (N / Q)) {w : SL(2, ℝ)} (hw : IsAtkinLehner N Q w) :
    w ∈ NormG (GammaDeltaR N Δ) := by
  have : NeZero N := ⟨h0.ne'⟩
  have hn := nStar_eq_of_squarefree hsq Δ
  have key := conj_mem_normG_iff Δ (Q := Q) (by rw [hn]; exact hQ) (by rw [hn]; exact hc)
    (by rw [hn]; exact hw)
  rw [Dstar_eq_one_of_squarefree hsq, inv_one, one_mul, mul_one] at key
  exact key.2 (result N h0 h65 hsq Δ hΔ Q hQ hc).2.1.2.2

end Paper60.IndependentWork.FirstFailure65
