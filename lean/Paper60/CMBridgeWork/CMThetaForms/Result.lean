import Mathlib
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character

/-! # Stage CMThetaForms (parent C01): Hecke characters, theta coefficients and Prop. 6.1

See `HANDOFF.md` for the statement, the hypotheses and the audit.

`HasCMBy` and `Induces` are verbatim copies of the DimensionBridge definitions (same bodies),
so a bridge to `DimensionBridge.RibetHeckeCount` is `Iff.rfl`. -/

namespace Paper60.CMBridgeWork.CMThetaForms

open NumberField Ideal Module
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2 _root_.CuspForm
open scoped NumberField MatrixGroups ModularForm

noncomputable section

/-! ## 1. Hecke characters of infinity type `σ` and their theta coefficients -/

/-- **A Hecke character of `K` of modulus `𝔣` and infinity type `σ`**, on integral ideals, as in
Proposition 6.1: a multiplicative function on the ideals of `𝓞 K`, nonzero exactly on the nonzero
ideals coprime to `𝔣`, with `ξ((α)) = σ(α)` for every nonzero `α ∈ 𝓞 K` with `α ≡ 1 mod 𝔣`.
(For integral `α`, `α ≡ 1 mod^× 𝔣` means `α - 1 ∈ 𝔣`.) -/
structure HeckeChar (K : Type*) [Field K] [NumberField K] (σ : K →+* ℂ) (𝔣 : Ideal (𝓞 K)) where
  /-- The value `ξ(𝔞)`, extended by `0` to ideals not coprime to `𝔣` and to `⊥`. -/
  toFun : Ideal (𝓞 K) → ℂ
  map_top : toFun ⊤ = 1
  map_mul : ∀ 𝔞 𝔟, toFun (𝔞 * 𝔟) = toFun 𝔞 * toFun 𝔟
  map_bot : toFun ⊥ = 0
  ne_zero_iff : ∀ 𝔞, 𝔞 ≠ ⊥ → (toFun 𝔞 ≠ 0 ↔ 𝔞 ⊔ 𝔣 = ⊤)
  map_span : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ 𝔣 → toFun (span {α}) = σ (α : K)

variable {K : Type*} [Field K] [NumberField K] {σ : K →+* ℂ} {𝔣 : Ideal (𝓞 K)}

namespace HeckeChar

/-- `ξ` has **conductor exactly `𝔣`**: it is not induced from a Hecke character of the same
infinity type modulo a proper divisor `𝔤 ⊋ 𝔣` of `𝔣`. -/
def IsPrimitive (ξ : HeckeChar K σ 𝔣) : Prop :=
  ∀ (𝔤 : Ideal (𝓞 K)) (ξ' : HeckeChar K σ 𝔤), 𝔣 ≤ 𝔤 →
    (∀ 𝔞 : Ideal (𝓞 K), 𝔞 ⊔ 𝔣 = ⊤ → ξ'.toFun 𝔞 = ξ.toFun 𝔞) → 𝔤 = 𝔣

/-- The modulus of a Hecke character of infinity type `σ` is a proper ideal: otherwise
`-1 ≡ 1 mod 𝔣` would force `1 = ξ((−1)) = σ(−1) = −1`. -/
theorem ne_top (ξ : HeckeChar K σ 𝔣) : 𝔣 ≠ ⊤ := by
  intro h
  have h1 := ξ.map_span (-1) (neg_ne_zero.mpr one_ne_zero) (by rw [h]; trivial)
  rw [Ideal.span_singleton_neg, Ideal.span_singleton_one, ξ.map_top] at h1
  simp at h1
  norm_num at h1

/-- `ξ((−1)) = 1`, so `ω(−1) = ξ((−1))/(−1) = −1`: the finite part `ω` is odd. -/
theorem map_span_neg_one (ξ : HeckeChar K σ 𝔣) :
    ξ.toFun (span {((-1 : ℤ) : 𝓞 K)}) = 1 := by
  rw [Int.cast_neg, Int.cast_one, Ideal.span_singleton_neg, Ideal.span_singleton_one, ξ.map_top]

/-- **`ξ((α))/σ(α)` depends only on `α mod 𝔣`** (on elements coprime to `𝔣`). For integers this
says that `ω(n) = ξ((n))/n` is a Dirichlet character modulo `𝔣 ∩ ℤ`. -/
theorem map_span_mul_eq (ξ : HeckeChar K σ 𝔣) {α β : 𝓞 K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : α - β ∈ 𝔣) (hcop : span {α} ⊔ 𝔣 = ⊤) :
    ξ.toFun (span {α}) * σ (β : K) = ξ.toFun (span {β}) * σ (α : K) := by
  have h1 : (1 : 𝓞 K) ∈ span {α} ⊔ 𝔣 := hcop ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨γ, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hγα : γ * α - 1 ∈ 𝔣 := by
    have : γ * α - 1 = -z := by rw [← hyz]; ring
    rw [this]; exact 𝔣.neg_mem hz
  have hγβ : γ * β - 1 ∈ 𝔣 := by
    have : γ * β - 1 = (γ * α - 1) - γ * (α - β) := by ring
    rw [this]; exact 𝔣.sub_mem hγα (𝔣.mul_mem_left γ hαβ)
  have hγ : γ ≠ 0 := by
    rintro rfl
    exact ξ.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using 𝔣.neg_mem hγα))
  have hA := ξ.map_span (γ * α) (mul_ne_zero hγ hα) hγα
  have hB := ξ.map_span (γ * β) (mul_ne_zero hγ hβ) hγβ
  rw [← Ideal.span_singleton_mul_span_singleton, ξ.map_mul] at hA hB
  have hσ : σ ((γ * α : 𝓞 K) : K) ≠ 0 := by
    rw [map_ne_zero]
    exact_mod_cast mul_ne_zero hγ hα
  have hξγ : ξ.toFun (span {γ}) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hA; exact hσ hA.symm
  refine mul_left_cancel₀ hξγ ?_
  push_cast at hA hB
  simp only [_root_.map_mul] at hA hB
  calc ξ.toFun (span {γ}) * (ξ.toFun (span {α}) * σ (β : K))
      = (ξ.toFun (span {γ}) * ξ.toFun (span {α})) * σ (β : K) := by ring
    _ = σ γ * σ α * σ β := by rw [hA]
    _ = (ξ.toFun (span {γ}) * ξ.toFun (span {β})) * σ (α : K) := by rw [hB]; ring
    _ = _ := by ring

end HeckeChar

/-- **The `n`-th theta coefficient** `a_n(f_ξ) = ∑_{N(𝔞) = n} ξ(𝔞)`; since `ξ` vanishes off the
ideals coprime to `𝔣`, this is the sum over integral ideals coprime to `𝔣` of Proposition 6.1. -/
def thetaCoeff (ξ : HeckeChar K σ 𝔣) (n : ℕ) : ℂ :=
  ∑ᶠ (𝔞 : Ideal (𝓞 K)) (_ : absNorm 𝔞 = n), ξ.toFun 𝔞

/-- `a_1(f_ξ) = 1`: the only ideal of norm one is `𝓞 K`. -/
theorem thetaCoeff_one (ξ : HeckeChar K σ 𝔣) : thetaCoeff ξ 1 = 1 := by
  unfold thetaCoeff
  simp_rw [Ideal.absNorm_eq_one_iff]
  rw [finsum_cond_eq_left, ξ.map_top]

/-- If `p 𝓞 K` is prime then no ideal of `𝓞 K` has norm `p`. -/
theorem absNorm_ne_of_isPrime_span (hK : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (hP : (span {(p : 𝓞 K)}).IsPrime) (𝔞 : Ideal (𝓞 K)) : absNorm 𝔞 ≠ p := by
  intro h
  have hmem : (p : 𝓞 K) ∈ 𝔞 := by simpa [h] using Ideal.absNorm_mem 𝔞
  have hle : span {(p : 𝓞 K)} ≤ 𝔞 := (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hne : span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have htop : 𝔞 ≠ ⊤ := by
    rintro rfl; rw [Ideal.absNorm_top] at h; exact hp.one_lt.ne h
  have heq : span {(p : 𝓞 K)} = 𝔞 := (hP.isMaximal hne).eq_of_le htop hle
  have hnorm : absNorm (span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hc : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [hc, Algebra.norm_algebraMap, RingOfIntegers.rank, hK]
    simp
  rw [heq, h] at hnorm
  have h2 := hp.two_le
  nlinarith

/-- **Decomposition law, inert direction**: if `(d_K / p) = −1` then `p 𝓞 K` is prime. From Tau
Ceti's `fundamentalDiscriminantChar_discr_eq_neg_one_iff` (unramified, one prime above `p`) and
`p 𝓞 K = ∏ 𝔓^{e(𝔓)}`. -/
theorem isPrime_span_of_kroneckerSym_eq_neg_one (hK : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (h : kroneckerSym (discr K) p = -1) : (span {(p : 𝓞 K)}).IsPrime := by
  have := Fact.mk hp
  have hχ : Multiquadratic.fundamentalDiscriminantChar (discr K)
      (Multiquadratic.isFundamentalDiscr_discr hK) p = -1 := by
    have := Multiquadratic.fundamentalDiscriminantChar_intCast
      (Multiquadratic.isFundamentalDiscr_discr hK) (p : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, h]
  obtain ⟨hunr, hcard⟩ :=
    (Multiquadratic.fundamentalDiscriminantChar_discr_eq_neg_one_iff hK p).mp hχ
  obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp hcard
  have hPmem : P ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by rw [hP]; rfl
  have : P.IsPrime := hPmem.1
  have : P.LiesOver (span {(p : ℤ)}) := hPmem.2
  have hunr' : Algebra.IsUnramifiedIn (𝓞 K) (span {(p : ℤ)}) := by
    by_contra hc
    exact hunr (NumberField.mem_ramifiedPrimes_iff.mpr ⟨hp, hc⟩)
  have he : P.ramificationIdx ℤ = 1 :=
    Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hunr' ‹_›
  have hmap : (span {(p : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) = P := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (by simp [hp.ne_zero]), Set.toFinset_congr hP]
    simp [he]
  have hspan : (span {(p : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) = span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  rw [← hspan, hmap]
  infer_instance

/-- **Theta coefficients vanish at inert primes**: if `(d_K / p) = −1`, `a_p(f_ξ) = 0`. -/
theorem thetaCoeff_prime_eq_zero (hK : finrank ℚ K = 2) (ξ : HeckeChar K σ 𝔣) {p : ℕ}
    (hp : p.Prime) (h : kroneckerSym (discr K) p = -1) : thetaCoeff ξ p = 0 := by
  have hno := absNorm_ne_of_isPrime_span hK hp (isPrime_span_of_kroneckerSym_eq_neg_one hK hp h)
  unfold thetaCoeff
  refine finsum_eq_zero_of_forall_eq_zero fun 𝔞 ↦ ?_
  simp [hno 𝔞]

/-! ## 2. Newform side: copies of the DimensionBridge notions -/

/-- **CM by `ℚ(√-D)`** (verbatim copy of `DimensionBridge.HasCMBy`). -/
def HasCMBy {M : ℕ} [NeZero M] (g : Newform M 2) (D : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ M → kroneckerSym (-(D : ℤ)) p = -1 →
    (qExpansion 1 g.toCuspForm).coeff p = 0

/-- The nebentypus of `g` (level `M`) induces `χ` (verbatim copy of `DimensionBridge.Induces`). -/
def Induces {N M : ℕ} [NeZero M] (g : Newform M 2) (hM : M ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) : Prop :=
  g.χ.comp (ZMod.unitsMap hM) = χ

/-- `χ` is even (verbatim copy of `DimensionBridge.IsEvenChar`). -/
def IsEvenChar {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) : Prop := χ (-1) = 1

/-- `g` is the theta series of `ξ`: `a_n(g) = ∑_{N(𝔞) = n} ξ(𝔞)` for all `n ≥ 1`. -/
def IsThetaOf {M : ℕ} [NeZero M] (g : Newform M 2) (ξ : HeckeChar K σ 𝔣) : Prop :=
  ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n = thetaCoeff ξ n

/-- **`χ` is the character `n ↦ ε_F(n) ξ((n)) / n` at level `N`** (the nebentypus of
Proposition 6.1, `χ = ε_F ω`): `χ(n mod N) · n = (−D/n) ξ((n))` for integers `n` that are units
modulo `N`. -/
def ThetaInduces (ξ : HeckeChar K σ 𝔣) (D N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) : Prop :=
  ∀ (u : (ZMod N)ˣ) (n : ℤ), (n : ZMod N) = u →
    (χ u : ℂ) * n = (kroneckerSym (-(D : ℤ)) n : ℂ) * ξ.toFun (span {(n : 𝓞 K)})

/-- `ε_F(−1) = −1` for `F` imaginary quadratic of discriminant `−D`. -/
theorem kroneckerSym_neg_one (hK : finrank ℚ K = 2) {D : ℕ} (hD : discr K = -(D : ℤ)) :
    kroneckerSym (-(D : ℤ)) (-1) = -1 := by
  have hfd := Multiquadratic.isFundamentalDiscr_discr hK
  have h1 := Multiquadratic.fundamentalDiscriminantChar_intCast hfd (-1)
  have h2 := Multiquadratic.fundamentalDiscriminantChar_neg_one hfd
  have h3 : ((-1 : ℤ) : ZMod (discr K).natAbs) = -1 := by push_cast; rfl
  rw [h3, h2] at h1
  have hD0 : (D : ℤ) ≠ 0 := by
    intro h0; have := NumberField.discr_ne_zero K; rw [hD, h0, neg_zero] at this; exact this rfl
  have hneg : discr K < 0 := by rw [hD]; omega
  rw [← hD, ← h1, Int.sign_eq_neg_one_of_neg hneg]

/-- **The nebentypus of a theta series is even** (`ε_F` and `ω` are both odd). -/
theorem isEvenChar_of_thetaInduces (hK : finrank ℚ K = 2) {D : ℕ} (hD : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ 𝔣) {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) (h : ThetaInduces ξ D N χ) :
    IsEvenChar χ := by
  have h1 := h (-1) (-1) (by simp)
  rw [ξ.map_span_neg_one, kroneckerSym_neg_one hK hD] at h1
  have : (χ (-1) : ℂ) = 1 := by push_cast at h1; linear_combination -h1
  exact Units.ext this

/-- **The theta series of `ξ` has CM by `ℚ(√−D)`** in the DimensionBridge sense. -/
theorem hasCMBy_of_isThetaOf (hK : finrank ℚ K = 2) {D : ℕ} (hD : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ 𝔣) {M : ℕ} [NeZero M] (g : Newform M 2) (h : IsThetaOf g ξ) :
    HasCMBy g D := by
  intro p hp _ hkr
  have := h ⟨p, hp.pos⟩
  simp only [PNat.mk_coe] at this
  rw [this]
  exact thetaCoeff_prime_eq_zero hK ξ hp (by rw [hD]; exact hkr)

/-- Unit lift used below: `(n : ZMod M) = unitsMap u` whenever `(n : ZMod N) = u`. -/
theorem intCast_eq_unitsMap {N M : ℕ} (hM : M ∣ N) (u : (ZMod N)ˣ) (n : ℤ)
    (hn : (n : ZMod N) = u) : (n : ZMod M) = (ZMod.unitsMap hM u : ZMod M) := by
  rw [ZMod.unitsMap_val, ← hn, ZMod.cast_intCast hM]

/-- **Induction of the nebentypus, in Hecke-character terms.** If `g` (level `M ∣ N`) has
nebentypus `ε_F ω_ξ`, then `g` induces `χ` iff `χ = ε_F ω_ξ` at level `N`. -/
theorem induces_iff_thetaInduces {N M : ℕ} [NeZero N] [NeZero M] (hM : M ∣ N)
    (g : Newform M 2) (ξ : HeckeChar K σ 𝔣) (D : ℕ) (hneb : ThetaInduces ξ D M g.χ)
    (χ : (ZMod N)ˣ →* ℂˣ) : Induces g hM χ ↔ ThetaInduces ξ D N χ := by
  constructor
  · rintro rfl u n hn
    exact hneb _ n (intCast_eq_unitsMap hM u n hn)
  · intro h
    refine MonoidHom.ext fun u ↦ Units.ext ?_
    set n : ℤ := ((u : ZMod N).val : ℤ) + N with hn_def
    have hn : (n : ZMod N) = u := by
      simp [hn_def]
    have hn0 : (n : ℂ) ≠ 0 := by
      have : (0 : ℤ) < n := by
        have := NeZero.pos N; omega
      exact_mod_cast this.ne'
    have h1 := h u n hn
    have h2 := hneb _ n (intCast_eq_unitsMap hM u n hn)
    exact mul_right_cancel₀ hn0 (h2.trans h1.symm)

/-! ## 3. Proposition 6.1 as an explicit named input, and its consequences -/

/-- Primitive Hecke characters of `K` of infinity type `σ`, with their conductor. -/
abbrev PrimChar (K : Type*) [Field K] [NumberField K] (σ : K →+* ℂ) :=
  Σ 𝔣 : Ideal (𝓞 K), {ξ : HeckeChar K σ 𝔣 // ξ.IsPrimitive}

/-- **Named input: Proposition 6.1 (Hecke, Shimura; Ribet 1977, Thm 3.4, Rem 3.5, Thm 4.5)** for
the imaginary quadratic field `K` of discriminant `−D` and the embedding `σ`.
1. (Hecke) for each primitive `ξ` of conductor `𝔣` the theta series `f_ξ` is a newform of level
   `D · N(𝔣)`;
2. its nebentypus is `n ↦ ε_F(n) ξ((n))/n`;
3. (Ribet) every weight-two newform with CM by `F` is `f_ξ` for exactly one primitive `ξ`
   (of level `D · N(𝔣)`).
Not proved: weight-two theta series of Hecke characters (modularity), and Ribet's Galois-theoretic
classification, are not in Mathlib or Tau Ceti at the pin. -/
structure HeckeRibet (K : Type*) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ) : Prop where
  exists_theta : ∀ (x : PrimChar K σ) (M : ℕ+), (M : ℕ) = D * absNorm x.1 →
    ∃ g : Newform M 2, IsThetaOf g x.2.1
  neben : ∀ (x : PrimChar K σ) (M : ℕ+) (g : Newform M 2), (M : ℕ) = D * absNorm x.1 →
    IsThetaOf g x.2.1 → ThetaInduces x.2.1 D M g.χ
  classify : ∀ (M : ℕ+) (g : Newform M 2), HasCMBy g D →
    ∃! x : PrimChar K σ, (M : ℕ) = D * absNorm x.1 ∧ IsThetaOf g x.2.1

/-- Two newforms that are theta series of the same `ξ` coincide. -/
theorem eq_of_isThetaOf {M : ℕ} [NeZero M] {g g' : Newform M 2} (ξ : HeckeChar K σ 𝔣)
    (hg : IsThetaOf g ξ) (hg' : IsThetaOf g' ξ) : g = g' :=
  Newform.injective_qExpansion_coeff_pnat (funext fun n ↦ (hg n).trans (hg' n).symm)

/-- **The correspondence `ξ ↦ f_ξ` (conditional on `HeckeRibet`).** For `M ∣ N`, primitive Hecke
characters with `D · N(𝔣) = M` and `ε_F ω_ξ = χ` at level `N` are in bijection with newforms of
level `M` with CM by `ℚ(√−D)` whose nebentypus induces `χ`. -/
theorem card_cmNewforms_eq (hK : finrank ℚ K = 2) {D : ℕ} (hD : discr K = -(D : ℤ))
    (H : HeckeRibet K σ D) {N : ℕ} [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (M : ℕ+)
    (hM : (M : ℕ) ∣ N) :
    Nat.card {g : Newform M 2 // Induces g hM χ ∧ HasCMBy g D} =
      Nat.card {x : PrimChar K σ // (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.1 D N χ} := by
  classical
  let Θ : {x : PrimChar K σ // (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.1 D N χ} →
      {g : Newform M 2 // Induces g hM χ ∧ HasCMBy g D} := fun x ↦
    let g := (H.exists_theta x.1 M x.2.1).choose
    have hg : IsThetaOf g x.1.2.1 := (H.exists_theta x.1 M x.2.1).choose_spec
    ⟨g, (induces_iff_thetaInduces hM g x.1.2.1 D (H.neben x.1 M g x.2.1 hg) χ).mpr x.2.2,
      hasCMBy_of_isThetaOf hK hD x.1.2.1 g hg⟩
  have hΘ : ∀ x, IsThetaOf (Θ x).1 x.1.2.1 := fun x ↦ (H.exists_theta x.1 M x.2.1).choose_spec
  refine (Nat.card_congr (Equiv.ofBijective Θ ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩)).symm
  · obtain ⟨_, -, huniq⟩ := H.classify M (Θ x).1 (Θ x).2.2
    have hy : IsThetaOf (Θ x).1 y.1.2.1 := by rw [hxy]; exact hΘ y
    exact Subtype.ext ((huniq x.1 ⟨x.2.1, hΘ x⟩).trans (huniq y.1 ⟨y.2.1, hy⟩).symm)
  · obtain ⟨x, ⟨hlev, hth⟩, -⟩ := H.classify M g.1 g.2.2
    have hneb := H.neben x M g.1 hlev hth
    refine ⟨⟨x, hlev, (induces_iff_thetaInduces hM g.1 x.2.1 D hneb χ).mp g.2.1⟩, ?_⟩
    exact Subtype.ext (eq_of_isThetaOf x.2.1 (hΘ _) hth)

/-! ## 4. Stage endpoint -/

/-- **Stage endpoint (CMThetaForms).** Let `K` be a quadratic field of discriminant `−D`
(`D > 0` is forced) and `σ : K →+* ℂ` an embedding.
1. Unconditionally, for every Hecke character `ξ` of `K` of modulus `𝔣` and infinity type `σ`:
   `𝔣 ≠ 𝓞 K`; `a_1(f_ξ) = 1`; `a_p(f_ξ) = 0` for every prime with `(−D/p) = −1`; `ξ((−1)) = 1`
   (`ω` is odd); `ξ((α))/σ(α)` depends only on `α mod 𝔣`; every `χ = ε_F ω_ξ` is even; and every
   newform whose coefficients are those of `f_ξ` has CM by `ℚ(√−D)` (`HasCMBy`).
2. Given Proposition 6.1 (`HeckeRibet`), for `M ∣ N` the CM newforms of level `M` whose nebentypus
   induces `χ` are counted exactly by the primitive `ξ` with `D · N(𝔣) = M` and `ε_F ω_ξ = χ`. -/
theorem result {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2) (σ : K →+* ℂ)
    (D : ℕ) (hD : discr K = -(D : ℤ)) :
    (∀ (𝔣 : Ideal (𝓞 K)) (ξ : HeckeChar K σ 𝔣),
      𝔣 ≠ ⊤ ∧
      thetaCoeff ξ 1 = 1 ∧
      (∀ p : ℕ, p.Prime → kroneckerSym (-(D : ℤ)) p = -1 → thetaCoeff ξ p = 0) ∧
      ξ.toFun (span {((-1 : ℤ) : 𝓞 K)}) = 1 ∧
      (∀ α β : 𝓞 K, α ≠ 0 → β ≠ 0 → α - β ∈ 𝔣 → span {α} ⊔ 𝔣 = ⊤ →
        ξ.toFun (span {α}) * σ (β : K) = ξ.toFun (span {β}) * σ (α : K)) ∧
      (∀ (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ), ThetaInduces ξ D N χ → IsEvenChar χ) ∧
      (∀ (M : ℕ) [NeZero M] (g : Newform M 2), IsThetaOf g ξ → HasCMBy g D)) ∧
    (HeckeRibet K σ D → ∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (M : ℕ+)
      (hM : (M : ℕ) ∣ N),
      Nat.card {g : Newform M 2 // Induces g hM χ ∧ HasCMBy g D} =
        Nat.card {x : PrimChar K σ // (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.1 D N χ}) := by
  refine ⟨fun 𝔣 ξ ↦ ⟨ξ.ne_top, thetaCoeff_one ξ,
    fun p hp hkr ↦ thetaCoeff_prime_eq_zero hK ξ hp (by rw [hD]; exact hkr),
    ξ.map_span_neg_one, fun α β hα hβ hαβ hc ↦ ξ.map_span_mul_eq hα hβ hαβ hc,
    fun N χ h ↦ isEvenChar_of_thetaInduces hK hD ξ χ h,
    fun M _ g h ↦ hasCMBy_of_isThetaOf hK hD ξ g h⟩,
    fun H N _ χ M hM ↦ card_cmNewforms_eq hK hD H χ M hM⟩

end

end Paper60.CMBridgeWork.CMThetaForms
