import SFTrace25Hecke

/-! # SFTrace25 · the trace example of §7 at `N = 25`, `ℓ = 2` (s3 endpoint)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Manuscript `main.tex` at `fd7834f`,
l. 513–517 (§8, "Proof of Theorem 1.1 for N > 200"):

"We also compute the traces of $\diamondop{\ell}^{-1}T_\ell^2$ on $S_2(N,\chi)$ and on $W_\chi$ for
the primes $\ell\leq 37$ with $\ell\nmid N$. These traces lie in $\Q(\chi)$ and need not be the same
for all the characters of an orbit (for $N=25$, $\ell=2$ and $\chi$ of order $5$ they are
$(3\pm\sqrt 5)/2$), so each orbit contributes the trace from $\Q(\chi)$ to $\Q$ of these numbers."

Objects (all from the library):
* `S₂(25, χ) = S2 χ = TauCeti.cuspFormCharSpace 2 χ.toUnitHom`: the cusp forms `f` of weight 2 on
  `Γ₁(25)` with `⟨d⟩ f = χ(d) f` for all `d ∈ (ℤ/25)ˣ`, `⟨d⟩ = diamondOpCusp 2 d` (slash by any
  `γ ∈ Γ₀(25)` with lower-right entry `≡ d`). This is the space used by `SectionSeven.CM`.
* `⟨2⟩⁻¹T₂² = sumSq1 25 2 cop = diamondOpCusp 2 (2 mod 25)⁻¹ * heckeTCuspNat 2 2 * heckeTCuspNat 2 2`
  (`a_m(T_p f) = a_{pm}(f) + p·a_{m/p}(⟨p⟩f)`); the library's `HeckeInclusion.sumSqOp` (the `S_ℓ`
  of `RMScan.Prop41`) is its restriction to `S₂(Γ_Δ(N))` (`resH_sumSqOp`).
* `traceChi 25 2 _ cop χ = tr(⟨2⟩⁻¹T₂² | S₂(25, χ))`.
* `ζ₅ = zeta5 = exp(2πi/5)`; `Q(χ) = IntermediateField.adjoin ℚ (range χ)`.

Endpoints:
* `trace_example_25`: for every Dirichlet character `χ` mod `25` of order 5: `χ` is even,
  `dim S₂(25, χ) = 1`, `tr = 2 + χ(2)² + χ(2)³ ∈ Q(χ)`, `χ(2) ∈ {ζ₅, ζ₅², ζ₅³, ζ₅⁴}`, and
  `tr = (3 − √5)/2` if `χ(2) = ζ₅^{±1}`, `tr = (3 + √5)/2` if `χ(2) = ζ₅^{±2}`.
* `trace_example_25_pm`: `tr = (3 + √5)/2 ∨ tr = (3 − √5)/2`.
* `trace_example_25_both`: both values occur.
* `trace_example_25_orbit`: there are exactly four characters of order 5 mod 25 (one Galois
  orbit; `χ ↦ χ(2)` is a bijection onto the primitive fifth roots of unity) and the sum of the
  traces over them is `6`.
* `scan_trace_25` (in `SFTrace25Hecke`): `tr(sumSqOp | S₂(Γ_Δ(25))) = 6`, `Δ = {1, 7, 18, 24}`.
-/

set_option autoImplicit false

namespace Paper60.SFTrace25

open Complex CongruenceSubgroup TauCeti
open Paper60.OpusBases.T1R3 Paper60.IndependentWork.HeckeInclusion

noncomputable section

/-! ### `ζ₅` and `√5` -/

/-- `ζ₅ = exp(2πi/5)`. -/
def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

theorem zeta5_eq : zeta5 = ζ5 := by
  simp only [zeta5, ζ5, Nat.cast_ofNat]

/-- `ζ₅ + ζ₅⁴ = 2 cos(2π/5) = (√5 − 1)/2`. -/
theorem ζ5_add_pow_four : ζ5 + ζ5 ^ 4 = ((Real.sqrt 5 : ℝ) : ℂ) / 2 - 1 / 2 := by
  have h5 := ζ5_pow_five
  have hinv : ζ5 ^ 4 = ζ5⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h5])
  have he : ζ5 = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    rw [ζ5]
    congr 1
    push_cast
    ring
  have hc : Real.cos (2 * Real.pi / 5) = Real.sqrt 5 / 4 - 1 / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 8 : ℝ) * hs
  rw [hinv, he, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos, hc]
  push_cast
  ring

/-! ### Dirichlet characters mod `25` -/

theorem isUnit_two : IsUnit (2 : ZMod 25) := by
  rw [← coe_u2]
  exact u2.isUnit

/-- A Dirichlet character mod `25` is `χ(2)^{dl a}` on units (`2` is a primitive root). -/
theorem chi_apply_unit (χ : DirichletCharacter ℂ 25) (a : ZMod 25) (ha : a.val % 5 ≠ 0) :
    χ a = χ 2 ^ dl a.val := by
  conv_lhs => rw [← two_pow_dl a ha]
  exact map_pow χ 2 _

/-- **A Dirichlet character mod `25` is determined by `χ(2)`.** -/
theorem char_ext_two {χ χ' : DirichletCharacter ℂ 25} (h : χ 2 = χ' 2) : χ = χ' := by
  apply MulChar.ext
  intro u
  rw [chi_apply_unit χ _ (units_25' u), chi_apply_unit χ' _ (units_25' u), h]

/-- **`χ` has order 5 iff `χ(2)` is a primitive fifth root of unity.** -/
theorem orderOf_eq_five_iff (χ : DirichletCharacter ℂ 25) :
    orderOf χ = 5 ↔ χ 2 ^ 5 = 1 ∧ χ 2 ≠ 1 := by
  constructor
  · intro h
    have h5 : χ ^ 5 = 1 := h ▸ pow_orderOf_eq_one χ
    refine ⟨?_, ?_⟩
    · rw [← MulChar.pow_apply' χ (by norm_num), h5, MulChar.one_apply isUnit_two]
    · intro h1
      have : χ = 1 := char_ext_two (by rw [h1, MulChar.one_apply isUnit_two])
      rw [this, orderOf_one] at h
      norm_num at h
  · rintro ⟨h5, h1⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    apply orderOf_eq_prime
    · apply char_ext_two
      rw [MulChar.pow_apply' χ (by norm_num), h5, MulChar.one_apply isUnit_two]
    · intro h
      apply h1
      rw [h, MulChar.one_apply isUnit_two]

/-- Every character of order 5 is the character of one of the products: `χ(2) = ζ₅^{e5 k}`. -/
theorem exists_k (χ : DirichletCharacter ℂ 25) (hχ : orderOf χ = 5) :
    ∃ k : Fin 4, χ 2 = ζ5 ^ e5 k := by
  obtain ⟨h5, h1⟩ := (orderOf_eq_five_iff χ).mp hχ
  obtain ⟨i, hi, hz⟩ := ζ5_prim.eq_pow_of_pow_eq_one h5
  interval_cases i
  · exact absurd (by rw [← hz, pow_zero]) h1
  · exact ⟨3, by rw [← hz]; rfl⟩
  · exact ⟨1, by rw [← hz]; rfl⟩
  · exact ⟨2, by rw [← hz]; rfl⟩
  · exact ⟨0, by rw [← hz]; rfl⟩

theorem ψ_two : ψ 2 = ζ := by
  rw [ψ_apply, show (2 : ZMod 25).val = 2 from rfl, dl_two, pow_one]
  rfl

/-- **Each value `ζ₅^{e5 k}` is `χ(2)` for a character of order 5** (`χ = ψ^{4·e5 k}`, `ψ` the
character of order 20 with `ψ(2) = ζ₂₀`). -/
theorem exists_char (k : Fin 4) :
    ∃ χ : DirichletCharacter ℂ 25, orderOf χ = 5 ∧ χ 2 = ζ5 ^ e5 k := by
  have hek : ek k ≠ 0 := by have := e5_pos k; rw [ek_eq]; omega
  have hv : (ψ ^ ek k) 2 = ζ5 ^ e5 k := by
    rw [MulChar.pow_apply' ψ hek, ψ_two, ← pow_one (ζ5 ^ e5 k), ← ζ_pow_ek, mul_one]
  refine ⟨ψ ^ ek k, (orderOf_eq_five_iff _).mpr ⟨?_, ?_⟩, hv⟩
  · rw [hv, ← pow_mul, mul_comm, pow_mul, ζ5_pow_five, one_pow]
  · rw [hv]
    exact ζ5_prim.pow_ne_one_of_pos_of_lt (e5_pos k).ne' (e5_lt k)

/-- Characters of order 5 are even. -/
theorem even_of_orderOf (χ : DirichletCharacter ℂ 25) (hχ : orderOf χ = 5) : χ.Even := by
  obtain ⟨h5, -⟩ := (orderOf_eq_five_iff χ).mp hχ
  have hm : (-1 : ZMod 25) = 2 ^ 10 := by decide
  rw [DirichletCharacter.Even, hm, map_pow, show 10 = 5 * 2 by rfl, pow_mul, h5, one_pow]

/-! ### The trace in terms of `χ(2)` -/

theorem trace_eq (χ : DirichletCharacter ℂ 25) (hχ : orderOf χ = 5) :
    traceChi 25 2 Nat.prime_two cop χ = 2 + χ 2 ^ 2 + χ 2 ^ 3 := by
  obtain ⟨k, hk⟩ := exists_k χ hχ
  exact trace_S2 χ k hk

theorem finrank_eq (χ : DirichletCharacter ℂ 25) (hχ : orderOf χ = 5) :
    Module.finrank ℂ (S2 χ) = 1 := by
  obtain ⟨k, hk⟩ := exists_k χ hχ
  exact finrank_S2 χ k hk

/-- `2 + z² + z³` for the four primitive fifth roots `z`. -/
theorem value_minus (z : ℂ) (hz : z = ζ5 ∨ z = ζ5 ^ 4) :
    2 + z ^ 2 + z ^ 3 = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have h5 := ζ5_pow_five
  have hs := ζ5_add_pow_four
  have hsum := ζ5_sum
  push_cast
  rcases hz with rfl | rfl
  · linear_combination hsum - hs
  · linear_combination hsum - hs + (ζ5 ^ 3 + ζ5 ^ 2 * (ζ5 ^ 5 + 1)) * h5

theorem value_plus (z : ℂ) (hz : z = ζ5 ^ 2 ∨ z = ζ5 ^ 3) :
    2 + z ^ 2 + z ^ 3 = (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have h5 := ζ5_pow_five
  have hs := ζ5_add_pow_four
  push_cast
  rcases hz with rfl | rfl
  · linear_combination hs + ζ5 * h5
  · linear_combination hs + (ζ5 + ζ5 ^ 4) * h5

/-! ### Endpoints -/

/-- **main.tex l. 517 (fd7834f)**: "for $N=25$, $\ell=2$ and $\chi$ of order $5$ they are
$(3\pm\sqrt 5)/2$" — the traces of $\diamondop{\ell}^{-1}T_\ell^2$ on $S_2(N,\chi)$, which "lie in
$\Q(\chi)$".

For every Dirichlet character `χ` modulo `25` of order `5`:
* `χ` is even;
* `dim S₂(25, χ) = 1`;
* `tr(⟨2⟩⁻¹T₂² | S₂(25, χ)) = 2 + χ(2)² + χ(2)³`, an element of `Q(χ)`;
* `χ(2)` is one of `ζ₅, ζ₅², ζ₅³, ζ₅⁴` (`ζ₅ = exp(2πi/5)`; `2` generates `(ℤ/25)ˣ`);
* the trace is `(3 − √5)/2` when `χ(2) = ζ₅^{±1}` and `(3 + √5)/2` when `χ(2) = ζ₅^{±2}`. -/
theorem trace_example_25 (χ : DirichletCharacter ℂ 25) (hχ : orderOf χ = 5) :
    χ.Even ∧
    Module.finrank ℂ (S2 χ) = 1 ∧
    traceChi 25 2 Nat.prime_two cop χ = 2 + χ 2 ^ 2 + χ 2 ^ 3 ∧
    traceChi 25 2 Nat.prime_two cop χ ∈ IntermediateField.adjoin ℚ (Set.range χ) ∧
    (χ 2 = zeta5 ∨ χ 2 = zeta5 ^ 2 ∨ χ 2 = zeta5 ^ 3 ∨ χ 2 = zeta5 ^ 4) ∧
    ((χ 2 = zeta5 ∨ χ 2 = zeta5 ^ 4) →
      traceChi 25 2 Nat.prime_two cop χ = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)) ∧
    ((χ 2 = zeta5 ^ 2 ∨ χ 2 = zeta5 ^ 3) →
      traceChi 25 2 Nat.prime_two cop χ = (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) := by
  have ht := trace_eq χ hχ
  refine ⟨even_of_orderOf χ hχ, finrank_eq χ hχ, ht, ?_, ?_, ?_, ?_⟩
  · rw [ht]
    have hm : χ 2 ∈ IntermediateField.adjoin ℚ (Set.range χ) :=
      IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
    have h2 : (2 : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range χ) := by
      norm_num
    exact add_mem (add_mem h2 (pow_mem hm 2)) (pow_mem hm 3)
  · obtain ⟨k, hk⟩ := exists_k χ hχ
    rw [hk, zeta5_eq]
    fin_cases k
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (pow_one _)
  · intro h
    rw [ht]
    rw [zeta5_eq] at h
    exact value_minus _ h
  · intro h
    rw [ht]
    rw [zeta5_eq] at h
    exact value_plus _ h

/-- **l. 517, the two values**: for every character `χ` mod `25` of order 5,
`tr(⟨2⟩⁻¹T₂² | S₂(25, χ)) = (3 ± √5)/2`. -/
theorem trace_example_25_pm (χ : DirichletCharacter ℂ 25) (hχ : orderOf χ = 5) :
    traceChi 25 2 Nat.prime_two cop χ = (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) ∨
      traceChi 25 2 Nat.prime_two cop χ = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  obtain ⟨-, -, -, -, hv, hm, hp⟩ := trace_example_25 χ hχ
  rcases hv with h | h | h | h
  · exact Or.inr (hm (Or.inl h))
  · exact Or.inl (hp (Or.inl h))
  · exact Or.inl (hp (Or.inr h))
  · exact Or.inr (hm (Or.inr h))

/-- **l. 517, "need not be the same for all the characters of an orbit"**: both values occur. -/
theorem trace_example_25_both :
    (∃ χ : DirichletCharacter ℂ 25, orderOf χ = 5 ∧
        traceChi 25 2 Nat.prime_two cop χ = (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) ∧
      (∃ χ : DirichletCharacter ℂ 25, orderOf χ = 5 ∧
        traceChi 25 2 Nat.prime_two cop χ = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)) := by
  obtain ⟨χ₁, h₁, v₁⟩ := exists_char 1
  obtain ⟨χ₂, h₂, v₂⟩ := exists_char 3
  refine ⟨⟨χ₁, h₁, ?_⟩, ⟨χ₂, h₂, ?_⟩⟩
  · rw [trace_eq χ₁ h₁]
    exact value_plus _ (Or.inl v₁)
  · rw [trace_eq χ₂ h₂]
    exact value_minus _ (Or.inl (v₂.trans (pow_one _)))

/-- The four primitive fifth roots of unity. -/
def roots5 : Finset ℂ := Finset.univ.image fun k : Fin 4 ↦ ζ5 ^ e5 k

theorem card_roots5 : roots5.card = 4 := by
  rw [roots5, Finset.card_image_of_injective _ fun _ _ h ↦ ζ5_pow_e5_inj h, Finset.card_univ,
    Fintype.card_fin]

/-- **l. 517, the orbit contribution**: the characters of order 5 modulo `25` are exactly four
(one Galois orbit: `χ ↦ χ(2)` is a bijection onto the primitive fifth roots of unity, and
`Gal(Q(ζ₅)/Q)` permutes these transitively), and the sum of `tr(⟨2⟩⁻¹T₂² | S₂(25, χ))` over them is
`6 = 2·(3 + √5)/2 + 2·(3 − √5)/2`. Stated for any finset `S` listing exactly the characters of
order 5 (one exists: `exists_orderFive_finset`). -/
theorem trace_example_25_orbit (S : Finset (DirichletCharacter ℂ 25))
    (hS : ∀ χ, χ ∈ S ↔ orderOf χ = 5) :
    S.card = 4 ∧ ∑ χ ∈ S, traceChi 25 2 Nat.prime_two cop χ = 6 := by
  have hinj : Set.InjOn (fun χ : DirichletCharacter ℂ 25 ↦ χ 2) S :=
    fun _ _ _ _ h ↦ char_ext_two h
  have himg : S.image (fun χ : DirichletCharacter ℂ 25 ↦ χ 2) = roots5 := by
    ext z
    simp only [Finset.mem_image, roots5, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨χ, hχ, rfl⟩
      obtain ⟨k, hk⟩ := exists_k χ ((hS χ).mp hχ)
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨χ, hχ, hv⟩ := exists_char k
      exact ⟨χ, (hS χ).mpr hχ, hv⟩
  refine ⟨?_, ?_⟩
  · rw [← Finset.card_image_of_injOn hinj, himg, card_roots5]
  · calc ∑ χ ∈ S, traceChi 25 2 Nat.prime_two cop χ
        = ∑ χ ∈ S, (fun z : ℂ ↦ 2 + z ^ 2 + z ^ 3) (χ 2) :=
          Finset.sum_congr rfl fun χ hχ ↦ trace_eq χ ((hS χ).mp hχ)
      _ = ∑ z ∈ roots5, (2 + z ^ 2 + z ^ 3) := by
          rw [← himg, Finset.sum_image hinj]
      _ = ∑ k, tk k := by
          rw [roots5, Finset.sum_image fun _ _ _ _ h ↦ ζ5_pow_e5_inj h]
          rfl
      _ = 6 := sum_tk

/-- A finset listing exactly the characters of order 5 modulo `25` exists. -/
theorem exists_orderFive_finset :
    ∃ S : Finset (DirichletCharacter ℂ 25), ∀ χ, χ ∈ S ↔ orderOf χ = 5 :=
  ⟨(Set.toFinite {χ : DirichletCharacter ℂ 25 | orderOf χ = 5}).toFinset,
    fun χ ↦ by simp⟩

end

end Paper60.SFTrace25

#print axioms Paper60.SFTrace25.trace_example_25
#print axioms Paper60.SFTrace25.trace_example_25_pm
#print axioms Paper60.SFTrace25.trace_example_25_both
#print axioms Paper60.SFTrace25.trace_example_25_orbit
#print axioms Paper60.SFTrace25.exists_orderFive_finset
#print axioms Paper60.SFTrace25.scan_trace_25
