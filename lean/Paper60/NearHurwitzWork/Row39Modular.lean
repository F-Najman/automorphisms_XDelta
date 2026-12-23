import Paper60.NearHurwitzWork.L128Eight

/-! # Modular automorphisms of `X_Δ(128)` needed to exclude `#Aut = 768`

`Γ = Γ_Δ(128)`, `Δ = {d ≡ ±1, ±7 mod 16}`.  Besides the translation `t = (1 1/8; 0 1)`
(`L128Eight`), the normalizer of `Γ` in `SL₂(ℝ)` contains

* `Y = (1/√128) (0 -1; 128 16)`, elliptic of order four modulo `Γ`
  (`Y² = (-1 -1/8; 16 1)`, `Y⁴ = -1`), with fixed point `τ₀ = (-1 + i)/16`;
* `U = Y t Y⁻¹ = (1 0; -16 1)`.

For `γ = (a b; 128 c₀ d) ∈ Γ` write `a - d = 8 e`; then

* `Y γ Y⁻¹ = (d - 16 c₀, -c₀; 128 (e + 2 c₀ - b), a + 16 c₀)`,
* `Y⁻¹ γ Y = (d + 16 b, 2 b - e - c₀; -128 b, a - 16 b)`.

The map `ψ : N(Γ) → Aut(X_Δ(128))` is a homomorphism with `ψ a = ψ b ↔ a⁻¹ b ∈ Γ`
(`psi_eq_iff`).  With it we prove:

* `fz`: the `64` elements `tⁱ uʲ` (`0 ≤ i, j < 8`) and `u⁷ t` are `65` distinct modular
  automorphisms commuting with `t⁴` (`[U, t⁴] = (57 -4; -128 9) ∈ Γ`);
* `gc`: the conjugates of `y²` by `1, t, t², t³, u` are pairwise distinct. -/

namespace Paper60.NearHurwitzWork.L128

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup NormalizerLean
open scoped MatrixGroups UpperHalfPlane

noncomputable section

/-! ### The homomorphism from the normalizer -/

/-- The normalizer of `Γ_Δ(128)` in `SL₂(ℝ)`. -/
abbrev NK : Subgroup SL(2, ℝ) := Subgroup.normalizer (K0 : Set SL(2, ℝ))

theorem piZ_mem {g : SL(2, ℝ)} (hg : g ∈ NK) : piZ g ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := by
  rw [← image_K0]
  change g ∈
    (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_image_K0]
  exact hg

/-- The modular automorphism induced by a normalizing real matrix. -/
def psi : NK →* Analytic.Aut H where
  toFun g := Analytic.normalizerAut ⟨piZ g, piZ_mem g.2⟩
  map_one' := by
    rw [← L36.normalizerAut_one]
    congr 1
  map_mul' a b := by
    rw [← L36.normalizerAut_mul]
    congr 1

theorem psi_apply (g : NK) : psi g = Analytic.normalizerAut ⟨piZ g, piZ_mem g.2⟩ := rfl

theorem psi_isModular (g : NK) : Analytic.IsModular (psi g) :=
  Analytic.normalizerAut_isModular _

theorem psi_eq_one_iff (g : NK) : psi g = 1 ↔ (g : SL(2, ℝ)) ∈ K0 := by
  rw [psi_apply, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, ← comap_image_K0, image_K0]
  rw [Subgroup.mem_comap]

theorem psi_eq_iff (a b : NK) :
    psi a = psi b ↔ ((a : SL(2, ℝ))⁻¹ * (b : SL(2, ℝ))) ∈ K0 := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, psi_eq_one_iff]
  rfl

/-! ### Entries -/

theorem coe_inv_mul_of {a b : SL(2, ℝ)} {a00 a01 a10 a11 b00 b01 b10 b11 : ℝ}
    (ha : (a : Matrix (Fin 2) (Fin 2) ℝ) = !![a00, a01; a10, a11])
    (hb : (b : Matrix (Fin 2) (Fin 2) ℝ) = !![b00, b01; b10, b11]) :
    ((a⁻¹ * b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a11 * b00 - a01 * b10, a11 * b01 - a01 * b11;
         -a10 * b00 + a00 * b10, -a10 * b01 + a00 * b11] := by
  rw [coe_mul, coe_inv, ha, hb, adjugate_fin_two_of, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Elements of `Γ_Δ(128)` have integral entries with the defining congruences. -/
theorem entries_of_mem {g : SL(2, ℝ)} (hg : g ∈ K0) :
    ∃ h : SL(2, ℤ), (∀ i j, (g : Matrix (Fin 2) (Fin 2) ℝ) i j = ((h i j : ℤ) : ℝ)) ∧
      (128 : ℤ) ∣ h 1 0 ∧ ((h 1 1 : ℤ) : ZMod 128) ∈ S128 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  exact ⟨h, fun i j ↦ by simp, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp h0, h1⟩

/-- If two normalizing matrices induce the same automorphism, the entries of `a⁻¹ b` are
integral with the congruences of `Γ_Δ(128)`. -/
theorem entries_of_psi_eq {a b : NK} (h : psi a = psi b)
    {a00 a01 a10 a11 b00 b01 b10 b11 : ℝ}
    (ha : ((a : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![a00, a01; a10, a11])
    (hb : ((b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![b00, b01; b10, b11]) :
    ∃ n01 n10 n11 : ℤ, (n01 : ℝ) = a11 * b01 - a01 * b11 ∧
      (n10 : ℝ) = -a10 * b00 + a00 * b10 ∧ (n11 : ℝ) = -a10 * b01 + a00 * b11 ∧
      (128 : ℤ) ∣ n10 ∧ ((n11 : ℤ) : ZMod 128) ∈ S128 := by
  obtain ⟨m, hm, h10, h11⟩ := entries_of_mem ((psi_eq_iff a b).mp h)
  rw [coe_inv_mul_of ha hb] at hm
  refine ⟨m 0 1, m 1 0, m 1 1, ?_, ?_, ?_, h10, h11⟩
  · rw [← hm 0 1]; rfl
  · rw [← hm 1 0]; rfl
  · rw [← hm 1 1]; rfl

/-! ### The elliptic element `Y` -/

/-- `√128`. -/
def s128 : ℝ := Real.sqrt 128

theorem s128_mul_self : s128 * s128 = 128 := Real.mul_self_sqrt (by norm_num)

theorem s128_ne_zero : s128 ≠ 0 := by
  intro h
  have := s128_mul_self
  rw [h] at this
  norm_num at this

/-- The order-four elliptic element. -/
def Yr : SL(2, ℝ) :=
  ⟨s128⁻¹ • !![0, -1; 128, 16], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, sq, s128_mul_self]
    norm_num⟩

theorem coe_Yr : (Yr : Matrix (Fin 2) (Fin 2) ℝ) = s128⁻¹ • !![0, -1; 128, 16] := rfl

theorem coe_Yr_inv : ((Yr⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    s128⁻¹ • !![16, 1; -128, 0] := by
  rw [NormalizerLean.coe_inv_of_coe_eq_smul coe_Yr, neg_neg]

theorem conj_key (a b c d c₀ e : ℤ) (hc : c = 128 * c₀) (ha : a = d + 8 * e) :
    !![(0 : ℝ), -1; 128, 16] * !![(a : ℝ), b; c, d] * !![(16 : ℝ), 1; -128, 0] =
      (128 : ℝ) • !![((d - 16 * c₀ : ℤ) : ℝ), ((-c₀ : ℤ) : ℝ);
        ((128 * (e + 2 * c₀ - b) : ℤ) : ℝ), ((a + 16 * c₀ : ℤ) : ℝ)] := by
  subst hc
  subst ha
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem conj_key' (a b c d c₀ e : ℤ) (hc : c = 128 * c₀) (ha : a = d + 8 * e) :
    !![(16 : ℝ), 1; -128, 0] * !![(a : ℝ), b; c, d] * !![(0 : ℝ), -1; 128, 16] =
      (128 : ℝ) • !![((d + 16 * b : ℤ) : ℝ), ((2 * b - e - c₀ : ℤ) : ℝ);
        ((-128 * b : ℤ) : ℝ), ((a - 16 * b : ℤ) : ℝ)] := by
  subst hc
  subst ha
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Conjugation by `Y^{±1}` preserves `Γ_Δ(128)`. -/
theorem Yr_conj_mem {γ : SL(2, ℝ)} (hγ : γ ∈ K0) :
    Yr * γ * Yr⁻¹ ∈ K0 ∧ Yr⁻¹ * γ * Yr ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 128) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod 128) * ((h 1 1 : ℤ) : ZMod 128) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod 128) * h0
  have check : ∀ d ∈ S128, ∀ a : ZMod 128, a * d = 1 →
      16 * (a - d) = 0 ∧ ∀ x : ZMod 128, a + 16 * x ∈ S128 ∧ a - 16 * x ∈ S128 := by
    decide +kernel
  obtain ⟨hae, hres⟩ := check _ h1 _ had
  obtain ⟨c₀, hc₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp h0
  have hae' : ((16 * (h 0 0 - h 1 1) : ℤ) : ZMod 128) = 0 := by push_cast; exact hae
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp hae'
  have ha : h 0 0 = h 1 1 + 8 * k := by omega
  have hs := s128_mul_self
  have hN : (128 : ℝ) ≠ 0 := by norm_num
  constructor
  · obtain ⟨e2, -⟩ := hres ((c₀ : ℤ) : ZMod 128)
    refine mem_K0_of _ (h 1 1 - 16 * c₀) (-c₀) (128 * (k + 2 * c₀ - h 0 1))
      (h 0 0 + 16 * c₀) ?_ ?_ ?_ ?_
    · linear_combination hdetZ + h 0 1 * hc₀ - 16 * c₀ * ha
    · rw [coe_mul, coe_mul, coe_Yr, coe_Yr_inv, coe_map]
      exact NormalizerLean.smul_mul_mul_smul_eq hs hN (conj_key _ _ _ _ c₀ k hc₀ ha)
    · push_cast
      rw [show (128 : ZMod 128) = 0 by decide]
      ring
    · push_cast
      exact e2
  · obtain ⟨-, e4⟩ := hres ((h 0 1 : ℤ) : ZMod 128)
    refine mem_K0_of _ (h 1 1 + 16 * h 0 1) (2 * h 0 1 - k - c₀) (-128 * h 0 1)
      (h 0 0 - 16 * h 0 1) ?_ ?_ ?_ ?_
    · linear_combination hdetZ + 16 * h 0 1 * ha + h 0 1 * hc₀
    · rw [coe_mul, coe_mul, coe_Yr, coe_Yr_inv, coe_map]
      exact NormalizerLean.smul_mul_mul_smul_eq hs hN (conj_key' _ _ _ _ c₀ k hc₀ ha)
    · push_cast
      rw [show (128 : ZMod 128) = 0 by decide]
      ring
    · push_cast
      exact e4

theorem Yr_mem_normalizer : Yr ∈ NK := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (Yr_conj_mem hh).1, fun hh ↦ ?_⟩
  have := (Yr_conj_mem hh).2
  simpa [mul_assoc] using this

/-! ### The elements `t`, `y`, `u` of the normalizer -/

/-- `t = (1 1/8; 0 1)`. -/
def tN : NK := ⟨S 8, S8_mem_normalizer⟩

/-- `y = Y`. -/
def yN : NK := ⟨Yr, Yr_mem_normalizer⟩

/-- `u = y t y⁻¹ = (1 0; -16 1)`. -/
def uN : NK := yN * tN * yN⁻¹

/-- The modular automorphism induced by `Y`. -/
def yAut : Analytic.Aut H := psi yN

/-- The modular automorphism induced by `U`. -/
def uAut : Analytic.Aut H := psi uN

theorem psi_tN : psi tN = tAut := rfl

theorem yAut_isModular : Analytic.IsModular yAut := psi_isModular _

theorem uAut_isModular : Analytic.IsModular uAut := psi_isModular _

theorem coe_tN_pow (k : ℕ) :
    (((tN ^ k : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (k : ℝ) * 8⁻¹; 0, 1] := by
  rw [Subgroup.coe_pow]
  change ((S 8 ^ k : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [coe_S_pow]
  norm_num

theorem coe_yN_sq :
    (((yN ^ 2 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, -1 / 8; 16, 1] := by
  rw [Subgroup.coe_pow]
  change ((Yr ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [sq, coe_mul, coe_Yr]
  refine NormalizerLean.smul_mul_smul_eq s128_mul_self (by norm_num) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem coe_uN :
    ((uN : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; -16, 1] := by
  change ((Yr * S 8 * Yr⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [coe_mul, coe_mul, coe_Yr, coe_Yr_inv, coe_S]
  refine NormalizerLean.smul_mul_mul_smul_eq s128_mul_self (by norm_num) ?_
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

theorem coe_uN_pow (k : ℕ) :
    (((uN ^ k : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; -16 * (k : ℝ), 1] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Subgroup.coe_mul, coe_mul, ih, coe_uN, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

/-- `tⁱ uʲ = (1 - 2ij, i/8; -16 j, 1)`. -/
theorem coe_tu (i j : ℕ) :
    (((tN ^ i * uN ^ j : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1 - 2 * (i : ℝ) * j, (i : ℝ) * 8⁻¹; -16 * (j : ℝ), 1] := by
  rw [Subgroup.coe_mul, coe_mul, coe_tN_pow, coe_uN_pow, mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp
  ring

/-- `u⁷ t = (1, 1/8; -112, -13)`. -/
theorem coe_u7t :
    (((uN ^ 7 * tN : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 8⁻¹; -112, -13] := by
  have ht := coe_tN_pow 1
  rw [pow_one] at ht
  rw [Subgroup.coe_mul, coe_mul, ht, coe_uN_pow, mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

/-! ### `65` modular automorphisms commuting with `t⁴` -/

theorem uAut_comm : Commute uAut (tAut ^ 4) := by
  change psi uN * psi tN ^ 4 = psi tN ^ 4 * psi uN
  rw [← map_pow, ← map_mul, ← map_mul, psi_eq_iff]
  have hA : (((uN * tN ^ 4 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 2⁻¹; -16, -7] := by
    rw [Subgroup.coe_mul, coe_mul, coe_tN_pow, coe_uN, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have hB : (((tN ^ 4 * uN : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-7, 2⁻¹; -16, 1] := by
    rw [Subgroup.coe_mul, coe_mul, coe_tN_pow, coe_uN, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  refine mem_K0_of _ 57 (-4) (-128) 9 (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  rw [coe_inv_mul_of hA hB]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

/-- The elements `tⁱ uʲ` and `u⁷ t`. -/
def fzN : Option (Fin 8 × Fin 8) → NK
  | some (i, j) => tN ^ (i : ℕ) * uN ^ (j : ℕ)
  | none => uN ^ 7 * tN

/-- `65` modular automorphisms commuting with `t⁴`. -/
def fz (x : Option (Fin 8 × Fin 8)) : Analytic.Aut H := psi (fzN x)

theorem fz_isModular (x : Option (Fin 8 × Fin 8)) : Analytic.IsModular (fz x) :=
  psi_isModular _

theorem fz_comm (x : Option (Fin 8 × Fin 8)) : fz x * tAut ^ 4 = tAut ^ 4 * fz x := by
  rcases x with _ | ⟨i, j⟩
  · change psi (uN ^ 7 * tN) * tAut ^ 4 = tAut ^ 4 * psi (uN ^ 7 * tN)
    rw [map_mul, map_pow, psi_tN]
    exact ((uAut_comm.pow_left 7).mul_left (Commute.self_pow tAut 4)).eq
  · change psi (tN ^ (i : ℕ) * uN ^ (j : ℕ)) * tAut ^ 4 =
      tAut ^ 4 * psi (tN ^ (i : ℕ) * uN ^ (j : ℕ))
    rw [map_mul, map_pow, map_pow, psi_tN]
    exact ((Commute.pow_pow_self tAut i 4).mul_left (uAut_comm.pow_left j)).eq

theorem fz_some_ne_none (i j : Fin 8) : fz (some (i, j)) ≠ fz none := by
  intro h
  obtain ⟨n01, n10, n11, h01, h10, h11, hd, hS⟩ :=
    entries_of_psi_eq h (coe_tu i j) coe_u7t
  have hi := i.isLt
  have hj := j.isLt
  have e01 : 8 * n01 = 1 + 13 * (i : ℤ) := by
    have : ((8 * n01 : ℤ) : ℝ) = ((1 + 13 * (i : ℤ) : ℤ) : ℝ) := by
      push_cast
      rw [h01]
      ring
    exact_mod_cast this
  have hi3 : (i : ℕ) = 3 := by omega
  rw [hi3] at h10 h11
  have e10 : n10 = 688 * (j : ℤ) - 112 := by
    have : ((n10 : ℤ) : ℝ) = ((688 * (j : ℤ) - 112 : ℤ) : ℝ) := by
      push_cast
      rw [h10]
      ring
    exact_mod_cast this
  have hj5 : (j : ℕ) = 5 := by omega
  rw [hj5] at h11
  have e11 : n11 = 387 := by
    have : ((n11 : ℤ) : ℝ) = ((387 : ℤ) : ℝ) := by
      push_cast
      rw [h11]
      norm_num
    exact_mod_cast this
  rw [e11] at hS
  revert hS
  decide +kernel

theorem fz_injective : Function.Injective fz := by
  rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h
  · rfl
  · exact absurd h.symm (fz_some_ne_none i' j')
  · exact absurd h (fz_some_ne_none i j)
  · obtain ⟨n01, n10, n11, h01, h10, -, hd, -⟩ :=
      entries_of_psi_eq h (coe_tu i j) (coe_tu i' j')
    have hi := i.isLt
    have hj := j.isLt
    have hi' := i'.isLt
    have hj' := j'.isLt
    have e01 : 8 * n01 = (i' : ℤ) - (i : ℤ) := by
      have : ((8 * n01 : ℤ) : ℝ) = (((i' : ℤ) - (i : ℤ) : ℤ) : ℝ) := by
        push_cast
        rw [h01]
        ring
      exact_mod_cast this
    have hii : (i : ℕ) = (i' : ℕ) := by omega
    rw [hii] at h10
    have e10 : n10 = 16 * (j : ℤ) - 16 * (j' : ℤ) := by
      have : ((n10 : ℤ) : ℝ) = ((16 * (j : ℤ) - 16 * (j' : ℤ) : ℤ) : ℝ) := by
        push_cast
        rw [h10]
        ring
      exact_mod_cast this
    have hjj : (j : ℕ) = (j' : ℕ) := by omega
    rw [Fin.ext hii, Fin.ext hjj]

theorem card_fz_index : Nat.card (Option (Fin 8 × Fin 8)) = 65 := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-! ### The order of `y` -/

theorem yAut_pow_eq_one_iff (k : ℕ) :
    yAut ^ k = 1 ↔ ((yN ^ k : NK) : SL(2, ℝ)) ∈ K0 := by
  rw [yAut, ← map_pow, psi_eq_one_iff]

theorem yN_sq_not_mem : ((yN ^ 2 : NK) : SL(2, ℝ)) ∉ K0 := by
  intro h
  obtain ⟨n, hn⟩ := int_entry h 0 1
  rw [coe_yN_sq] at hn
  simp at hn
  have : ((8 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    rw [← hn]
    norm_num
  have h' : 8 * n = -1 := by exact_mod_cast this
  omega

theorem yN_pow_four : ((yN ^ 4 : NK) : SL(2, ℝ)) = -1 := by
  have h : yN ^ 4 = yN ^ 2 * yN ^ 2 := by rw [← pow_add]
  rw [h, Subgroup.coe_mul]
  apply Subtype.ext
  rw [coe_mul, coe_yN_sq, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **`y` has order four modulo `Γ_Δ(128)`.** -/
theorem orderOf_yAut : orderOf yAut = 4 := by
  have h4 : yAut ^ 4 = 1 := by
    rw [yAut_pow_eq_one_iff, yN_pow_four]
    exact neg_one_mem_gammaDeltaReal 128 D128 neg_one_mem_D128
  have hd : orderOf yAut ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have h2 : ¬ orderOf yAut ∣ 2 := fun h ↦
    yN_sq_not_mem ((yAut_pow_eq_one_iff 2).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  generalize orderOf yAut = n at hd h2
  have hn : n ≤ 4 := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> revert h2 hd <;> decide

/-! ### Five conjugates of `y²` -/

/-- `tᵏ y² t⁻ᵏ = (2k - 1, (-2k² + 2k - 1)/8; 16, 1 - 2k)`. -/
theorem coe_conj_t (k : ℕ) :
    (((tN ^ k * yN ^ 2 * (tN ^ k)⁻¹ : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![2 * (k : ℝ) - 1, (-2 * (k : ℝ) ^ 2 + 2 * k - 1) / 8; 16, 1 - 2 * (k : ℝ)] := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_mul, coe_mul, coe_inv,
    coe_tN_pow, coe_yN_sq, adjugate_fin_two_of, mul_fin_two, mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- `u y² u⁻¹ = (-3, -1/8; 80, 3)`. -/
theorem coe_conj_u :
    (((uN * yN ^ 2 * uN⁻¹ : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-3, -1 / 8; 80, 3] := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_mul, coe_mul, coe_inv,
    coe_uN, coe_yN_sq, adjugate_fin_two_of, mul_fin_two, mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

/-- The conjugators `1, t, t², t³, u`. -/
def gcN : Option (Fin 4) → NK
  | some k => tN ^ (k : ℕ)
  | none => uN

/-- Five modular automorphisms whose conjugates of `y²` are pairwise distinct. -/
def gc (x : Option (Fin 4)) : Analytic.Aut H := psi (gcN x)

theorem gc_isModular (x : Option (Fin 4)) : Analytic.IsModular (gc x) := psi_isModular _

theorem gc_conj (x : Option (Fin 4)) :
    gc x * yAut ^ 2 * (gc x)⁻¹ = psi (gcN x * yN ^ 2 * (gcN x)⁻¹) := by
  rw [map_mul, map_mul, map_inv, map_pow]
  rfl

theorem conj_some_ne_none (k : Fin 4) :
    psi (gcN (some k) * yN ^ 2 * (gcN (some k))⁻¹) ≠ psi (gcN none * yN ^ 2 * (gcN none)⁻¹) := by
  intro h
  obtain ⟨n01, n10, n11, h01, -, -, -, -⟩ :=
    entries_of_psi_eq h (coe_conj_t k) coe_conj_u
  have hk := k.isLt
  have e01 : 4 * n01 = 3 * (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1 := by
    have : ((4 * n01 : ℤ) : ℝ) = ((3 * (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      rw [h01]
      ring
    exact_mod_cast this
  generalize (k : ℕ) = k' at hk e01
  interval_cases k' <;> omega

theorem gc_conj_injective :
    Function.Injective fun x : Option (Fin 4) => gc x * yAut ^ 2 * (gc x)⁻¹ := by
  intro x x' h
  simp only [gc_conj] at h
  rcases x with _ | k <;> rcases x' with _ | l
  · rfl
  · exact absurd h.symm (conj_some_ne_none l)
  · exact absurd h (conj_some_ne_none k)
  · obtain ⟨n01, n10, n11, -, h10, -, hd, -⟩ :=
      entries_of_psi_eq h (coe_conj_t k) (coe_conj_t l)
    have hk := k.isLt
    have hl := l.isLt
    have e10 : n10 = 32 * (k : ℤ) - 32 * (l : ℤ) := by
      have : ((n10 : ℤ) : ℝ) = ((32 * (k : ℤ) - 32 * (l : ℤ) : ℤ) : ℝ) := by
        push_cast
        rw [h10]
        ring
      exact_mod_cast this
    have hkl : (k : ℕ) = (l : ℕ) := by omega
    rw [Fin.ext hkl]

theorem card_gc_index : Nat.card (Option (Fin 4)) = 5 := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-! ### The fixed point of `y` -/

/-- `τ₀ = (-1 + i)/16`, the fixed point of `Y` in `ℍ`. -/
def τ0 : ℍ :=
  UpperHalfPlane.mk ((-1 / 16 : ℂ) + ((1 / 16 : ℝ) : ℂ) * Complex.I) (by
    simp)

theorem coe_τ0 : (τ0 : ℂ) = (-1 / 16 : ℂ) + ((1 / 16 : ℝ) : ℂ) * Complex.I := rfl

theorem τ0_quadratic : (128 : ℂ) * (τ0 : ℂ) ^ 2 + 16 * (τ0 : ℂ) + 1 = 0 := by
  rw [coe_τ0]
  push_cast
  linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

theorem Yr_smul_τ0 : Yr • τ0 = τ0 := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have e00 : (Yr : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by rw [coe_Yr]; simp
  have e01 : (Yr : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -s128⁻¹ := by rw [coe_Yr]; simp
  have e10 : (Yr : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = s128⁻¹ * 128 := by rw [coe_Yr]; simp
  have e11 : (Yr : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = s128⁻¹ * 16 := by rw [coe_Yr]; simp
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [e00, e01, e10, e11]
  have hs0 : (s128 : ℂ) ≠ 0 := by exact_mod_cast s128_ne_zero
  have hq := τ0_quadratic
  have hden : ((s128⁻¹ * 128 : ℝ) : ℂ) * (τ0 : ℂ) + ((s128⁻¹ * 16 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have h1 : (128 : ℂ) * (τ0 : ℂ) + 16 = 0 := by
      have : (s128 : ℂ)⁻¹ * ((128 : ℂ) * (τ0 : ℂ) + 16) = 0 := by
        rw [← h0]
        push_cast
        ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (inv_eq_zero.mp h) hs0
      · exact h
    have h2 := congrArg Complex.im h1
    rw [coe_τ0] at h2
    simp at h2
  rw [div_eq_iff hden]
  push_cast
  linear_combination (-(s128 : ℂ)⁻¹) * hq

/-- The image of `τ₀` on `X_Δ(128)`. -/
abbrev x1 : Analytic.Curve H := .ofQuotient (Quotient.mk'' τ0)

/-- **`y` fixes the image of `τ₀`.** -/
theorem yAut_x1 : yAut x1 = x1 := by
  change Subgroup.compactifiedQuotientConj _ (.ofQuotient (Quotient.mk'' τ0)) = _
  rw [Subgroup.compactifiedQuotientConj_ofQuotient]
  congr 1
  change Quotient.mk _ ((piZ Yr : PSL(2, ℝ)) • τ0) = Quotient.mk _ τ0
  congr 1
  exact Yr_smul_τ0

end

end Paper60.NearHurwitzWork.L128
