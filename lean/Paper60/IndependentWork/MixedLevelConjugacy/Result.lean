import Mathlib.Data.ZMod.Units
import Paper60.Congruence

/-!
# Remark 10.8: the mixed-level conjugacy

For `M² ∣ N` and `Δ = {u ∈ (ℤ/Nℤ)ˣ : u ≡ ±1 (mod N/M)}`, conjugation by `diag(M,1)`
carries `Γ_Δ(N)` onto `±(Γ(M) ∩ Γ₁(N/M))`; for `N = M²` the target is `±Γ(M)`.

Subgroups of `SL(2,ℤ)` are compared inside `GL(2,ℝ)` through mathlib's `mapGL ℝ`,
i.e. in the same representation as mathlib's `CongruenceSubgroup.conjGL`.
`Γ_Δ(N)` is literally `Paper60.gammaDelta N Δ`.  Independent of Theorem 1.1.
-/

namespace Paper60.IndependentWork.MixedLevelConjugacy

open scoped MatrixGroups Pointwise
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ConjAct

/-! ## The objects -/

/-- The subgroup `{±1}` of `(ℤ/Kℤ)ˣ`. -/
def signs (K : ℕ) : Subgroup (ZMod K)ˣ where
  carrier := {u | u = 1 ∨ u = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

theorem mem_signs {K : ℕ} {u : (ZMod K)ˣ} : u ∈ signs K ↔ u = 1 ∨ u = -1 := Iff.rfl

/-- `Δ = {u ∈ (ℤ/Nℤ)ˣ : u ≡ ±1 (mod K)}` for `K ∣ N`. -/
def pmDelta (N K : ℕ) (hK : K ∣ N) : Subgroup (ZMod N)ˣ :=
  (signs K).comap (ZMod.unitsMap hK)

theorem mem_pmDelta {N K : ℕ} {hK : K ∣ N} {u : (ZMod N)ˣ} :
    u ∈ pmDelta N K hK ↔
      ZMod.castHom hK (ZMod K) (u : ZMod N) = 1 ∨ ZMod.castHom hK (ZMod K) (u : ZMod N) = -1 := by
  simp only [pmDelta, Subgroup.mem_comap, mem_signs, Units.ext_iff, ZMod.unitsMap,
    Units.coe_map, Units.val_one, Units.val_neg]
  rfl

theorem dvd_of_sq_dvd' {M N : ℕ} (h : M ^ 2 ∣ N) : M ∣ N :=
  (Dvd.intro M (pow_two M).symm).trans h

/-- The exact `Δ` of Remark 10.8: classes `≡ ±1 (mod N/M)` in `(ℤ/Nℤ)ˣ`. -/
def mixedDelta (N M : ℕ) (h : M ∣ N) : Subgroup (ZMod N)ˣ :=
  pmDelta N (N / M) (Nat.div_dvd_of_dvd h)

/-- `±Γ`: the subgroup of `g` with `g ∈ Γ` or `-g ∈ Γ`. -/
def pmSubgroup (Γ : Subgroup SL(2, ℤ)) : Subgroup SL(2, ℤ) where
  carrier := {g | g ∈ Γ ∨ -g ∈ Γ}
  one_mem' := Or.inl Γ.one_mem
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (Γ.mul_mem ha hb)
    · exact Or.inr (by rw [← mul_neg]; exact Γ.mul_mem ha hb)
    · exact Or.inr (by rw [← neg_mul]; exact Γ.mul_mem ha hb)
    · exact Or.inl (by rw [← neg_mul_neg]; exact Γ.mul_mem ha hb)
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (Γ.inv_mem ha)
    · refine Or.inr ?_
      have : (-a)⁻¹ = -a⁻¹ := inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
      rw [← this]; exact Γ.inv_mem ha

theorem mem_pmSubgroup {Γ : Subgroup SL(2, ℤ)} {g : SL(2, ℤ)} :
    g ∈ pmSubgroup Γ ↔ g ∈ Γ ∨ -g ∈ Γ := Iff.rfl

theorem le_pmSubgroup (Γ : Subgroup SL(2, ℤ)) : Γ ≤ pmSubgroup Γ := fun _ h => Or.inl h

theorem neg_one_mem_pmSubgroup (Γ : Subgroup SL(2, ℤ)) : (-1 : SL(2, ℤ)) ∈ pmSubgroup Γ :=
  Or.inr (by rw [neg_neg]; exact Γ.one_mem)

/-- `diag(M, 1)` in `GL(2, ℝ)`. -/
noncomputable def diagGL (M : ℕ) [NeZero M] : GL (Fin 2) ℝ where
  val := !![(M : ℝ), 0; 0, 1]
  inv := !![(M : ℝ)⁻¹, 0; 0, 1]
  val_inv := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    ext i j; fin_cases i <;> fin_cases j <;> simp [this]
  inv_val := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    ext i j; fin_cases i <;> fin_cases j <;> simp [this]

@[simp] theorem coe_diagGL (M : ℕ) [NeZero M] :
    ((diagGL M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(M : ℝ), 0; 0, 1] := rfl

/-! ## The matrix calculation -/

/-- `diag(M,1) · g · diag(M,1)⁻¹ = h` iff `h = [[a, M b], [c / M, d]]` for `g = [[a, b], [c, d]]`. -/
theorem conj_eq_iff (M : ℕ) [NeZero M] (g h : SL(2, ℤ)) :
    diagGL M * mapGL ℝ g * (diagGL M)⁻¹ = mapGL ℝ h ↔
      h 0 0 = g 0 0 ∧ h 0 1 = M * g 0 1 ∧ (M : ℤ) * h 1 0 = g 1 0 ∧ h 1 1 = g 1 1 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, Units.val_mul, mapGL_coe_matrix,
    mapGL_coe_matrix, coe_diagGL, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    algebraMap_int_eq, Matrix.SpecialLinearGroup.map_apply_coe,
    Int.coe_castRingHom, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast (mul_right_cancel₀ hM (h1.symm.trans (mul_comm _ _)))
    · exact_mod_cast h2.symm
    · rw [mul_comm]; exact_mod_cast h3.symm
    · exact_mod_cast h4.symm
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [h1, mul_comm]
    · rw [h2]; push_cast; ring
    · rw [← h3]; push_cast; ring
    · rw [h4]

/-! ## Integer descriptions of the two subgroups -/

theorem intCast_eq_one_iff (x : ℤ) (n : ℕ) : (x : ZMod n) = 1 ↔ (n : ℤ) ∣ x - 1 := by
  rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]

theorem intCast_eq_neg_one_iff (x : ℤ) (n : ℕ) : (x : ZMod n) = -1 ↔ (n : ℤ) ∣ x + 1 := by
  rw [← Int.cast_one, ← Int.cast_neg, ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg]
  ring_nf

theorem det_entries (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2; rwa [Matrix.det_fin_two] at this

/-- Membership in `Γ_Δ(N)` for `Δ = {±1 mod K}`, entrywise over `ℤ`. -/
theorem mem_gammaDelta_pmDelta_iff {N K : ℕ} (hK : K ∣ N) (g : SL(2, ℤ)) :
    g ∈ gammaDelta N (pmDelta N K hK) ↔
      (N : ℤ) ∣ g 1 0 ∧ ((K : ℤ) ∣ g 1 1 - 1 ∨ (K : ℤ) ∣ g 1 1 + 1) := by
  rw [mem_gammaDelta_entries_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply and_congr_right
  intro hc
  constructor
  · rintro ⟨u, hu, he⟩
    rw [mem_pmDelta, he, map_intCast] at hu
    rwa [intCast_eq_one_iff, intCast_eq_neg_one_iff] at hu
  · intro hd
    have hunit : ((g 0 0 : ℤ) : ZMod N) * ((g 1 1 : ℤ) : ZMod N) = 1 := by
      obtain ⟨t, ht⟩ := hc
      have h := det_entries g
      have : g 0 0 * g 1 1 = 1 + N * (g 0 1 * t) := by linear_combination h + g 0 1 * ht
      rw [← Int.cast_mul, this]; simp
    refine ⟨⟨_, _, by rw [mul_comm]; exact hunit, hunit⟩, ?_, rfl⟩
    rw [mem_pmDelta]
    simp only [map_intCast]
    rwa [intCast_eq_one_iff, intCast_eq_neg_one_iff]

/-- Membership in `Γ(M) ∩ Γ₁(K)`, entrywise over `ℤ`. -/
theorem mem_Gamma_inf_Gamma1_iff (M K : ℕ) (h : SL(2, ℤ)) :
    h ∈ Gamma M ⊓ Gamma1 K ↔
      ((M : ℤ) ∣ h 0 0 - 1 ∧ (M : ℤ) ∣ h 0 1 ∧ (M : ℤ) ∣ h 1 0 ∧ (M : ℤ) ∣ h 1 1 - 1) ∧
      ((K : ℤ) ∣ h 0 0 - 1 ∧ (K : ℤ) ∣ h 1 1 - 1 ∧ (K : ℤ) ∣ h 1 0) := by
  rw [Subgroup.mem_inf, Gamma_mem, Gamma1_mem]
  simp only [intCast_eq_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- A matrix in `SL(2,ℤ)` from entries. -/
def mkSL (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

@[simp] theorem mkSL_00 (a b c d : ℤ) (h) : mkSL a b c d h 0 0 = a := rfl
@[simp] theorem mkSL_01 (a b c d : ℤ) (h) : mkSL a b c d h 0 1 = b := rfl
@[simp] theorem mkSL_10 (a b c d : ℤ) (h) : mkSL a b c d h 1 0 = c := rfl
@[simp] theorem mkSL_11 (a b c d : ℤ) (h) : mkSL a b c d h 1 1 = d := rfl

theorem neg_apply' (g : SL(2, ℤ)) (i j : Fin 2) : (-g) i j = -(g i j) := by
  simp [Matrix.SpecialLinearGroup.coe_neg]

/-! ## The two inclusions (general form `N = M K`, `M ∣ K`) -/

section General

variable {M K N : ℕ} [NeZero M] (hN : N = M * K) (hMK : M ∣ K)
include hN hMK

/-- First inclusion: `diag(M,1) Γ_Δ(N) diag(M,1)⁻¹ ⊆ ±(Γ(M) ∩ Γ₁(K))`. -/
theorem conj_mem_of_mem_gen (hK : K ∣ N) {g : SL(2, ℤ)} (hg : g ∈ gammaDelta N (pmDelta N K hK)) :
    ∃ h ∈ pmSubgroup (Gamma M ⊓ Gamma1 K), diagGL M * mapGL ℝ g * (diagGL M)⁻¹ = mapGL ℝ h := by
  rw [mem_gammaDelta_pmDelta_iff] at hg
  obtain ⟨⟨t, ht⟩, hd⟩ := hg
  obtain ⟨r, hr⟩ := hMK
  have hdet := det_entries g
  have hNi : (N : ℤ) = M * K := by exact_mod_cast hN
  have hKi : (K : ℤ) = M * r := by exact_mod_cast hr
  let h := mkSL (g 0 0) (M * g 0 1) (K * t) (g 1 1)
    (by linear_combination hdet + g 0 1 * ht + g 0 1 * t * hNi)
  refine ⟨h, ?_, (conj_eq_iff M g h).mpr ⟨rfl, rfl, by simp [h, ht, hNi]; ring, rfl⟩⟩
  rw [mem_pmSubgroup, mem_Gamma_inf_Gamma1_iff, mem_Gamma_inf_Gamma1_iff]
  simp only [neg_apply', h, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
  have hMKi : (M : ℤ) ∣ K := ⟨r, hKi⟩
  rcases hd with ⟨s, hs⟩ | ⟨s, hs⟩
  · -- `d ≡ 1`, hence `a ≡ 1 (mod K)`
    have ha : g 0 0 - 1 = K * (-(g 0 0) * s + g 0 1 * M * t) := by
      linear_combination hdet + (- g 0 0) * hs + g 0 1 * t * hNi + g 0 1 * ht
    have hKa : (K : ℤ) ∣ g 0 0 - 1 := ⟨_, ha⟩
    have hKd : (K : ℤ) ∣ g 1 1 - 1 := ⟨s, hs⟩
    have hKc : (K : ℤ) ∣ K * t := dvd_mul_right _ _
    exact Or.inl ⟨⟨hMKi.trans hKa, dvd_mul_right _ _, hMKi.trans hKc, hMKi.trans hKd⟩,
      hKa, hKd, hKc⟩
  · -- `d ≡ -1`, hence `a ≡ -1 (mod K)`
    have ha : g 0 0 + 1 = K * ((g 0 0) * s - g 0 1 * M * t) := by
      linear_combination (-1 : ℤ) * hdet + (g 0 0) * hs - g 0 1 * t * hNi - g 0 1 * ht
    have hKa : (K : ℤ) ∣ -g 0 0 - 1 := ⟨-((g 0 0) * s - g 0 1 * M * t), by
      linear_combination (-1 : ℤ) * ha⟩
    have hKd : (K : ℤ) ∣ -g 1 1 - 1 := ⟨-s, by linear_combination (-1 : ℤ) * hs⟩
    have hKc : (K : ℤ) ∣ -(K * t) := dvd_neg.mpr (dvd_mul_right _ _)
    exact Or.inr ⟨⟨hMKi.trans hKa, dvd_neg.mpr (dvd_mul_right _ _), hMKi.trans hKc,
      hMKi.trans hKd⟩, hKa, hKd, hKc⟩

omit hMK in
/-- Second inclusion: `±(Γ(M) ∩ Γ₁(K)) ⊆ diag(M,1) Γ_Δ(N) diag(M,1)⁻¹`. -/
theorem mem_of_conj_mem_gen (hK : K ∣ N) {h : SL(2, ℤ)} (hh : h ∈ pmSubgroup (Gamma M ⊓ Gamma1 K)) :
    ∃ g ∈ gammaDelta N (pmDelta N K hK), diagGL M * mapGL ℝ g * (diagGL M)⁻¹ = mapGL ℝ h := by
  have hNi : (N : ℤ) = M * K := by exact_mod_cast hN
  have hdet := det_entries h
  -- extract `M ∣ b`, `K ∣ c`, `d ≡ ±1 (mod K)`
  have key : (M : ℤ) ∣ h 0 1 ∧ (K : ℤ) ∣ h 1 0 ∧ ((K : ℤ) ∣ h 1 1 - 1 ∨ (K : ℤ) ∣ h 1 1 + 1) := by
    rcases hh with hh | hh
    · rw [mem_Gamma_inf_Gamma1_iff] at hh
      exact ⟨hh.1.2.1, hh.2.2.2, Or.inl hh.2.2.1⟩
    · rw [mem_Gamma_inf_Gamma1_iff] at hh
      simp only [neg_apply', dvd_neg] at hh
      refine ⟨hh.1.2.1, hh.2.2.2, Or.inr ?_⟩
      have := hh.2.2.1
      rwa [show -h 1 1 - 1 = -(h 1 1 + 1) by ring, dvd_neg] at this
  obtain ⟨⟨s, hs⟩, ⟨w, hw⟩, hd⟩ := key
  let g := mkSL (h 0 0) s (M * h 1 0) (h 1 1) (by linear_combination hdet + h 1 0 * hs)
  refine ⟨g, ?_, (conj_eq_iff M g h).mpr ⟨rfl, hs, rfl, rfl⟩⟩
  rw [mem_gammaDelta_pmDelta_iff]
  exact ⟨⟨w, by simp [g, hw, hNi]; ring⟩, hd⟩

/-- The conjugacy as an equality of subgroups of `GL(2,ℝ)`. -/
theorem conj_map_eq_gen (hK : K ∣ N) :
    toConjAct (diagGL M) • (gammaDelta N (pmDelta N K hK)).map (mapGL ℝ) =
      (pmSubgroup (Gamma M ⊓ Gamma1 K)).map (mapGL ℝ) := by
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨h, hh, he⟩ := conj_mem_of_mem_gen hN hMK hK hg
    exact ⟨h, hh, by rw [toConjAct_smul, he]⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨g, hg, he⟩ := mem_of_conj_mem_gen hN hK hh
    exact ⟨mapGL ℝ g, Subgroup.mem_map_of_mem _ hg, by rw [toConjAct_smul, he]⟩

end General

/-! ## Remark 10.8 with `K = N / M` -/

section Mixed

variable {M N : ℕ} [NeZero M] (hMN : M ^ 2 ∣ N)
include hMN

omit [NeZero M] in
theorem eq_mul_div :N = M * (N / M) := (Nat.mul_div_cancel' (dvd_of_sq_dvd' hMN)).symm

theorem dvd_div_of_sq_dvd : M ∣ N / M := by
  obtain ⟨k, hk⟩ := hMN
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  refine ⟨k, ?_⟩
  rw [hk, pow_two, mul_assoc, Nat.mul_div_cancel_left _ hM]

/-- First inclusion of Remark 10.8. -/
theorem conj_mem_of_mem {g : SL(2, ℤ)}
    (hg : g ∈ gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN))) :
    ∃ h ∈ pmSubgroup (Gamma M ⊓ Gamma1 (N / M)),
      diagGL M * mapGL ℝ g * (diagGL M)⁻¹ = mapGL ℝ h :=
  conj_mem_of_mem_gen (eq_mul_div hMN) (dvd_div_of_sq_dvd hMN) _ hg

/-- Second inclusion of Remark 10.8. -/
theorem mem_of_conj_mem {h : SL(2, ℤ)} (hh : h ∈ pmSubgroup (Gamma M ⊓ Gamma1 (N / M))) :
    ∃ g ∈ gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN)),
      diagGL M * mapGL ℝ g * (diagGL M)⁻¹ = mapGL ℝ h :=
  mem_of_conj_mem_gen (eq_mul_div hMN) _ hh

/-- Remark 10.8: `diag(M,1) Γ_Δ(N) diag(M,1)⁻¹ = ±(Γ(M) ∩ Γ₁(N/M))` inside `GL(2,ℝ)`. -/
theorem conj_map_eq :
    toConjAct (diagGL M) • (gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN))).map (mapGL ℝ) =
      (pmSubgroup (Gamma M ⊓ Gamma1 (N / M))).map (mapGL ℝ) :=
  conj_map_eq_gen (eq_mul_div hMN) (dvd_div_of_sq_dvd hMN) _

/-- The same statement in mathlib's `conjGL` form: `Γ_Δ(N) = SL(2,ℤ) ∩ D⁻¹ (±(Γ(M) ∩ Γ₁(N/M))) D`. -/
theorem gammaDelta_eq_conjGL :
    gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN)) =
      conjGL (pmSubgroup (Gamma M ⊓ Gamma1 (N / M))) (diagGL M) := by
  ext x
  rw [mem_conjGL]
  constructor
  · intro hx
    obtain ⟨h, hh, he⟩ := conj_mem_of_mem hMN hx
    exact ⟨h, hh, he.symm⟩
  · rintro ⟨h, hh, he⟩
    obtain ⟨g, hg, he'⟩ := mem_of_conj_mem hMN hh
    have h2 : diagGL M * mapGL ℝ g * (diagGL M)⁻¹ = diagGL M * mapGL ℝ x * (diagGL M)⁻¹ :=
      he'.trans he
    rwa [← mapGL_injective (mul_left_cancel (mul_right_cancel h2))]

end Mixed

/-! ## The principal-level specialization `N = M²` -/

theorem Gamma_inf_Gamma1_self (M : ℕ) : Gamma M ⊓ Gamma1 M = Gamma M :=
  inf_eq_left.mpr (Gamma_le_Gamma1 M)

theorem sq_div_self (M : ℕ) [NeZero M] : M ^ 2 / M = M := by
  rw [pow_two, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne M))]

/-- `N = M²`: `diag(M,1) Γ_Δ(M²) diag(M,1)⁻¹ = ±Γ(M)` with `Δ = {±1 mod M}`. -/
theorem conj_map_eq_sq (M : ℕ) [NeZero M] :
    toConjAct (diagGL M) •
        (gammaDelta (M ^ 2) (mixedDelta (M ^ 2) M (dvd_of_sq_dvd' dvd_rfl))).map (mapGL ℝ) =
      (pmSubgroup (Gamma M)).map (mapGL ℝ) := by
  rw [conj_map_eq (M := M) (N := M ^ 2) dvd_rfl, sq_div_self, Gamma_inf_Gamma1_self]

/-- **Remark 10.8, group-theoretic part.**  For `M ≠ 0`, `M² ∣ N` and
`Δ = {u ∈ (ℤ/Nℤ)ˣ : u ≡ ±1 (mod N/M)}`, conjugation by `diag(M,1)` in `GL(2,ℝ)` carries
`Γ_Δ(N)` onto `±(Γ(M) ∩ Γ₁(N/M))`; for `N = M²` the image is `±Γ(M)`. -/
theorem result :
    (∀ (M N : ℕ) [NeZero M] (hMN : M ^ 2 ∣ N),
      toConjAct (diagGL M) •
          (gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN))).map (mapGL ℝ) =
        (pmSubgroup (Gamma M ⊓ Gamma1 (N / M))).map (mapGL ℝ)) ∧
    (∀ (M : ℕ) [NeZero M],
      toConjAct (diagGL M) •
          (gammaDelta (M ^ 2) (mixedDelta (M ^ 2) M (dvd_of_sq_dvd' dvd_rfl))).map (mapGL ℝ) =
        (pmSubgroup (Gamma M)).map (mapGL ℝ)) :=
  ⟨fun _ _ _ hMN => conj_map_eq hMN, fun M _ => conj_map_eq_sq M⟩

end Paper60.IndependentWork.MixedLevelConjugacy
