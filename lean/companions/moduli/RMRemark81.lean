import NormalizerDelta.GammaConj
import Paper60.OpusFour.HurwitzRemark

/-! # Remark 8.1 (`rem:klein`): the group-theoretic part

Manuscript `main.tex` (git `fd7834f`), Remark 8.1:

> Let $N=49$ and $\Delta=\{x: x\equiv\pm1\pmod 7\}$. Conjugation by $\begin{pmatrix}7&0\\0&1\end{pmatrix}$
> maps $\Gamma_\Delta(49)$ to $\pm\Gamma(7)$, so $X_\Delta(49)$ is isomorphic to $X(7)$, the Klein quartic,
> and all its $168$ automorphisms are modular [...]. Similarly, for $N=50$ and
> $\Delta=\{x:x\equiv\pm1\pmod 5\}$, conjugation by $\begin{pmatrix}5&0\\0&1\end{pmatrix}$ maps
> $\Gamma_\Delta(50)$ to $\pm(\Gamma(5)\cap\Gamma_0(2))$, and $X_\Delta(50)$ has $120$ modular automorphisms
> [...]. As $X_\Delta(50)$ has genus $4$ and at most $120$ automorphisms [...], all its automorphisms are
> modular, and $X_\Delta(50)$ is Bring's curve.

Proved here: the subgroups `Δ` of Table 1 rows 25 and 26 (zero based) are the subgroups of the
remark; the two conjugation identities (from `NormalizerDelta.GammaConj`); and, from
`OpusFour.hurwitz_remark`, genus `3` with exactly `168` automorphisms, all modular, at `49`, and genus `4`
with exactly `120` automorphisms, all modular, at `50`. NOT proved: the identification with the Klein
quartic and with Bring's curve as explicit curves (no explicit model of either in the libraries).
-/

set_option autoImplicit false

namespace Paper60.RMRemark81

open NormalizerLean
open scoped MatrixGroups

/-- `Δ` of Table 1, row 25 (`N = 49`). -/
abbrev D49 : Subgroup (ZMod 49)ˣ := (Table1.entries 25).subgroup

/-- `Δ` of Table 1, row 26 (`N = 50`). -/
abbrev D50 : Subgroup (ZMod 50)ˣ := (Table1.entries 26).subgroup

theorem D49_eq : D49 = deltaPm 49 7 (by norm_num) := by
  let v : (ZMod 49)ˣ := (Table1.entries 25).unit₁
  let w : (ZMod 49)ˣ := (Table1.entries 25).unit₂
  let z : (ZMod 49)ˣ := (Table1.entries 25).unit₃
  have hv : (v : ZMod 49) = 27 := by decide +kernel
  have hw : (w : ZMod 49) = 1 := by decide +kernel
  have hz : (z : ZMod 49) = 1 := by decide +kernel
  apply le_antisymm
  · change Table1.delta v w z ≤ _
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;> refine (Subgroup.zpowers_le).mpr (mem_deltaPm.mpr ?_)
    · decide +kernel
    · rw [hv]; decide +kernel
    · rw [hw]; decide +kernel
    · rw [hz]; decide +kernel
  · intro u hu
    have hm : Subgroup.zpowers (-1 : (ZMod 49)ˣ) ≤ D49 :=
      le_trans le_sup_left (le_trans le_sup_left le_sup_left)
    have hv' : Subgroup.zpowers v ≤ D49 :=
      le_trans le_sup_right (le_trans le_sup_left le_sup_left)
    have check : ∀ x : ZMod 49, ((ZMod.castHom (by norm_num : 7 ∣ 49) (ZMod 7)) x = 1 ∨
        (ZMod.castHom (by norm_num : 7 ∣ 49) (ZMod 7)) x = -1) → x ^ 42 = 1 →
        ∃ i, i < 2 ∧ ∃ j, j < 14 ∧ (-1 : ZMod 49) ^ i * (27 : ZMod 49) ^ j = x := by
      decide +kernel
    have hu42 : (u : ZMod 49) ^ 42 = 1 := by
      have : u ^ 42 = 1 := by
        have hcard : Fintype.card (ZMod 49)ˣ = 42 := by rw [ZMod.card_units_eq_totient]; decide
        rw [← hcard]
        exact pow_card_eq_one
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    obtain ⟨i, -, j, -, hij⟩ := check _ (mem_deltaPm.mp hu) hu42
    have hu' : u = (-1) ^ i * v ^ j :=
      Units.ext (by
        rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hv, Units.val_neg,
          Units.val_one, hij])
    rw [hu']
    exact D49.mul_mem (hm (Subgroup.npow_mem_zpowers _ i)) (hv' (Subgroup.npow_mem_zpowers _ j))

/-- The subgroup `{x ≡ ±1 mod 10}` of `(ℤ/50)ˣ`, which is used by `conj_GammaDelta_X1MN'`, is also
`{x ≡ ±1 mod 5}` (units are odd). -/
theorem deltaPm_50 : deltaPm 50 10 (by norm_num) = deltaPm 50 5 (by norm_num) := by
  ext u
  rw [mem_deltaPm, mem_deltaPm]
  have key : ∀ x : ZMod 50, IsUnit x →
      (((ZMod.castHom (by norm_num : 10 ∣ 50) (ZMod 10)) x = 1 ∨
        (ZMod.castHom (by norm_num : 10 ∣ 50) (ZMod 10)) x = -1) ↔
      ((ZMod.castHom (by norm_num : 5 ∣ 50) (ZMod 5)) x = 1 ∨
        (ZMod.castHom (by norm_num : 5 ∣ 50) (ZMod 5)) x = -1)) := by
    decide +kernel
  exact key _ u.isUnit

theorem D50_eq : D50 = deltaPm 50 5 (by norm_num) := by
  let v : (ZMod 50)ˣ := (Table1.entries 26).unit₁
  let w : (ZMod 50)ˣ := (Table1.entries 26).unit₂
  let z : (ZMod 50)ˣ := (Table1.entries 26).unit₃
  have hv : (v : ZMod 50) = 29 := by decide +kernel
  have hw : (w : ZMod 50) = 1 := by decide +kernel
  have hz : (z : ZMod 50) = 1 := by decide +kernel
  apply le_antisymm
  · change Table1.delta v w z ≤ _
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;> refine (Subgroup.zpowers_le).mpr (mem_deltaPm.mpr ?_)
    · decide +kernel
    · rw [hv]; decide +kernel
    · rw [hw]; decide +kernel
    · rw [hz]; decide +kernel
  · intro u hu
    have hm : Subgroup.zpowers (-1 : (ZMod 50)ˣ) ≤ D50 :=
      le_trans le_sup_left (le_trans le_sup_left le_sup_left)
    have hv' : Subgroup.zpowers v ≤ D50 :=
      le_trans le_sup_right (le_trans le_sup_left le_sup_left)
    have check : ∀ x : ZMod 50, ((ZMod.castHom (by norm_num : 5 ∣ 50) (ZMod 5)) x = 1 ∨
        (ZMod.castHom (by norm_num : 5 ∣ 50) (ZMod 5)) x = -1) → x ^ 20 = 1 →
        ∃ i, i < 2 ∧ ∃ j, j < 10 ∧ (-1 : ZMod 50) ^ i * (29 : ZMod 50) ^ j = x := by
      decide +kernel
    have hu20 : (u : ZMod 50) ^ 20 = 1 := by
      have : u ^ 20 = 1 := by
        have hcard : Fintype.card (ZMod 50)ˣ = 20 := by rw [ZMod.card_units_eq_totient]; decide
        rw [← hcard]
        exact pow_card_eq_one
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    obtain ⟨i, -, j, -, hij⟩ := check _ (mem_deltaPm.mp hu) hu20
    have hu' : u = (-1) ^ i * v ^ j :=
      Units.ext (by
        rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hv, Units.val_neg,
          Units.val_one, hij])
    rw [hu']
    exact D50.mul_mem (hm (Subgroup.npow_mem_zpowers _ i)) (hv' (Subgroup.npow_mem_zpowers _ j))

/-- `Γ(5) ∩ Γ₁(10) = Γ(5) ∩ Γ₀(2)`. -/
theorem gamma5_inf_gamma1_10 :
    CongruenceSubgroup.Gamma 5 ⊓ CongruenceSubgroup.Gamma1 10 =
      CongruenceSubgroup.Gamma 5 ⊓ CongruenceSubgroup.Gamma0 2 := by
  ext γ
  simp only [Subgroup.mem_inf, CongruenceSubgroup.Gamma_mem, CongruenceSubgroup.Gamma1_mem,
    CongruenceSubgroup.Gamma0_mem]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have e1 (x : ℤ) (n : ℕ) [NeZero n] : (x : ZMod n) = 1 ↔ x % n = 1 % n := by
    rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
  have e0 (x : ℤ) (n : ℕ) : (x : ZMod n) = 0 ↔ (n : ℤ) ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd x n
  have key : ∀ x y : ZMod 2, x * y = 1 → x = 1 ∧ y = 1 := by decide
  have hdet2 := congrArg (Int.cast : ℤ → ZMod 2) hdet
  push_cast at hdet2
  simp only [e1, e0]
  constructor
  · rintro ⟨h5, -, -, h10⟩
    exact ⟨h5, by omega⟩
  · rintro ⟨⟨h00, h01, h10, h11⟩, h2⟩
    have hc2 := (e0 _ 2).mpr h2
    rw [hc2, mul_zero, sub_zero] at hdet2
    obtain ⟨ha2, hd2⟩ := key _ _ hdet2
    have ha := (e1 _ 2).mp ha2
    have hd := (e1 _ 2).mp hd2
    push_cast at h00 h11 h10 h2 ha hd ⊢
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Remark 8.1, `N = 49`:** conjugation by `diag(7, 1)` maps `Γ_Δ(49)` onto `±Γ(7)`. -/
theorem conj_49 :
    (GammaDeltaR 49 D49).map (MulAut.conj (projSL !![(7 : ℝ), 0; 0, 1])).toMonoidHom =
      pmGammaR 7 := by
  rw [D49_eq]
  exact_mod_cast conj_GammaDelta_sq' 7 (by norm_num)

/-- **Remark 8.1, `N = 50`:** conjugation by `diag(5, 1)` maps `Γ_Δ(50)` onto `±(Γ(5) ∩ Γ₀(2))`. -/
theorem conj_50 :
    (GammaDeltaR 50 D50).map (MulAut.conj (projSL !![(5 : ℝ), 0; 0, 1])).toMonoidHom =
      toR (CongruenceSubgroup.Gamma 5 ⊓ CongruenceSubgroup.Gamma0 2) ⊔ Subgroup.zpowers (-1) := by
  rw [D50_eq, ← deltaPm_50, ← gamma5_inf_gamma1_10]
  exact_mod_cast conj_GammaDelta_X1MN' (M := 5) (N := 50) (by norm_num) (by norm_num)

/-- **Remark 8.1, automorphism counts:** `X_Δ(49)` has genus `3` and exactly `168` automorphisms, and
`X_Δ(50)` genus `4` and exactly `120`, all of them modular. -/
theorem aut_49_50 : OpusFour.Table1Full 25 3 168 ∧ OpusFour.Table1Full 26 4 120 :=
  ⟨OpusFour.hurwitz_remark (25, 3, 168) (by decide),
    OpusFour.hurwitz_remark (26, 4, 120) (by decide)⟩

theorem levels_49_50 : (Table1.entries 25).level = 49 ∧ (Table1.entries 26).level = 50 := ⟨rfl, rfl⟩

end Paper60.RMRemark81

#print axioms Paper60.RMRemark81.D49_eq
#print axioms Paper60.RMRemark81.D50_eq
#print axioms Paper60.RMRemark81.conj_49
#print axioms Paper60.RMRemark81.conj_50
#print axioms Paper60.RMRemark81.aut_49_50
