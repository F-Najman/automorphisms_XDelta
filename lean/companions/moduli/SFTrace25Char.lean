import Paper60.OpusBases.T1R3.Forms
import Paper60.IndependentWork.HeckeInclusion.Result

/-! # SFTrace25Char · the nebentypus of the four Table 1 row 3 products at level 25 (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Target: main.tex `fd7834f`, l. 517,
"for $N=25$, $\ell=2$ and $\chi$ of order $5$ they are $(3\pm\sqrt 5)/2$".

`Paper60.OpusBases.T1R3` (Table 1 row 3, `Δ = {1, 7, 18, 24}`) builds four cusp forms
`P_k = E (ej k) · A (aa (pa k))` on `Γ_Δ(25)`, products of weight-one Eisenstein series with
explicit characters (`slash_E`, `slash_A`). Here we record that under every `γ ∈ Γ₀(25)` the
product `P_k` is multiplied by `ψ^{ej k}(d) εᵃ(d) ε²(d)` (`slash_P`), that this value is
`ζ₅^{e5 k · dl d}` (`prodChar_table`, `d = 2^{dl d}` with `2` a primitive root mod `25`), and hence
that `P_k`, restricted to `Γ₁(25)` (`R k`), lies in Tau Ceti's `cuspFormCharSpace 2 χ` for every
Dirichlet character `χ` mod `25` with `χ(2) = ζ₅^{e5 k}` (`R_mem`). The exponents are
`e5 = (4, 2, 3, 1)`, so the four products realize the four primitive fifth roots `χ(2)`.
-/

set_option autoImplicit false

namespace Paper60.SFTrace25

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti ModularForm
open Paper60.OpusBases.T1R3 Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups ModularForm

noncomputable section

/-! ### `ζ = ζ₂₀` and `ζ₅` -/

theorem ζ5_pow_five : ζ5 ^ 5 = 1 := ζ5_prim.pow_eq_one

/-- `ζ = iζ₅⁴`. -/
theorem ζ_eq : ζ = ζ5 ^ 4 * I := by
  have h := ζ5_sum
  simp only [ζ, zeta, toC20, toC5, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul,
    add_zero, Int.cast_neg, Int.cast_one, zero_add]
  linear_combination (-I) * h

/-- `ζ⁴ = ζ₅`. -/
theorem ζ_pow_four : ζ ^ 4 = ζ5 := by
  rw [ζ_eq, mul_pow, I_pow_four, mul_one, ← pow_mul]
  calc ζ5 ^ (4 * 4) = (ζ5 ^ 5) ^ 3 * ζ5 := by ring
    _ = ζ5 := by rw [ζ5_pow_five]; ring

/-! ### The characters of the products -/

/-- `P_k` has character `ζ^{ek k · dl d} = ζ₅^{e5 k · dl d}`. -/
def ek : Fin 4 → ℕ := ![16, 8, 12, 4]

/-- `χ_k(2) = ζ₅^{e5 k}`. -/
def e5 : Fin 4 → ℕ := ![4, 2, 3, 1]

theorem ek_eq : ∀ k, ek k = 4 * e5 k := by decide

theorem e5_lt : ∀ k, e5 k < 5 := by decide

theorem e5_pos : ∀ k, 0 < e5 k := by decide

theorem e5_injective : Function.Injective e5 := by decide

/-- **The character table of the products**, through the discrete logarithm base `2`. -/
theorem prodChar_table' : ∀ k : Fin 4, ∀ r : Fin 25, r.val % 5 ≠ 0 →
    prodChar (ej k) (aa (pa k)) r.val = zpw (ek k * dl r.val) := by
  decide +kernel

theorem prodChar_table (k : Fin 4) (r : ℕ) (hr : r < 25) (h5 : r % 5 ≠ 0) :
    prodChar (ej k) (aa (pa k)) r = zpw (ek k * dl r) :=
  prodChar_table' k ⟨r, hr⟩ h5

/-- `2` is a primitive root modulo `25`: `2^{dl a} = a` for every unit `a`. -/
theorem two_pow_dl : ∀ a : ZMod 25, a.val % 5 ≠ 0 → (2 : ZMod 25) ^ dl a.val = a := by
  decide +kernel

theorem dl_two : dl 2 = 1 := rfl

/-- `ζ^{ek k · m} = ζ₅^{e5 k · m}`. -/
theorem ζ_pow_ek (k : Fin 4) (m : ℕ) : ζ ^ (ek k * m) = (ζ5 ^ e5 k) ^ m := by
  rw [ek_eq, mul_assoc, pow_mul, ζ_pow_four, pow_mul]

/-- A Dirichlet character mod `25` with `χ(2) = ζ₅^{e5 k}` is the character of `P_k`. -/
theorem chi_val (χ : DirichletCharacter ℂ 25) (k : Fin 4) (h2 : χ 2 = ζ5 ^ e5 k)
    (a : ZMod 25) (ha : a.val % 5 ≠ 0) :
    χ a = toC20 (prodChar (ej k) (aa (pa k)) a.val) := by
  rw [prodChar_table k a.val (ZMod.val_lt a) ha, ← ζ_pow, ζ_pow_ek, ← h2, ← map_pow,
    two_pow_dl a ha]

/-- `ψʲ(d)·εᵃ(d)·ε²(d)`, through the table `prodChar`. -/
theorem char_prod_nat (j a : ℕ) (hj : j ≠ 0) (ha : a ≠ 0) (v : ℕ) :
    (ψ ^ j) (v : ZMod 25) * ((ε ^ a) (v : ZMod 5) * (ε ^ 2) (v : ZMod 5)) =
      toC20 (prodChar j a v) := by
  rw [ψpow_natCast j hj, εpow_natCast a ha, εpow_natCast 2 two_ne_zero, ← toC20_mul20,
    ← toC20_mul20]
  rfl

theorem dd5_eq (γ : SL(2, ℤ)) : (((dd γ).val : ℕ) : ZMod 5) = dd5 γ := by
  have h : dd5 γ = (((dd γ).val : ℕ) : ZMod 5) := by
    rw [dd5, dd, ← ZMod.cast_intCast (show 5 ∣ 25 by norm_num) (γ 1 1), ZMod.cast_eq_val]
  exact h.symm

theorem char_prod (j a : ℕ) (hj : j ≠ 0) (ha : a ≠ 0) (γ : SL(2, ℤ)) :
    (ψ ^ j) (dd γ) * ((ε ^ a) (dd5 γ) * (ε ^ 2) (dd5 γ)) = toC20 (prodChar j a (dd γ).val) := by
  have h := char_prod_nat j a hj ha (dd γ).val
  rwa [ZMod.natCast_zmod_val, dd5_eq] at h

/-- **The slash of `P_k` under `Γ₀(25)`.** -/
theorem slash_P (k : Fin 4) (γ : SL(2, ℤ)) (hγ0 : γ ∈ Gamma0 25) :
    ⇑(P k) ∣[(2 : ℤ)] mapGL ℝ γ = toC20 (prodChar (ej k) (aa (pa k)) (dd γ).val) • ⇑(P k) := by
  have hj : ej k ≠ 0 := by have := hodd_e k; omega
  have ha : aa (pa k) ≠ 0 := by have := hodd_a (pa k); omega
  have e1 : ⇑(E' k) ∣[(1 : ℤ)] γ = (ψ ^ ej k) (dd γ) • ⇑(E' k) := by
    rw [SL_slash]; exact slash_E _ γ hγ0
  have e2 : ⇑(A' (pa k)) ∣[(1 : ℤ)] γ =
      ((ε ^ aa (pa k)) (dd5 γ) * (ε ^ 2) (dd5 γ)) • ⇑(A' (pa k)) := by
    rw [SL_slash]; exact slash_A _ γ hγ0
  change (⇑(E' k) * ⇑(A' (pa k))) ∣[(1 + 1 : ℤ)] γ =
    toC20 (prodChar (ej k) (aa (pa k)) (dd γ).val) • (⇑(E' k) * ⇑(A' (pa k)))
  rw [mul_slash_SL2, e1, e2, smul_mul_smul_comm, char_prod _ _ hj ha γ]

/-! ### The products on `Γ₁(25)` -/

theorem h1 : Gamma1 25 ≤ H := gamma1_le_gammaDelta 25 Da

theorem h0 : H ≤ Gamma0 25 := gammaDelta_le_gamma0 25 Da

/-- `P_k` as a cusp form on `Γ₁(25)` (the restriction of `PC k ∈ S₂(Γ_Δ(25))`). -/
def R (k : Fin 4) : S1 25 := resH h1 (PC k)

theorem coe_R (k : Fin 4) : ⇑(R k) = ⇑(P k) := rfl

/-- **`P_k ∈ S₂(25, χ)`** for every Dirichlet character `χ` mod `25` with `χ(2) = ζ₅^{e5 k}`,
where `S₂(25, χ)` is Tau Ceti's `cuspFormCharSpace 2 χ` (the joint `χ`-eigenspace of the diamond
operators on `S₂(Γ₁(25))`). -/
theorem R_mem (χ : DirichletCharacter ℂ 25) (k : Fin 4) (h2 : χ 2 = ζ5 ^ e5 k) :
    R k ∈ cuspFormCharSpace 2 χ.toUnitHom := by
  rw [mem_cuspFormCharSpace_iff_nebentypus]
  intro g
  rw [coe_R, slash_P k g g.2, MulChar.coe_toUnitHom, chi_val χ k h2 _ (units_25' _)]
  rfl

/-- The diamond operators on `R k`. -/
theorem diamond_R (k : Fin 4) (d : (ZMod 25)ˣ) :
    diamondOpCusp 2 d (R k) = toC20 (prodChar (ej k) (aa (pa k)) (d : ZMod 25).val) • R k := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  subst hg
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 _ g rfl, coe_R, slash_P k g g.2]
  rfl

/-- The unit `2` modulo `25`. -/
def u2 : (ZMod 25)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

theorem coe_u2 : (u2 : ZMod 25) = 2 := ZMod.coe_unitOfCoprime 2 _

/-- **`⟨2⟩ P_k = ζ₅^{e5 k} P_k`.** -/
theorem diamond2_R (k : Fin 4) : diamondOpCusp 2 u2 (R k) = ζ5 ^ e5 k • R k := by
  rw [diamond_R, coe_u2, show (2 : ZMod 25).val = 2 from rfl,
    prodChar_table k 2 (by norm_num) (by norm_num), ← ζ_pow, dl_two, ζ_pow_ek, pow_one]

/-- **`⟨2⟩⁻¹ P_k = ζ₅^{-e5 k} P_k`.** -/
theorem diamond2inv_R (k : Fin 4) : diamondOpCusp 2 u2⁻¹ (R k) = (ζ5 ^ e5 k)⁻¹ • R k := by
  have hne : ζ5 ^ e5 k ≠ 0 := pow_ne_zero _ (ζ5_prim.ne_zero (by norm_num))
  have h := LinearMap.congr_fun (diamondOpCusp_mul 2 u2⁻¹ u2) (R k)
  rw [inv_mul_cancel, diamondOpCusp_one, LinearMap.id_apply, LinearMap.comp_apply, diamond2_R,
    map_smul] at h
  calc diamondOpCusp 2 u2⁻¹ (R k)
      = ((ζ5 ^ e5 k)⁻¹ * ζ5 ^ e5 k) • diamondOpCusp 2 u2⁻¹ (R k) := by
        rw [inv_mul_cancel₀ hne, one_smul]
    _ = (ζ5 ^ e5 k)⁻¹ • R k := by rw [mul_smul, ← h]

end

end Paper60.SFTrace25

#print axioms Paper60.SFTrace25.prodChar_table
#print axioms Paper60.SFTrace25.slash_P
#print axioms Paper60.SFTrace25.R_mem
#print axioms Paper60.SFTrace25.diamond2_R
#print axioms Paper60.SFTrace25.diamond2inv_R
