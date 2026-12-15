import Paper60.Row40Hecke.MinusChars
import Paper60.Row40Hecke.Upstairs
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm

/-! # Explicit cusp forms in the −1 eigenspace of δ at level 40

For ψ ∈ {ψ₅, ψ̄₅} put `P ψ = E₁^{1,κ₄₀} · E₁^{ψ,κ₈}`, a product of two normalized weight-one
Eisenstein series with character (Tau Ceti's `normalizedCharE1MF`). It is a modular form of weight
two for Γ₁(40).

* **Cuspidality.** At a cusp with lower-left entry c, the constant term of E₁^{1,κ₄₀} vanishes
  unless 40 ∣ c or c is a unit modulo 40 (`constantTermAt_charE1MF`). In both of these cases the
  constant term of E₁^{ψ,κ₈} vanishes. Constant terms are multiplicative, so every constant term of
  `P ψ` vanishes.
* **Nebentypus.** The diamonds act on `P ψ` by κ₄₀ · ψ · κ₈, which is trivial on Δ = {1, 19, 21, 39}
  and equals −1 at 9. So `P ψ` comes from S₂(Γ_Δ(40)) and lies in the −1 eigenspace of δ. -/

namespace Paper60.Row40Hecke.Minus

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane TauCeti TauCeti.EisensteinSeries
  DirichletCharacter Paper60.IndependentWork.HeckeInclusion ModularForm
open scoped MatrixGroups ModularForm

noncomputable section

/-- Γ₁(40) in GL(2, ℝ). -/
abbrev Γ1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 40).map (mapGL ℝ)

/-- E₁^{1,κ₄₀}. -/
def Ea : ModularForm Γ1 1 :=
  normalizedCharE1MF (1 : DirichletCharacter ℂ 1) kappa40 (by norm_num)

/-- E₁^{ψ,κ₈}. -/
def Eb (ψ : DirichletCharacter ℂ 5) : ModularForm Γ1 1 :=
  normalizedCharE1MF ψ kappa8 (by norm_num)

/-- The product E₁^{1,κ₄₀} · E₁^{ψ,κ₈}, of weight two. -/
def Pmod (ψ : DirichletCharacter ℂ 5) : ModularForm Γ1 (1 + 1) := Ea.mul (Eb ψ)

/-! ### Constant terms -/

private theorem one_inv_apply (x : ZMod 1) : (1 : DirichletCharacter ℂ 1)⁻¹ x = 1 := by
  rw [inv_one, MulChar.one_apply (isUnit_of_subsingleton x)]

theorem constantTermAt_Ea_eq_zero (γ : SL(2, ℤ)) (h40 : ¬ (40 : ℤ) ∣ γ 1 0)
    (hu : ¬ IsUnit ((γ 1 0 : ℤ) : ZMod 40)) : constantTermAt γ Ea = 0 := by
  rw [Ea, normalizedCharE1MF_def, map_smul,
    constantTermAt_charE1MF _ _ isPrimitive_one_level_one kappa40_isPrimitive γ]
  simp only [Nat.cast_ofNat, h40, ite_false, zero_mul, Int.ediv_one, Nat.cast_one, one_dvd,
    ite_true, MulChar.map_nonunit kappa40 hu, sub_zero, smul_zero]

theorem constantTermAt_Eb_eq_zero_of_dvd (ψ : DirichletCharacter ℂ 5) (hψ : ψ.IsPrimitive)
    (γ : SL(2, ℤ)) (h40 : (40 : ℤ) ∣ γ 1 0) : constantTermAt γ (Eb ψ) = 0 := by
  obtain ⟨m, hm⟩ := h40
  have h8 : ((-(γ 1 0 / 8) : ℤ) : ZMod 5) = 0 := by
    rw [hm, show (40 * m) / 8 = 5 * m by omega]
    push_cast
    rw [show (5 : ZMod 5) = 0 from rfl]
    ring
  have h5 : ((γ 1 0 / 5 : ℤ) : ZMod 8) = 0 := by
    rw [hm, show (40 * m) / 5 = 8 * m by omega]
    push_cast
    rw [show (8 : ZMod 8) = 0 from rfl]
    ring
  rw [Eb, normalizedCharE1MF_def, map_smul,
    constantTermAt_charE1MF _ _ hψ kappa8_isPrimitive γ]
  have : Fact (1 < 5) := ⟨by norm_num⟩
  have : Fact (1 < 8) := ⟨by norm_num⟩
  simp only [Nat.cast_ofNat, h8, h5, MulChar.map_zero, zero_mul, ite_self, sub_zero, smul_zero]

theorem constantTermAt_Eb_eq_zero_of_isUnit (ψ : DirichletCharacter ℂ 5) (hψ : ψ.IsPrimitive)
    (γ : SL(2, ℤ)) (hu : IsUnit ((γ 1 0 : ℤ) : ZMod 40)) : constantTermAt γ (Eb ψ) = 0 := by
  rw [ZMod.isUnit_intCast_iff_isCoprime] at hu
  have h8 : ¬ (8 : ℤ) ∣ γ 1 0 := fun h ↦ by
    have := hu.isUnit_of_dvd' (show (8 : ℤ) ∣ ((40 : ℕ) : ℤ) by norm_num) h
    norm_num [Int.isUnit_iff] at this
  have h5 : ¬ (5 : ℤ) ∣ γ 1 0 := fun h ↦ by
    have := hu.isUnit_of_dvd' (show (5 : ℤ) ∣ ((40 : ℕ) : ℤ) by norm_num) h
    norm_num [Int.isUnit_iff] at this
  rw [Eb, normalizedCharE1MF_def, map_smul,
    constantTermAt_charE1MF _ _ hψ kappa8_isPrimitive γ]
  simp only [Nat.cast_ofNat, h8, h5, ite_false, zero_mul, sub_zero, smul_zero]

/-- **`P ψ` is a cusp form.** -/
theorem Pmod_mem_cuspFormSubmodule (ψ : DirichletCharacter ℂ 5) (hψ : ψ.IsPrimitive) :
    Pmod ψ ∈ cuspFormSubmodule Γ1 (1 + 1) := by
  rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  intro γ
  rw [Pmod, constantTermAt_mul]
  by_cases h40 : (40 : ℤ) ∣ γ 1 0
  · rw [constantTermAt_Eb_eq_zero_of_dvd ψ hψ γ h40, mul_zero]
  by_cases hu : IsUnit ((γ 1 0 : ℤ) : ZMod 40)
  · rw [constantTermAt_Eb_eq_zero_of_isUnit ψ hψ γ hu, mul_zero]
  · rw [constantTermAt_Ea_eq_zero γ h40 hu, zero_mul]

/-! ### The cusp form on Γ₁(40) and its diamond action -/

/-- `P ψ` as a cusp form on Γ₁(40). -/
def Pc (ψ : DirichletCharacter ℂ 5) (hψ : ψ.IsPrimitive) : S1 40 :=
  (Pmod_mem_cuspFormSubmodule ψ hψ).choose

theorem coe_Pc (ψ : DirichletCharacter ℂ 5) (hψ : ψ.IsPrimitive) :
    (Pc ψ hψ : ℍ → ℂ) = (Ea : ℍ → ℂ) * (Eb ψ : ℍ → ℂ) := by
  have h := congrArg (fun f : ModularForm Γ1 (1 + 1) ↦ (f : ℍ → ℂ))
    (Pmod_mem_cuspFormSubmodule ψ hψ).choose_spec
  exact h

/-- The value of the nebentypus of `P ψ` at a unit. -/
def chiP (ψ : DirichletCharacter ℂ 5) (d : (ZMod 40)ˣ) : ℂ :=
  kappa40 (d : ZMod 40) * (ψ (ZMod.cast (d : ZMod 40)) * kappa8 (ZMod.cast (d : ZMod 40)))

private theorem Ea_slash (d : (ZMod 40)ˣ) (b : Gamma0 40) (hb : (Gamma0Map 40).toHomUnits b = d) :
    (Ea : ℍ → ℂ) ∣[(1 : ℤ)] (b : SL(2, ℤ)) = kappa40 (d : ZMod 40) • (Ea : ℍ → ℂ) := by
  have hmem := normalizedCharE1MF_mem_modFormCharSpace (N := 40) (1 : DirichletCharacter ℂ 1)
    kappa40 (by norm_num)
  have h := diamondOp_apply_of_mem_modFormCharSpace 1 _ d hmem
  have hc := congrArg (fun f : ModularForm Γ1 1 ↦ (f : ℍ → ℂ)) h
  rw [coe_diamondOp 1 d b hb] at hc
  change (Ea : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) = _
  rw [show (Ea : ℍ → ℂ) = (normalizedCharE1MF (N := 40) (1 : DirichletCharacter ℂ 1) kappa40
    (by norm_num) : ℍ → ℂ) from rfl, hc, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, changeLevel_one, MulChar.one_apply (Units.isUnit d),
    one_mul, changeLevel_eq_cast_of_dvd, ZMod.cast_id', id]

private theorem Eb_slash (ψ : DirichletCharacter ℂ 5) (d : (ZMod 40)ˣ) (b : Gamma0 40)
    (hb : (Gamma0Map 40).toHomUnits b = d) :
    (Eb ψ : ℍ → ℂ) ∣[(1 : ℤ)] (b : SL(2, ℤ)) =
      (ψ (ZMod.cast (d : ZMod 40)) * kappa8 (ZMod.cast (d : ZMod 40))) • (Eb ψ : ℍ → ℂ) := by
  have hmem := normalizedCharE1MF_mem_modFormCharSpace (N := 40) ψ kappa8 (by norm_num)
  have h := diamondOp_apply_of_mem_modFormCharSpace 1 _ d hmem
  have hc := congrArg (fun f : ModularForm Γ1 1 ↦ (f : ℍ → ℂ)) h
  rw [coe_diamondOp 1 d b hb] at hc
  change (Eb ψ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) = _
  rw [show (Eb ψ : ℍ → ℂ) = (normalizedCharE1MF (N := 40) ψ kappa8 (by norm_num) : ℍ → ℂ) from rfl,
    hc, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, changeLevel_eq_cast_of_dvd,
    changeLevel_eq_cast_of_dvd]

/-- The diamond operators act on `P ψ` by its nebentypus. -/
theorem diamondOpCusp_Pc (ψ : DirichletCharacter ℂ 5) (hψ : ψ.IsPrimitive) (d : (ZMod 40)ˣ) :
    diamondOpCusp 2 d (Pc ψ hψ) = chiP ψ d • Pc ψ hψ := by
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d b hb, FunLike.coe_smul, coe_Pc]
  change ((Ea : ℍ → ℂ) * (Eb ψ : ℍ → ℂ)) ∣[(1 + 1 : ℤ)] (b : SL(2, ℤ)) = _
  rw [ModularForm.mul_slash_SL2, Ea_slash d b hb, Eb_slash ψ d b hb, smul_mul_smul_comm, chiP]

/-! ### The nebentypus on Δ and at 9 -/

/-- The nebentypus in the Gaussian-integer model. -/
def totZ (ψZ : MulChar (ZMod 5) GaussianInt) (a : ZMod 40) : GaussianInt :=
  (kappa40Z a : GaussianInt) * ψZ (ZMod.cast a) * (ZMod.χ₈ (ZMod.cast a) : GaussianInt)

theorem chiP_eq_totZ (ψZ : MulChar (ZMod 5) GaussianInt) (d : (ZMod 40)ˣ) :
    chiP (ψZ.ringHomComp GaussianInt.toComplex) d = GaussianInt.toComplex (totZ ψZ (d : ZMod 40)) := by
  simp only [chiP, totZ, kappa40_apply, kappa8_apply, MulChar.ringHomComp_apply, map_mul, mul_assoc]

theorem totZ_delta : ∀ a ∈ ({1, 19, 21, 39} : Finset (ZMod 40)),
    totZ psi5Z a = 1 ∧ totZ psi5barZ a = 1 := by decide

theorem totZ_nine : totZ psi5Z 9 = -1 ∧ totZ psi5barZ 9 = -1 := by decide

/-- `P ψ` is invariant under Γ_Δ(40), for ψ ∈ {ψ₅, ψ̄₅}. -/
theorem Pc_mem_range (ψZ : MulChar (ZMod 5) GaussianInt) (hψZ : ψZ = psi5Z ∨ ψZ = psi5barZ)
    (hψ : IsPrimitive (ψZ.ringHomComp GaussianInt.toComplex : DirichletCharacter ℂ 5)) :
    Pc _ hψ ∈ LinearMap.range (resH gamma1_le_row16) := by
  rw [mem_range_resH_iff gamma1_le_row16 row16_le_gamma0]
  intro b hb
  obtain ⟨x, hx, hxb⟩ := Subgroup.mem_map.mp hb
  have hxb' : x = b := Subtype.ext hxb
  subst hxb'
  have hmem : ((Gamma0Map 40).toHomUnits x : ZMod 40) ∈ NearHurwitzWork.L40a.S40a :=
    NearHurwitzWork.L40a.mem_D40a_iff.mp hx
  rw [diamondOpCusp_Pc, chiP_eq_totZ]
  have h1 : totZ ψZ ((Gamma0Map 40).toHomUnits x : ZMod 40) = 1 := by
    rcases hψZ with rfl | rfl
    · exact (totZ_delta _ hmem).1
    · exact (totZ_delta _ hmem).2
  rw [h1, map_one, one_smul]

/-- `P ψ` as a cusp form on the genus-nine curve X. -/
def PX (ψZ : MulChar (ZMod 5) GaussianInt) (hψZ : ψZ = psi5Z ∨ ψZ = psi5barZ)
    (hψ : IsPrimitive (ψZ.ringHomComp GaussianInt.toComplex : DirichletCharacter ℂ 5)) : SX :=
  (Pc_mem_range ψZ hψZ hψ).choose

theorem resH_PX (ψZ : MulChar (ZMod 5) GaussianInt) (hψZ : ψZ = psi5Z ∨ ψZ = psi5barZ)
    (hψ : IsPrimitive (ψZ.ringHomComp GaussianInt.toComplex : DirichletCharacter ℂ 5)) :
    resH gamma1_le_row16 (PX ψZ hψZ hψ) = Pc _ hψ :=
  (Pc_mem_range ψZ hψZ hψ).choose_spec

theorem coe_PX (ψZ : MulChar (ZMod 5) GaussianInt) (hψZ : ψZ = psi5Z ∨ ψZ = psi5barZ)
    (hψ : IsPrimitive (ψZ.ringHomComp GaussianInt.toComplex : DirichletCharacter ℂ 5)) :
    (PX ψZ hψZ hψ : ℍ → ℂ) = (Pc _ hψ : ℍ → ℂ) := by
  rw [← resH_PX ψZ hψZ hψ, coe_resH]

/-- `P ψ` lies in the −1 eigenspace of δ. -/
theorem delta_PX (ψZ : MulChar (ZMod 5) GaussianInt) (hψZ : ψZ = psi5Z ∨ ψZ = psi5barZ)
    (hψ : IsPrimitive (ψZ.ringHomComp GaussianInt.toComplex : DirichletCharacter ℂ 5)) :
    delta (PX ψZ hψZ hψ) = -PX ψZ hψZ hψ := by
  apply resH_injective gamma1_le_row16
  rw [delta, resH_diamondH, resH_PX, diamondOpCusp_Pc, chiP_eq_totZ, map_neg, resH_PX]
  have h9 : totZ ψZ (d9 : ZMod 40) = -1 := by
    rcases hψZ with rfl | rfl
    · exact totZ_nine.1
    · exact totZ_nine.2
  rw [h9, map_neg, map_one, neg_one_smul]

end
end Paper60.Row40Hecke.Minus
