import SFTrace25Char
import P41Genus

/-! # SFTrace25Space · `S₂(25, χ)` for the characters of order 5 is the line `ℂ·P_k` (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026.

* `finrank_SH : finrank S₂(Γ_Δ(25)) = 4` (`Criterion.finrank_SH_eq_genus` and
  `OpusFour.Table1Mask.T1Row3.genus_H`), so the four products `PC k` form a basis of
  `S₂(Γ_Δ(25))` (`basisPC`): they span the four independent coordinates `x i`
  (`T1R3.sections_independent`).
* `mem_span_R_of_diamond`: a form on `Γ₁(25)` coming from `Γ_Δ(25)` with `⟨2⟩ f = ζ₅^{e5 k} f` is a
  multiple of `R k` (the values `ζ₅^{e5 k}` are distinct).
* `S2_eq_span`: for every Dirichlet character `χ` mod `25` with `χ(2) = ζ₅^{e5 k}`,
  `cuspFormCharSpace 2 χ = ℂ·R k` and `finrank_S2 = 1`. (Such `χ` is trivial on `Δ`, so its forms
  come from `Γ_Δ(25)` by `HeckeInclusion.mem_range_resH_iff`.)
-/

set_option autoImplicit false

namespace Paper60.SFTrace25

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti ModularForm
open Paper60.OpusBases.T1R3 Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups ModularForm

noncomputable section

instance : FiniteDimensional ℂ (SH H) := finiteDimensional_SH

/-- **`dim S₂(Γ_Δ(25)) = 4`** (genus of `X_Δ(25)`, Table 1 row 3). -/
theorem finrank_SH : Module.finrank ℂ (SH H) = 4 :=
  (Criterion.finrank_SH_eq_genus Da).trans OpusFour.Table1Mask.T1Row3.genus_H

theorem x_independent : LinearIndependent ℂ x :=
  LinearIndependent.of_comp CuspForm.toModularFormₗ sections_independent

theorem span_PC : Submodule.span ℂ (Set.range PC) = ⊤ := by
  have hx : Submodule.span ℂ (Set.range x) = ⊤ :=
    x_independent.span_eq_top_of_card_eq_finrank (by rw [finrank_SH, Fintype.card_fin])
  rw [eq_top_iff, ← hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem PC_independent : LinearIndependent ℂ PC :=
  linearIndependent_of_top_le_span_of_card_eq_finrank span_PC.ge
    (by rw [finrank_SH, Fintype.card_fin])

/-- **The basis `P₀, …, P₃` of `S₂(Γ_Δ(25))`.** -/
def basisPC : Module.Basis (Fin 4) ℂ (SH H) := Module.Basis.mk PC_independent span_PC.ge

theorem basisPC_apply (k : Fin 4) : basisPC k = PC k := Module.Basis.mk_apply _ _ _

theorem R_independent : LinearIndependent ℂ R :=
  PC_independent.map' (resH h1) (LinearMap.ker_eq_bot.mpr (resH_injective h1))

theorem R_ne_zero (k : Fin 4) : R k ≠ 0 := R_independent.ne_zero k

theorem ζ5_pow_e5_inj {j k : Fin 4} (h : ζ5 ^ e5 j = ζ5 ^ e5 k) : j = k :=
  e5_injective (ζ5_prim.pow_inj (e5_lt j) (e5_lt k) h)

/-- Every form on `Γ_Δ(25)`, on `Γ₁(25)`, is a combination of the `R k`. -/
theorem exists_coords (f : S1 25) (hf : f ∈ LinearMap.range (resH h1)) :
    ∃ c : Fin 4 → ℂ, f = ∑ j, c j • R j := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨basisPC.repr g, ?_⟩
  conv_lhs => rw [← basisPC.sum_repr g]
  simp only [map_sum, map_smul, basisPC_apply]
  rfl

/-- **The `ζ₅^{e5 k}`-eigenspace of `⟨2⟩` on forms from `Γ_Δ(25)` is `ℂ·R k`.** -/
theorem mem_span_R_of_diamond (k : Fin 4) (f : S1 25) (hf : f ∈ LinearMap.range (resH h1))
    (h2 : diamondOpCusp 2 u2 f = ζ5 ^ e5 k • f) : f ∈ Submodule.span ℂ {R k} := by
  obtain ⟨c, rfl⟩ := exists_coords f hf
  have hsum : ∑ j, (c j * (ζ5 ^ e5 j - ζ5 ^ e5 k)) • R j = 0 := by
    have e : diamondOpCusp 2 u2 (∑ j, c j • R j) - ζ5 ^ e5 k • ∑ j, c j • R j = 0 := by
      rw [h2, sub_self]
    rw [← e, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, diamond2_R, smul_smul, smul_smul, ← sub_smul]
    ring_nf
  have hc := Fintype.linearIndependent_iff.mp R_independent _ hsum
  have hz : ∀ j, j ≠ k → c j = 0 := by
    intro j hj
    have h := hc j
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd (ζ5_pow_e5_inj (sub_eq_zero.mp h)) hj
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by rw [hz j hj, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `S₂(25, χ)` in the library's sense: Tau Ceti's joint `χ`-eigenspace of the diamond operators
on `S₂(Γ₁(25))`. -/
abbrev S2 (χ : DirichletCharacter ℂ 25) : Submodule ℂ (S1 25) := cuspFormCharSpace 2 χ.toUnitHom

/-- A character with `χ(2) = ζ₅^{e5 k}` is trivial on `Δ = {1, 7, 18, 24}`, so its forms come from
`Γ_Δ(25)`. -/
theorem S2_le_range (χ : DirichletCharacter ℂ 25) (k : Fin 4) (h2 : χ 2 = ζ5 ^ e5 k) :
    S2 χ ≤ LinearMap.range (resH h1) := by
  intro f hf
  apply (mem_range_resH_iff h1 h0 f).mpr
  intro b hb
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 _ _ hf, MulChar.coe_toUnitHom,
    chi_val χ k h2 _ (units_25' _)]
  have hS := (mem_H_iff _ hb).2
  have hp := prod_check k _ (S3_val _ hS)
  have he : (((Gamma0Map 25).toHomUnits b : (ZMod 25)ˣ) : ZMod 25) =
      (((b : SL(2, ℤ)) 1 1 : ℤ) : ZMod 25) := rfl
  rw [he, hp, toC20_one, one_smul]

/-- **`S₂(25, χ) = ℂ·P_k`** for `χ(2) = ζ₅^{e5 k}`. -/
theorem S2_eq_span (χ : DirichletCharacter ℂ 25) (k : Fin 4) (h2 : χ 2 = ζ5 ^ e5 k) :
    S2 χ = Submodule.span ℂ {R k} := by
  apply le_antisymm
  · intro f hf
    apply mem_span_R_of_diamond k f (S2_le_range χ k h2 hf)
    rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 _ _ hf, MulChar.coe_toUnitHom, coe_u2, h2]
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (R_mem χ k h2)

/-- **`dim S₂(25, χ) = 1`** for `χ(2) = ζ₅^{e5 k}`. -/
theorem finrank_S2 (χ : DirichletCharacter ℂ 25) (k : Fin 4) (h2 : χ 2 = ζ5 ^ e5 k) :
    Module.finrank ℂ (S2 χ) = 1 := by
  rw [S2_eq_span χ k h2, finrank_span_singleton (R_ne_zero k)]

end

end Paper60.SFTrace25

#print axioms Paper60.SFTrace25.finrank_SH
#print axioms Paper60.SFTrace25.basisPC
#print axioms Paper60.SFTrace25.mem_span_R_of_diamond
#print axioms Paper60.SFTrace25.S2_eq_span
#print axioms Paper60.SFTrace25.finrank_S2
