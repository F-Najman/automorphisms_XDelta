import CheckFLTNewformHeckeCharacters
import CheckLevelGroup
import Theorems.Thm_ModularCurve_heckeDiamondInputsHAll
import Theorems.Thm_CuspForm_qCoeff_heckeTLinH_eq_qCoeff_mul_add_pow_mul_qCoeff_diamondLinH
import Paper60.Hecke127Descent.Result

/-! # The Hecke operator at 127 on the rational Tate modules at level 63

The nine pivot coefficients identify FLT's Hecke action with the operator used
for the integral matrix calculation. The diamond is compared by the slash action.
The simultaneous integral relations then pass to the arithmetic Tate module
using the comparison through parabolic cohomology. -/

set_option autoImplicit false

namespace Paper60.Level63.HeckeTate

open HeckeAt127 Hecke127Diamond DeckCentral OggHecke OggHecke.TateComparison
open ModularCurve UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm UpperHalfPlane TensorProduct

noncomputable section

private theorem prime127 : Nat.Prime 127 := by decide
private theorem good127 : ¬ 127 ∣ 63 := by decide

/-- The arithmetic rational Tate space for the given subgroup at level 63. -/
abbrev V (Δ : Subgroup (ZMod 63)ˣ) (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⊗[ℤ_[p]] TateModule p (JH 63 Δ)

/-- FLT's Hecke operator at 127 on this space. -/
def hecke (Δ : Subgroup (ZMod 63)ˣ) (p : ℕ) [Fact p.Prime] : Module.End ℚ_[p] (V Δ p) :=
  (tateGenOpH 63 Δ ∅ p (.T 127 prime127 (by simp) good127)).baseChange ℚ_[p]

/-- The lower-right entry of the nontrivial diamond representative. -/
def diamondUnit : (ZMod 63)ˣ := ZMod.unitOfCoprime 2 (by decide)

theorem gamma0Units_diamondSL :
    CohCarrier.gamma0Units 63 ⟨diamondSL, diamondSL_mem⟩ = diamondUnit := by
  apply Units.ext
  rw [CohCarrier.val_gamma0Units]
  change ((diamondSL 1 1 : ℤ) : ZMod 63) = (2 : ZMod 63)
  rw [diamondSL_11]
  norm_num

/-- FLT's diamond with label 2 on the rational Tate module. -/
def diamond (p : ℕ) [Fact p.Prime] : Module.End ℚ_[p] (V delta63 p) :=
  (tateGenOpH 63 delta63 ∅ p (.dia diamondUnit)).baseChange ℚ_[p]

private abbrev Forms (Δ : Subgroup (ZMod 63)ˣ) :=
  CuspForm (CohCarrier.GammaH 63 Δ) 2

private def heckeIndex : GoodHeckeGen 63 ∅ := .inl ⟨127, prime127, good127, by simp⟩

/-- Identify two presentations of the same cusp space by the identity on functions. -/
private def identify {Δ : Subgroup (ZMod 63)ˣ} {Γ : Subgroup SL(2, ℤ)}
    (h : CohCarrier.GammaH 63 Δ = Γ) : Forms Δ ≃ₗ[ℂ] CuspForm Γ 2 where
  toFun := CuspForm.restrict (Subgroup.map_mono h.ge)
  invFun := CuspForm.restrict (Subgroup.map_mono h.le)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def toS : Forms delta63 ≃ₗ[ℂ] S :=
  identify (OggPort.gammaH_eq_gammaDelta 63 delta63)

/-- The coefficient formula below index 127 is independent of the subgroup. -/
private theorem coeff_hecke (Δ : Subgroup (ZMod 63)ˣ) (f : Forms Δ) {m : ℕ}
    (hm : 0 < m) (hm' : m < 127) :
    (qExpansion 1 (cuspHeckeGenerator 63 Δ ∅ heckeIndex f : ℍ → ℂ)).coeff m =
      (qExpansion 1 (f : ℍ → ℂ)).coeff (127 * m) := by
  have hn : ¬ 127 ∣ m := fun h ↦ (not_le_of_gt hm') (Nat.le_of_dvd hm h)
  have hc := CuspForm.qCoeff_heckeTLinH_eq_qCoeff_mul_add_pow_mul_qCoeff_diamondLinH
    63 Δ 2 prime127 good127 f m
  rw [ite_eq_right hn, mul_zero, add_zero, Nat.mul_comm m 127] at hc
  exact hc

private theorem pivot_bounds : ∀ i : Fin 9, 0 < (pivot i).val ∧ (pivot i).val < 127 := by
  decide +kernel

private theorem compare_hecke :
    toS.conjRingEquiv (cuspHeckeGenerator 63 delta63 ∅ heckeIndex) = T := by
  apply LinearMap.ext
  intro f
  apply cuspBasis.repr.injective
  ext i
  rw [repr_eq_pivot, repr_eq_pivot, coeff_T _ (pivot_bounds i).1 (pivot_bounds i).2]
  exact coeff_hecke delta63 (toS.symm f) (pivot_bounds i).1 (pivot_bounds i).2

private theorem compare_diamond_slash (f : S) :
    (toS.conjRingEquiv (cuspHeckeGenerator 63 delta63 ∅ (.inr diamondUnit)) f : ℍ → ℂ) =
      (f : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL :=
  CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD 63 delta63 2) diamondUnit
    ⟨diamondSL, diamondSL_mem⟩ gamma0Units_diamondSL (toS.symm f)

open MvPolynomial

/-- Integral simultaneous relations survive passage from the cusp space to the
arithmetic Tate module, with the Hecke and diamond labels fixed. -/
private theorem exists_eval (Δ : Subgroup (ZMod 63)ˣ) (p : ℕ) [Fact p.Prime] :
    ∃ F : MvPolynomial (GoodHeckeGen 63 ∅) ℤ →+* Module.End ℚ_[p] (V Δ p),
      F (X heckeIndex) = hecke Δ p ∧
      (∀ d : (ZMod 63)ˣ, F (X (.inr d)) = (tateGenOpH 63 Δ ∅ p (.dia d)).baseChange ℚ_[p]) ∧
      ∀ f g, cuspHeckeEval 63 Δ ∅ f = cuspHeckeEval 63 Δ ∅ g → F f = F g := by
  obtain ⟨G, hG, hker⟩ := exists_tateHeckeEval 63 Δ ∅ p (heckeDiamondInputsHAll 63 Δ)
  let ι := (TateHeckeAlgebra 63 Δ ∅ p).val.toRingHom
  refine ⟨ι.comp G, ?_, ?_, fun f g h ↦ congrArg ι ?_⟩
  · rw [RingHom.comp_apply, hG]
    rfl
  · intro d
    rw [RingHom.comp_apply, hG]
    rfl
  · rw [← sub_eq_zero, ← map_sub G f g, hker, map_sub, h, sub_self]

/-- The cubic relation on the arithmetic Tate module for the genus-nine curve. -/
theorem cubic (p : ℕ) [Fact p.Prime] :
    hecke delta63 p * (hecke delta63 p - 8) * (hecke delta63 p + 16) = 0 := by
  obtain ⟨F, hF, -, hrel⟩ := exists_eval delta63 p
  have h := hrel (X heckeIndex * (X heckeIndex - 8) * (X heckeIndex + 16)) 0 (by
    apply toS.conjRingEquiv.injective
    simp only [map_mul, map_sub, map_add, map_ofNat, map_zero, cuspHeckeEval_X, compare_hecke]
    exact cubic_T)
  simpa only [map_mul, map_sub, map_add, map_ofNat, map_zero, hF] using h

/-- The nontrivial diamond is determined by the square of the Hecke operator. -/
theorem hecke_square_diamond (p : ℕ) [Fact p.Prime] :
    (24576 : ℚ_[p]) • (1 - diamond p) = hecke delta63 p ^ 2 * (hecke delta63 p ^ 2 - 64) := by
  have hd : toS.conjRingEquiv (cuspHeckeGenerator 63 delta63 ∅ (.inr diamondUnit)) = D := by
    apply LinearMap.ext
    intro f
    exact DFunLike.coe_injective ((compare_diamond_slash f).trans (D_slash f).symm)
  obtain ⟨F, hF, hD, hrel⟩ := exists_eval delta63 p
  have h := hrel (24576 * (1 - X (.inr diamondUnit))) (X heckeIndex ^ 2 * (X heckeIndex ^ 2 - 64)) (by
    apply toS.conjRingEquiv.injective
    simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, cuspHeckeEval_X, compare_hecke]
    rw [hd]
    simpa only [ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat] using Hecke127Diamond.hecke_square_diamond)
  rw [ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_pow, hF, hD, diamond] using h

theorem diamondUnit_not_mem : diamondUnit ∉ delta63 := by
  intro h
  apply diamondSL_not_mem
  rw [← OggPort.gammaH_eq_gammaDelta, CohCarrier.mem_GammaH_iff]
  exact ⟨diamondSL_mem, gamma0Units_diamondSL.symm ▸ h⟩

/-- All labels outside the index-two subgroup give the same Tate action.
In particular the label and its inverse agree. -/
theorem diamond_of_not_mem (p : ℕ) [Fact p.Prime] (d : (ZMod 63)ˣ) (hd : d ∉ delta63) :
    (tateGenOpH 63 delta63 ∅ p (.dia d)).baseChange ℚ_[p] = diamond p := by
  obtain ⟨F, -, hD, hrel⟩ := exists_eval delta63 p
  let a := CuspForm.gammaLift 63 d
  let b := CuspForm.gammaLift 63 diamondUnit
  have hm : (a : SL(2, ℤ)) * (b : SL(2, ℤ))⁻¹ ∈ CohCarrier.GammaH 63 delta63 := by
    refine CohCarrier.mem_GammaH_iff.mpr ⟨(a * b⁻¹).2, ?_⟩
    change CohCarrier.gamma0Units 63 (a * b⁻¹) ∈ delta63
    rw [map_mul, map_inv, CuspForm.gamma0Units_gammaLift, CuspForm.gamma0Units_gammaLift,
      Subgroup.mul_mem_iff_of_index_two delta63_index, inv_mem_iff]
    exact iff_of_false hd diamondUnit_not_mem
  have h := hrel (X (.inr d)) (X (.inr diamondUnit)) (by
    rw [cuspHeckeEval_X, cuspHeckeEval_X]
    apply LinearMap.ext
    intro f
    apply DFunLike.coe_injective
    change ⇑(CuspForm.diamondLinH 2 d f) = ⇑(CuspForm.diamondLinH 2 diamondUnit f)
    rw [CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD 63 delta63 2),
      CuspForm.coe_diamondLinH_apply 2 (CuspForm.stableD 63 delta63 2)]
    have hs := SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem (mapGL ℝ) hm)
    have he : (a : SL(2, ℤ)) =
        ((a : SL(2, ℤ)) * (b : SL(2, ℤ))⁻¹) * (b : SL(2, ℤ)) := by group
    change (f : ℍ → ℂ) ∣[(2 : ℤ)] (mapGL ℝ (a : SL(2, ℤ))) =
      (f : ℍ → ℂ) ∣[(2 : ℤ)] (mapGL ℝ (b : SL(2, ℤ)))
    rw [he, map_mul, SlashAction.slash_mul, hs])
  rw [hD, hD] at h
  exact h

private def toS0 : Forms ⊤ ≃ₗ[ℂ] S0 :=
  identify (by
    rw [CohCarrier.GammaH, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype])

private theorem compare_hecke_zero :
    toS0.conjRingEquiv (cuspHeckeGenerator 63 ⊤ ∅ heckeIndex) = T0 := by
  apply LinearMap.ext
  intro f
  apply pullback_injective
  apply cuspBasis.repr.injective
  ext i
  rw [repr_eq_pivot, repr_eq_pivot, coe_pullback, coe_pullback,
    coeff_T0 _ (pivot_bounds i).1 (pivot_bounds i).2]
  exact coeff_hecke ⊤ (toS0.symm f) (pivot_bounds i).1 (pivot_bounds i).2

/-- The two-factor relation on the rational Tate module for X₀(63). -/
theorem quadratic (p : ℕ) [Fact p.Prime] : hecke ⊤ p * (hecke ⊤ p - 8) = 0 := by
  obtain ⟨F, hF, -, hrel⟩ := exists_eval ⊤ p
  have h := hrel (X heckeIndex * (X heckeIndex - 8)) 0 (by
    apply toS0.conjRingEquiv.injective
    simp only [map_mul, map_sub, map_ofNat, map_zero, cuspHeckeEval_X, compare_hecke_zero]
    exact Hecke127Descent.quadratic_T0)
  simpa only [map_mul, map_sub, map_ofNat, map_zero, hF] using h

section BaseChange
variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]

theorem cubic_baseChange :
    (hecke delta63 p).baseChange K * ((hecke delta63 p).baseChange K - 8) *
      ((hecke delta63 p).baseChange K + 16) = 0 := by
  have h := congrArg (Module.End.baseChangeHom ℚ_[p] K (V delta63 p)) (cubic p)
  rw [map_mul, map_mul, map_sub, map_add, map_ofNat, map_ofNat, map_zero] at h
  exact h

theorem hecke_square_diamond_baseChange :
    (24576 : K) • (1 - (diamond p).baseChange K) =
      (hecke delta63 p).baseChange K ^ 2 * ((hecke delta63 p).baseChange K ^ 2 - 64) := by
  have hd := hecke_square_diamond p
  rw [ofNat_smul_eq_nsmul] at hd ⊢
  have h := congrArg (Module.End.baseChangeHom ℚ_[p] K (V delta63 p)) hd
  rw [map_nsmul, map_sub, map_one, map_mul, map_sub, map_pow, map_ofNat] at h
  exact h

theorem quadratic_baseChange :
    (hecke ⊤ p).baseChange K * ((hecke ⊤ p).baseChange K - 8) = 0 := by
  have h := congrArg (Module.End.baseChangeHom ℚ_[p] K (V ⊤ p)) (quadratic p)
  rw [map_mul, map_sub, map_ofNat, map_zero] at h
  exact h

end BaseChange

#print axioms gamma0Units_diamondSL
#print axioms diamondUnit_not_mem
#print axioms diamond_of_not_mem
#print axioms cubic
#print axioms hecke_square_diamond
#print axioms quadratic
#print axioms cubic_baseChange
#print axioms hecke_square_diamond_baseChange
#print axioms quadratic_baseChange

end
end Paper60.Level63.HeckeTate
