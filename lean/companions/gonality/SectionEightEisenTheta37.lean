import SectionEightEisenOrbits
import Paper60.Exceptional37Work.Relation37
import TauCeti.NumberTheory.ModularForms.Cusps.Prime

/-! # The missing ordinary summand at level 37

The products contribute only 8. Adjoin the theta combination 2 f₃₇ₐ
from the ordinary model. A four-coefficient minor separates the new line
from the three old vectors in this calculation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9600000
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Eisen.Level37H18
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup HeckeRing.GL2
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open ModularForm TauCeti.ModularForm Paper60.Theta37
open scoped MatrixGroups ModularForm UpperHalfPlane Matrix

noncomputable section

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem g1_cusp : g1 ∈ cuspFormSubmodule G37 2 := by
  have he (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hΓ : Γ = Gamma0 37)
      (f : ModularForm (Γ.map (mapGL ℝ)) 2) :
      f ∈ cuspFormSubmodule _ _ ↔ constantTermAt 1 f = 0 := by
    subst Γ
    exact weight_two_mem_cuspFormSubmodule_Gamma0_prime_iff f
  rw [he _ gammaDelta37_eq, constantTermAt_eq_coeff_zero_qExpansionAt, qExpansionAt_one]
  change PowerSeries.coeff 0 (Q 2 g1) = _
  rw [coeff_g1 _ (by decide), show tg1 0 = 0 by decide, Int.cast_zero]

private def theta : CuspForm G37 2 :=
  (show ∃ f, CuspForm.toModularFormₗ f = g1 from g1_cusp).choose

private def ordinary : SH (Gamma0 37) :=
  CuspForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp theta (by
    intro g hg
    apply SlashInvariantFormClass.slash_action_eq
    rwa [show G37 = (Gamma0 37).map (mapGL ℝ) by rw [G37, gammaDelta37_eq]])

private theorem theta_coeff (n : ℕ) (hn : n < 26) :
    (qExpansion 1 (ordinary : ℍ → ℂ)).coeff n = (tg1 n : ℂ) := by
  have he : CuspForm.toModularFormₗ theta = g1 :=
    (show ∃ f, CuspForm.toModularFormₗ f = g1 from g1_cusp).choose_spec
  have hh := coeff_g1 n hn
  change (qExpansion G37.strictWidthInfty g1).coeff n = _ at hh
  rw [width_one, ← he, show ⇑(CuspForm.toModularFormₗ theta) = ⇑theta from
    funext (CuspForm.toModularFormₗ_apply theta)] at hh
  rw [ordinary, CuspForm.coe_ofSlashInvariant]
  exact hh

private theorem valid : validB 37 96068509338 = true := by decide +kernel
private abbrev H := maskSub _ valid

private def extra : Eta.Space H := pullback (gammaDelta_le_gamma0 37 H) ordinary

private theorem diamond_extra (d : (ZMod 37)ˣ) : Eta.diamond H d extra = extra :=
  diamondH_pullback (dvd_refl 37) _ _ d ordinary

private def F : Fin 4 → Eta.Space H :=
  Fin.snoc (fun i : Fin 3 => Eisen.form (quad_cusp (boundary i)) (invariant valid i)) extra

private def coeffs : Fin 4 → ℕ → ℤ := Fin.snoc q tg1

private theorem coeffs_eq (i : Fin 4) (n : ℕ) (hn : n < 26) :
    Eta.coeff H n (F i) = (coeffs i n : ℂ) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [F, coeffs, Fin.snoc_last, Fin.snoc_last, Eta.coeff_apply, extra, coe_pullback]
    exact theta_coeff n hn
  · rw [F, coeffs, Fin.snoc_castSucc, Fin.snoc_castSucc, Eisen.coeff_form]
    exact congrArg Int.cast (expanded j ⟨n,by omega⟩)

private def T : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,1,0,0; -2,0,2,0; 0,-1,0,0; 0,0,0,-2]
private def R : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,0,1,0; 0,-1,0,0; 1,0,0,0; 0,0,0,1]
private def left : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2,0,0,-1; 4,4,0,2; 6,0,4,3; 21904,0,0,10952]

private theorem li : LinearIndependent ℂ F :=
  Eta.independent_of_coeff F (fun i : Fin 4 => i.val+1)
    (fun i j => coeffs i (j.val+1)) (fun i j => coeffs_eq i _ (by omega))
    left (c := 87616) (by decide) (by decide +kernel)

private theorem eq_of_jet (f g : Eta.Space H)
    (h : ∀ n ≤ 12, Eta.coeff H n f = Eta.coeff H n g) : f = g := by
  have hb : (gammaDelta 37 H).index = 76 := by
    rw [index_gammaDelta, index_Gamma0_eq_psiB, index_maskSub]
    decide +kernel
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [Subgroup.card_quotient_mapGL_eq_index, hb] at hi
  have hw : (gammaDelta 37 H).strictWidthInfty = 1 := by
    apply Subgroup.strictWidthInfty_eq_one_of_T_mem
    apply gamma1_le_gammaDelta
    simp [ModularGroup.coe_T]
  rw [hw,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi

private def diamondJet (v : ZMod 37) : Fin 4 → ℕ → ℤ :=
  Fin.snoc (fun j => jet (dilate e v) (w j)) tg1

private theorem diamond_coeffs (u : (ZMod 37)ˣ) (i : Fin 4) (n : ℕ) (hn : n < 26) :
    Eta.coeff H n (Eta.diamond H u (F i)) = (diamondJet (↑u⁻¹) i n : ℂ) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [F, diamondJet, Fin.snoc_last, Fin.snoc_last, diamond_extra, Eta.coeff_apply,
      extra, coe_pullback]
    exact theta_coeff n hn
  · rw [F, diamondJet, Fin.snoc_castSucc, Fin.snoc_castSucc, coeff_diamond]

private theorem hecke_check : ∀ i (n : Fin 13),
    coeffs i (2*n.val) + (if 2 ∣ n.val then 2 * diamondJet 19 i (n.val/2) else 0) =
      ∑ j, T j i * coeffs j n := by decide +kernel

private theorem diamond_check : ∀ i (n : Fin 13),
    diamondJet 2 i n = ∑ j, R j i * coeffs j n := by decide +kernel

theorem combined (hv : validB 37 96068509338 = true) :
    (12 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  have htrace : (R * T * T).trace = 12 := by decide +kernel
  rw [trace_comparison, ← show (((R*T*T).trace : ℤ) : ℝ) = 12 by rw [htrace]; norm_num]
  have hc : Nat.Coprime 2 37 := by decide
  apply matrix_trace_bound hc F li R T
  · intro i
    apply eq_of_jet
    intro n hn
    rw [Eta.coeff_hecke Nat.prime_two hc, coeffs_eq i _ (by omega),
      diamond_coeffs _ _ _ (by omega),
      show (↑(ZMod.unitOfCoprime 2 hc)⁻¹ : ZMod 37) = 19 by
        apply (ZMod.unitOfCoprime 2 hc).isUnit.mul_right_inj.mp
        rw [Units.mul_inv, ZMod.coe_unitOfCoprime]
        decide, map_sum]
    simp only [map_smul, smul_eq_mul, coeffs_eq _ n (by omega)]
    exact_mod_cast hecke_check i ⟨n, by omega⟩
  · intro i
    apply eq_of_jet
    intro n hn
    rw [diamond_coeffs _ _ _ (by omega), inv_inv,
      show (↑(ZMod.unitOfCoprime 2 (show Nat.Coprime 2 37 by decide)) : ZMod 37) = 2 by decide, map_sum]
    simp only [map_smul, smul_eq_mul, coeffs_eq _ n (by omega)]
    exact_mod_cast diamond_check i ⟨n, by omega⟩

#print axioms combined
end
end Paper60.OggPort.Scan.Eisen.Level37H18
