import Paper60.Level63EtaTranslation
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.ModularForm
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion

/-! The bad-prime operator on the actual intermediate cusp space at level 63. -/

namespace Paper60.Level63

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane TauCeti HeckeRing.GL2
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

set_option maxHeartbeats 900000

private theorem slash_uThree (f : CuspForm etaLevel63 2) (A : GL (Fin 2) ℝ)
    (hA : A ∈ etaLevel63) :
    (heckeSlashUpperTri 2 3 (f : ℍ → ℂ)) ∣[(2 : ℤ)] A =
      heckeSlashUpperTri 2 3 (f : ℍ → ℂ) := by
  obtain ⟨g, hg, rfl⟩ := hA
  obtain ⟨hg0, u, hu, he⟩ := mem_gammaDelta_iff.mp hg
  have invariant : ∀ δ ∈ Gamma0 63, ((δ 1 1 : ℤ) : ZMod 63) = ((g 1 1 : ℤ) : ZMod 63) →
      (f : ℍ → ℂ) ∣[(2 : ℤ)] (mapGL ℚ δ : GL (Fin 2) ℚ) = (1 : ℂ) • (f : ℍ → ℂ) := by
    intro δ hδ0 hd
    have hg' : δ ∈ gammaDelta 63 delta63 :=
      mem_gammaDelta_iff.mpr ⟨hδ0, u, hu, he.trans hd.symm⟩
    have hm : (mapGL ℝ δ : GL (Fin 2) ℝ) ∈ etaLevel63 :=
      Subgroup.mem_map_of_mem _ hg'
    have hreal : (f : ℍ → ℂ) ∣[(2 : ℤ)] (mapGL ℝ δ : GL (Fin 2) ℝ) = f :=
      f.slash_action_eq' _ hm
    exact (_root_.ModularForm.rat_slash_mapGL 2 (f : ℍ → ℂ) δ).trans
      (hreal.trans (one_smul ℂ (f : ℍ → ℂ)).symm)
  have H := heckeSlashUpperTri_slash_mapGL_of_mem_Gamma0 (N := 63) (p := 3)
    (u := 1) (f := (f : ℍ → ℂ)) 2 (by decide : 3 ∣ 63) hg0 invariant
  rw [one_smul] at H
  exact (_root_.ModularForm.rat_slash_mapGL 2 (heckeSlashUpperTri 2 3 (f : ℍ → ℂ)) g).symm.trans H

/-- The upper-triangular Hecke operator U₃ at level 63. -/
def uThree (f : CuspForm etaLevel63 2) : CuspForm etaLevel63 2 where
  toFun := heckeSlashUpperTri 2 3 (f : ℍ → ℂ)
  slash_action_eq' := slash_uThree f
  holo' := mdifferentiable_heckeSlashUpperTri 2 3 (ModularFormClass.holo f)
  zero_at_cusps' hc :=
    isZeroAt_heckeSlashUpperTri 2 3 (fun _ h => CuspFormClass.zero_at_cusps f h) hc

@[simp]
theorem coe_uThree (f : CuspForm etaLevel63 2) :
    (⇑(uThree f) : ℍ → ℂ) = heckeSlashUpperTri 2 3 f := rfl

/-- The coefficient of (q^n) after (U_3) is the original coefficient of (q^{3n}). -/
@[simp]
theorem uThree_qExpansion_coeff (f : CuspForm etaLevel63 2) (n : ℕ) :
    (qExpansion 1 (uThree f)).coeff n = (qExpansion 1 f).coeff (3 * n) := by
  rw [coe_uThree]
  exact qExpansion_coeff_heckeSlashUpperTri' 2 3 one_mem_strictPeriods_etaLevel63 (by decide) f n

/-- The alternative eighth basis form from the (U_3) certificate. -/
def etaUThreeCuspForm : CuspForm etaLevel63 2 := uThree (etaCuspForm 0)

@[simp]
theorem etaUThreeCuspForm_qExpansion_coeff (n : ℕ) :
    (qExpansion 1 etaUThreeCuspForm).coeff n = (qExpansion 1 (etaCuspForm 0)).coeff (3 * n) :=
  uThree_qExpansion_coeff (etaCuspForm 0) n

end
end Paper60.Level63
