import SectionEightEta
import SectionEightEisenBoundary

/-! # Descent and diamond action on quadratic expressions in Eisenstein series -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup HeckeRing.GL2
open IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open ModularForm TauCeti.ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

variable {N s : ℕ} [NeZero N]

/-- Prime-level notation used by the numerical certificates. -/
def scale [Fact N.Prime] (e : Fin s → Pair N) (u : ZMod N) : Fin s → Pair N :=
  fun t => ((e t).1 * u, (e t).2 * u)

def productCoeff (e : Pair N) (n : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (n+1), fourier e.1 r * fourier e.2 (n-r)

def jet (e : Fin s → Pair N) (w : Fin s → ℤ) (n : ℕ) : ℤ :=
  ∑ t, w t * productCoeff (e t) n

theorem quad_coeff (e : Fin s → Pair N) (w : Fin s → ℤ) (n : ℕ) :
    (qExpansion 1 (quad e w)).coeff n = (jet e w n : ℂ) := by
  let L := qExpansionLinearMap one_pos (one_mem_strictPeriods_Gamma1_map N) 2
  have he (i j : ZMod N) : L ((series i).mul (series j)) =
      qExpansion 1 (series i) * qExpansion 1 (series j) :=
    ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma1_map N) _ _
  change (PowerSeries.coeff n) (L (quad e w)) = _
  simp only [quad, map_sum, map_smul, smul_eq_mul, he, jet, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [series_coeff, productCoeff, Int.cast_sum, Int.cast_mul]

theorem quad_fun (e : Fin s → Pair N) (w : Fin s → ℤ) :
    ⇑(quad e w) = ∑ t, (w t : ℂ) • (⇑(series (e t).1) * ⇑(series (e t).2)) := by
  let L : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun f => ⇑f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change L (quad e w) = _
  rw [quad, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul]
  exact congrArg ((w t : ℂ) • ·) (ModularForm.coe_mul _ _)

theorem slash_quad (e : Fin s → Pair N) (w : Fin s → ℤ)
    (γ : SL(2, ℤ)) (hc : (γ 1 0 : ZMod N) = 0)
    (u : ZMod N) (hu : (γ 1 1 : ZMod N) * u = 1) :
    ⇑(quad e w) ∣[(2 : ℤ)] (mapGL ℝ γ) = ⇑(quad (dilate e u) w) := by
  change ⇑(quad e w) ∣[(2 : ℤ)] γ = _
  rw [quad_fun, quad_fun, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro t _
  rw [SL_smul_slash]
  apply congrArg ((w t : ℂ) • ·)
  have he (i : ZMod N) : ⇑(series i) ∣[(1 : ℤ)] γ = ⇑(series (i*u)) :=
    slash_series i γ hc u hu
  rw [show (2 : ℤ) = 1 + 1 from rfl, mul_slash_SL2, he, he]
  rfl

variable {e : Fin s → Pair N} {w : Fin s → ℤ} {H : Subgroup (ZMod N)ˣ}

def Invariant (H : Subgroup (ZMod N)ˣ) (e : Fin s → Pair N) (w : Fin s → ℤ) : Prop :=
  ∀ u ∈ H, quad (dilate e u) w = quad e w

theorem invariant_pm {m : ℕ} (hv : validB N m = true)
    (h : ∀ a : ZMod N, m.testBit a.val = true → a = 1 ∨ a = -1) :
    Invariant (maskSub m hv) e w := by
  intro u hu
  rcases h u (mem_maskSub.mp hu) with hu | hu
  · rw [hu, show dilate e 1 = e by funext t; simp [dilate]]
  · rw [hu]
    apply DFunLike.coe_injective
    have he := slash_quad e w (-1) (by simp) (-1) (by simp)
    change ⇑(quad e w) ∣[(2 : ℤ)] (-1 : SL(2, ℤ)) = _ at he
    rw [← he, SL_slash_neg, SlashAction.slash_one]
    norm_num

def cusp (h : quad e w ∈ cuspFormSubmodule _ _) : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  (show ∃ f, CuspForm.toModularFormₗ f = quad e w from h).choose

theorem coe_cusp (h : quad e w ∈ cuspFormSubmodule _ _) : ⇑(cusp h) = ⇑(quad e w) := by
  have he : CuspForm.toModularFormₗ (cusp h) = quad e w :=
    (show ∃ f, CuspForm.toModularFormₗ f = quad e w from h).choose_spec
  rw [← he]
  exact (funext (CuspForm.toModularFormₗ_apply (cusp h))).symm

def form (h : quad e w ∈ cuspFormSubmodule _ _) (hi : Invariant H e w) : Eta.Space H :=
  CuspForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp (cusp h) (by
    rintro _ ⟨γ,hγ,rfl⟩
    obtain ⟨hc,u,hu,hd⟩ := mem_gammaDelta_iff.mp hγ
    rw [coe_cusp, slash_quad _ _ _ (Gamma0_mem.mp hc) (↑u⁻¹)
      (by rw [← hd]; exact Units.mul_inv _), hi u⁻¹ (H.inv_mem hu)])

theorem coe_form (h : quad e w ∈ cuspFormSubmodule _ _) (hi : Invariant H e w) :
    ⇑(form h hi) = ⇑(quad e w) := by
  rw [form, CuspForm.coe_ofSlashInvariant, coe_cusp]

theorem coeff_form (h : quad e w ∈ cuspFormSubmodule _ _) (hi : Invariant H e w) (n : ℕ) :
    Eta.coeff H n (form h hi) = (jet e w n : ℂ) := by
  rw [Eta.coeff_apply, coe_form, quad_coeff]

theorem coeff_diamond (h : quad e w ∈ cuspFormSubmodule _ _) (hi : Invariant H e w) (u : (ZMod N)ˣ) (n : ℕ) :
    Eta.coeff H n (Eta.diamond H u (form h hi)) =
      (jet (dilate e (↑u⁻¹)) w n : ℂ) := by
  obtain ⟨g, rfl⟩ := Gamma0Map_toHomUnits_surjective u
  rw [Eta.coeff_apply]
  have he : ⇑(Eta.diamond H ((Gamma0Map N).toHomUnits g) (form h hi)) =
      ⇑(quad (dilate e (↑((Gamma0Map N).toHomUnits g)⁻¹)) w) := by
    change ⇑(resH (gamma1_le_gammaDelta N H) (diamondH _ _ _ _)) = _
    rw [resH_diamondH, coe_diamondOpCusp 2 _ g rfl]
    change ⇑(form h hi) ∣[(2 : ℤ)] (mapGL ℝ g.val) = _
    rw [coe_form, slash_quad _ _ _ (Gamma0_mem.mp g.property)
      (↑((Gamma0Map N).toHomUnits g)⁻¹) (by
        change (↑((Gamma0Map N).toHomUnits g) : ZMod N) * _ = 1
        exact Units.mul_inv _)]
  rw [he, quad_coeff]

#print axioms coeff_diamond

end
end Paper60.OggPort.Scan.Eisen
