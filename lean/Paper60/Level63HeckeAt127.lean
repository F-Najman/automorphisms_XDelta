import Paper60.Level63CuspCanonicalDivisor
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! The genuine Hecke endomorphism at 127 on the exceptional level-63 cusp forms. -/

namespace Paper60.Level63.HeckeAt127

open CanonicalQExpansion CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

abbrev S := CuspForm Group63 2
private abbrev G1 := (Gamma1 63).map (mapGL ℝ)
private abbrev S1 := CuspForm G1 2

private theorem g1_le : G1 ≤ Group63 := Subgroup.map_mono (gamma1_le_gammaDelta 63 delta63)

private def restrictGammaOne : S →ₗ[ℂ] S1 where
  toFun := CuspForm.restrict g1_le
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictGammaOne_injective : Function.Injective restrictGammaOne :=
  CuspForm.restrict_injective g1_le

private theorem fixed_diamond_iff_mem_range (f : S1) :
    (∀ d ∈ delta63, diamondOpCusp 2 d f = f) ↔ f ∈ restrictGammaOne.range := by
  constructor
  · intro h
    let g : S := {
      toFun := f
      holo' := f.holo'
      slash_action_eq' := fun u hu ↦ by
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp ha
        have he := congrArg (fun z : S1 ↦ (z : ℍ → ℂ)) (h _ hb)
        change ⇑(diamondOpCusp 2 ((Gamma0Map 63).toHomUnits b) f) = ⇑f at he
        rw [coe_diamondOpCusp 2 _ b rfl] at he
        exact he
      zero_at_cusps' := fun {c} hc ↦ f.zero_at_cusps'
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G1).mpr
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Group63).mp hc)) }
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩ d hd
    obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d
    have hmem : (b : SL(2, ℤ)) ∈ gammaDelta 63 delta63 :=
      Subgroup.mem_map.mpr ⟨b, show (Gamma0Map 63).toHomUnits b ∈ delta63 from hb ▸ hd, rfl⟩
    have he := g.slash_action_eq' (mapGL ℝ (b : SL(2, ℤ))) (Subgroup.mem_map_of_mem _ hmem)
    apply DFunLike.coe_injective
    rw [coe_diamondOpCusp 2 d b hb]
    exact he

private def T1 : Module.End ℂ S1 := heckeTCuspNat 2 127

private theorem t_mem_range (f : S1) (hm : f ∈ restrictGammaOne.range) :
    T1 f ∈ restrictGammaOne.range := by
  apply (fixed_diamond_iff_mem_range _).mp
  intro d hd
  have hf := (fixed_diamond_iff_mem_range _).mpr hm d hd
  have hc := LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 127 d).eq f
  change T1 (diamondOpCusp 2 d f) = diamondOpCusp 2 d (T1 f) at hc
  rw [hf] at hc
  exact hc.symm

private def r : S ≃ₗ[ℂ] restrictGammaOne.range :=
  LinearEquiv.ofInjective restrictGammaOne restrictGammaOne_injective

/-- The prime Hecke operator on the actual weight-two cusp forms for the character kernel. -/
def T : Module.End ℂ S :=
  r.symm.toLinearMap.comp ((T1.restrict t_mem_range).comp r.toLinearMap)

private theorem restrict_T (f : S) : restrictGammaOne (T f) = T1 (restrictGammaOne f) :=
  congrArg Subtype.val (r.apply_symm_apply ((T1.restrict t_mem_range) (r f)))

private theorem levelDiamond_eq_id (f : S1) : diamondOpCuspNat 2 127 f = f := by
  have hc : Nat.Coprime 127 63 := by decide
  have hunit : ZMod.unitOfCoprime 127 hc = (1 : (ZMod 63)ˣ) := by
    apply Units.ext
    change (127 : ZMod 63) = 1
    decide
  rw [diamondOpCuspNat_of_coprime 2 hc, hunit, diamondOpCusp_one, LinearMap.id_apply]

/-- Since 127 is 1 modulo 63, the diamond correction at 127 is the identity. -/
theorem coeff_T_full (f : S) (m : ℕ) :
    (qExpansion 1 (T f : ℍ → ℂ)).coeff m = (qExpansion 1 (f : ℍ → ℂ)).coeff (127 * m) +
      if 127 ∣ m then (127 : ℂ) * (qExpansion 1 (f : ℍ → ℂ)).coeff (m / 127) else 0 := by
  change (qExpansion 1 (restrictGammaOne (T f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (restrictGammaOne f : ℍ → ℂ)).coeff (127 * m) +
      if 127 ∣ m then (127 : ℂ) * (qExpansion 1 (restrictGammaOne f : ℍ → ℂ)).coeff (m / 127) else 0
  rw [restrict_T]
  have hp : Nat.Prime 127 := by norm_num
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (restrictGammaOne f) m
  rw [levelDiamond_eq_id] at he
  norm_num [T1, heckeTCuspNat] at he ⊢
  exact he

/-- Below index 127 the action is read by taking the coefficients at 127 times the index. -/
theorem coeff_T (f : S) {m : ℕ} (hm : 0 < m) (hm' : m < 127) :
    (qExpansion 1 (T f : ℍ → ℂ)).coeff m = (qExpansion 1 (f : ℍ → ℂ)).coeff (127 * m) := by
  have hndvd : ¬ 127 ∣ m := fun h ↦ (not_le_of_gt hm') (Nat.le_of_dvd hm h)
  simpa [hndvd] using coeff_T_full f m

end
end Paper60.Level63.HeckeAt127
