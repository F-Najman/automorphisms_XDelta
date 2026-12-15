import Paper60.Hecke127Diamond.Pullback
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # Hecke compatibility of the pullback from Γ₀(63)

`T0` is the Hecke operator at 127 on S₂(Γ₀(63)). It is defined exactly as `T` is on the
exceptional curve: Tau Ceti's `heckeTCuspNat 2 127` on S₂(Γ₁(63)) preserves the forms fixed
by all diamond operators, and those are the restrictions of forms on Γ₀(63).

The pullback intertwines `T0` with `T`, by comparing Fourier coefficients at the nine pivots.
Hence `T0` corresponds to the restriction of `T` to the `+1` eigenspace of the diamond, and
its characteristic polynomial is X³(X − 8)². -/

namespace Paper60.Level63.Hecke127Diamond

open HeckeAt127 CanonicalQExpansion CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
  Polynomial Module
open TauCeti HeckeRing.GL2
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

private abbrev G1 := (Gamma1 63).map (mapGL ℝ)
private abbrev S1 := CuspForm G1 2

private theorem g1_le : G1 ≤ GroupZero := Subgroup.map_mono (Gamma1_le_Gamma0 63)

private def restrictGammaOne : S0 →ₗ[ℂ] S1 where
  toFun := CuspForm.restrict g1_le
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictGammaOne_injective : Function.Injective restrictGammaOne :=
  CuspForm.restrict_injective g1_le

private theorem fixed_diamond_iff_mem_range (f : S1) :
    (∀ d : (ZMod 63)ˣ, diamondOpCusp 2 d f = f) ↔ f ∈ restrictGammaOne.range := by
  constructor
  · intro h
    let g : S0 := {
      toFun := f
      holo' := f.holo'
      slash_action_eq' := fun u hu ↦ by
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hu
        have he := congrArg (fun z : S1 ↦ (z : ℍ → ℂ)) (h ((Gamma0Map 63).toHomUnits ⟨a, ha⟩))
        change ⇑(diamondOpCusp 2 ((Gamma0Map 63).toHomUnits ⟨a, ha⟩) f) = ⇑f at he
        rw [coe_diamondOpCusp 2 _ ⟨a, ha⟩ rfl] at he
        exact he
      zero_at_cusps' := fun {c} hc ↦ f.zero_at_cusps'
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G1).mpr
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z GroupZero).mp hc)) }
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩ d
    obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d
    have he := SlashInvariantFormClass.slash_action_eq g (mapGL ℝ (b : SL(2, ℤ)))
      (Subgroup.mem_map_of_mem _ b.2)
    apply DFunLike.coe_injective
    rw [coe_diamondOpCusp 2 d b hb]
    exact he

private def T1 : Module.End ℂ S1 := heckeTCuspNat 2 127

private theorem t_mem_range (f : S1) (hm : f ∈ restrictGammaOne.range) :
    T1 f ∈ restrictGammaOne.range := by
  apply (fixed_diamond_iff_mem_range _).mp
  intro d
  have hf := (fixed_diamond_iff_mem_range _).mpr hm d
  have hc := LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 127 d).eq f
  change T1 (diamondOpCusp 2 d f) = diamondOpCusp 2 d (T1 f) at hc
  rw [hf] at hc
  exact hc.symm

private def r : S0 ≃ₗ[ℂ] restrictGammaOne.range :=
  LinearEquiv.ofInjective restrictGammaOne restrictGammaOne_injective

/-- The Hecke operator at 127 on the weight-two cusp forms for Γ₀(63). -/
def T0 : Module.End ℂ S0 :=
  r.symm.toLinearMap.comp ((T1.restrict t_mem_range).comp r.toLinearMap)

private theorem restrict_T0 (f : S0) : restrictGammaOne (T0 f) = T1 (restrictGammaOne f) :=
  congrArg Subtype.val (r.apply_symm_apply ((T1.restrict t_mem_range) (r f)))

private theorem levelDiamond_eq_id (f : S1) : diamondOpCuspNat 2 127 f = f := by
  have hc : Nat.Coprime 127 63 := by decide
  have hunit : ZMod.unitOfCoprime 127 hc = (1 : (ZMod 63)ˣ) := by
    apply Units.ext
    change (127 : ZMod 63) = 1
    decide
  rw [diamondOpCuspNat_of_coprime 2 hc, hunit, diamondOpCusp_one, LinearMap.id_apply]

/-- The Fourier coefficients of `T0 f`. -/
theorem coeff_T0_full (f : S0) (m : ℕ) :
    (qExpansion 1 (T0 f : ℍ → ℂ)).coeff m = (qExpansion 1 (f : ℍ → ℂ)).coeff (127 * m) +
      if 127 ∣ m then (127 : ℂ) * (qExpansion 1 (f : ℍ → ℂ)).coeff (m / 127) else 0 := by
  change (qExpansion 1 (restrictGammaOne (T0 f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (restrictGammaOne f : ℍ → ℂ)).coeff (127 * m) +
      if 127 ∣ m then (127 : ℂ) * (qExpansion 1 (restrictGammaOne f : ℍ → ℂ)).coeff (m / 127)
      else 0
  rw [restrict_T0]
  have hp : Nat.Prime 127 := by norm_num
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (restrictGammaOne f) m
  rw [levelDiamond_eq_id] at he
  norm_num [T1, heckeTCuspNat] at he ⊢
  exact he

theorem coeff_T0 (f : S0) {m : ℕ} (hm : 0 < m) (hm' : m < 127) :
    (qExpansion 1 (T0 f : ℍ → ℂ)).coeff m = (qExpansion 1 (f : ℍ → ℂ)).coeff (127 * m) := by
  have hndvd : ¬ 127 ∣ m := fun h ↦ (not_le_of_gt hm') (Nat.le_of_dvd hm h)
  simpa [hndvd] using coeff_T0_full f m

/-- **Hecke compatibility.** The pullback from Γ₀(63) intertwines the two Hecke operators at
127. -/
theorem pullback_T0 (f : S0) : pullback (T0 f) = T (pullback f) := by
  have hm : ∀ i : Fin 9, 0 < (pivot i).val ∧ (pivot i).val < 127 := by decide +kernel
  apply cuspBasis.repr.injective
  ext i
  rw [repr_eq_pivot, repr_eq_pivot, coe_pullback, coeff_T0 _ (hm i).1 (hm i).2,
    coeff_T _ (hm i).1 (hm i).2, coe_pullback]

/-- Under the identification of S₂(Γ₀(63)) with the `+1` eigenspace, `T0` is the restriction
of `T`. -/
theorem pullbackEquiv_T0 (f : S0) : pullbackEquiv (T0 f) = Tplus (pullbackEquiv f) := by
  apply Subtype.ext
  rw [coe_pullbackEquiv, pullback_T0, Tplus, LinearMap.coe_restrict_apply, coe_pullbackEquiv]

/-- A basis of S₂(Γ₀(63)) of Hecke eigenforms, pulled back from the `+1` eigenspace. -/
def basis0 : Module.Basis (Fin 5) ℂ S0 := plusBasis.map pullbackEquiv.symm

theorem pullback_basis0 (i : Fin 5) : pullback (basis0 i) = eigenBasis (plusIdx i) := by
  rw [← coe_pullbackEquiv, basis0, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    coe_plusBasis]

theorem toMatrix_T0 : LinearMap.toMatrix basis0 basis0 T0 =
    Matrix.diagonal (fun i ↦ (heckeEigenvalue (plusIdx i) : ℂ)) := by
  have h (j : Fin 5) : T0 (basis0 j) = (heckeEigenvalue (plusIdx j) : ℂ) • basis0 j := by
    apply pullback_injective
    rw [pullback_T0, map_smul, pullback_basis0, T_eigenBasis]
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- The Hecke operator at 127 on S₂(Γ₀(63)) has characteristic polynomial X³(X − 8)². -/
theorem charpoly_T0 : T0.charpoly = X ^ 3 * (X - 8) ^ 2 := by
  have hv : ∀ i : Fin 5, heckeEigenvalue (plusIdx i) = ![0, 0, 0, 8, 8] i := by decide
  rw [← LinearMap.charpoly_toMatrix T0 basis0, toMatrix_T0, Matrix.charpoly_diagonal]
  simp only [hv, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [map_ofNat C]
  ring

end
end Paper60.Level63.Hecke127Diamond
