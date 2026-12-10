import CheckCyclotomicDiamondTwist
import Theorems.Thm_ModularCurve_exists_algEquiv_xHFunctionFieldBar_slash_fricke_and_galois_smul

/-! The cyclotomic twist of Fourier descent is conjugate to coefficient descent by Fricke. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve Matrix ModularCurve Paper60.OggHecke
open scoped MatrixGroups ModularForm

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "GalQ" => ℚbar ≃ₐ[ℚ] ℚbar

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "F" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ

private theorem levelCyclotomicCharacter_apply_root (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (s : GalQ) (ζ : ℚbar) (hζ : ζ ^ N = 1) :
    s ζ = ζ ^ (levelCyclotomicCharacter N κ s : ZMod N).val := by
  let : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have hroot : IsPrimitiveRoot (κ (levelCyclotomicRoot N)) N :=
    (IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).map_of_injective κ.injective
  obtain ⟨i, _, rfl⟩ := hroot.eq_pow_of_pow_eq_one hζ
  rw [map_pow, (levelCyclotomicCharacter_eq_iff N κ s _).mp rfl, ← pow_mul, ← pow_mul, mul_comm]

/-- Fricke's slash action identifies the coefficient Galois action on the full Fourier
field with its positive cyclotomic diamond twist. -/
theorem exists_fricke_intertwines_cyclotomicDiamondGalois
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (W : GL (Fin 2) ℝ) (hW : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (N : ℝ), 0]) :
    ∃ w : Fa ≃ₐ[ℚbar] Fa,
      (∀ (x : Fa) (k : ℤ)
          (f g : ModularForm (CohCarrier.GammaH N Δ : Subgroup (GL (Fin 2) ℝ)) k),
          coeffMap ι.toRingHom (x : LaurentSeries ℚbar) *
              HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 ⇑g) =
            HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 ⇑f) →
          coeffMap ι.toRingHom (w x : LaurentSeries ℚbar) *
              HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑g ∣[k] W)) =
            HahnSeries.ofPowerSeries ℤ ℂ (UpperHalfPlane.qExpansion 1 (⇑f ∣[k] W))) ∧
      ∀ (s : GalQ) (x : Fa),
        w (arithmeticGalois F s • x) = cyclotomicDiamondGalois N Δ κ s • w x := by
  obtain ⟨w, hw, hconj⟩ := exists_algEquiv_xHFunctionFieldBar_slash_fricke_and_galois_smul N Δ
    (fun d => ⟨diamondAutHBar N Δ d, (heckeDiamondInputsHAll N Δ).isDiamondAutHBar d⟩)
    ι.toRingHom W hW
  refine ⟨w, hw, fun s x => ?_⟩
  let d := levelCyclotomicCharacter N κ s
  let c := (d : ZMod N).val
  have hc : c.Coprime N := (ZMod.isUnit_iff_coprime c N).mp (by
    change IsUnit ((d : ZMod N).val : ZMod N)
    rw [ZMod.natCast_zmod_val]
    exact d.isUnit)
  have hd : ZMod.unitOfCoprime c hc = d := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  rw [hconj s c hc (levelCyclotomicCharacter_apply_root N κ s) x, hd]
  change arithmeticGalois F s • (SemilinearAut.ofAlgAut (arithmeticDiamond N Δ d) • w x) =
    (SemilinearAut.ofAlgAut (arithmeticDiamond N Δ d) * arithmeticGalois F s) • w x
  rw [← mul_smul, (arithmeticGalois_commutes_diamond N Δ s d).eq]

/-- A Fricke intertwiner identifies the two rational fixed fields elementwise. -/
theorem fricke_fixed_iff_cyclotomicDiamond_fixed (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (w : Fa ≃ₐ[ℚbar] Fa)
    (hw : ∀ (s : GalQ) (x : Fa),
      w (arithmeticGalois F s • x) = cyclotomicDiamondGalois N Δ κ s • w x) (x : Fa) :
    (∀ s : GalQ, arithmeticGalois F s • x = x) ↔
      ∀ s : GalQ, cyclotomicDiamondGalois N Δ κ s • w x = w x := by
  constructor
  · intro h s
    rw [← hw, h s]
  · intro h s
    exact w.injective ((hw s x).trans (h s))

private theorem laurentBaseChange_rat (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    laurentBaseChange ℚ F₀ = F₀ := by
  have h (z : LaurentSeries ℚ) : coeffEmb ℚ z = z := by
    change coeffMap (algebraMap ℚ ℚ) z = z
    rw [show algebraMap ℚ ℚ = RingHom.id ℚ from RingHom.ext_rat _ _, coeffMap_id]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨z, hz, rfl⟩
    simpa only [h] using hz
  · intro z hz
    simpa only [h] using coeffEmb_mem_laurentBaseChange ℚ hz

open P2MW.S_ModularCurve_exists_algEquiv_laurentBaseChange_coeffMap_eq_of_arithmeticGalois_comm.W0A in
/-- The rational field fixed by the twisted action is exactly the Fricke image of the
coefficient-embedded rational Fourier field. -/
theorem cyclotomicDiamond_fixed_iff_mem_fricke_rational_range
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (w : Fa ≃ₐ[ℚbar] Fa)
    (hw : ∀ (s : GalQ) (x : Fa),
      w (arithmeticGalois F s • x) = cyclotomicDiamondGalois N Δ κ s • w x) (y : Fa) :
    (∀ s : GalQ, cyclotomicDiamondGalois N Δ κ s • y = y) ↔
      ∃ (x : Fa) (f : F), w x = y ∧ (x : LaurentSeries ℚbar) = coeffEmb ℚbar (f : LaurentSeries ℚ) := by
  obtain ⟨x, rfl⟩ := w.surjective y
  rw [← fricke_fixed_iff_cyclotomicDiamond_fixed N Δ κ w hw]
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := exists_eq_emb_of_forall_smul_eq F (algebraMap ℚ ℚbar) x
      (fun s _ => hx s)
    have hmem : (f : LaurentSeries ℚ) ∈ F := (le_of_eq (laurentBaseChange_rat F)) f.2
    exact ⟨x, ⟨f, hmem⟩, rfl, congrArg Subtype.val hf.symm⟩
  · rintro ⟨z, f, hz, hf⟩ s
    have he : emb F (algebraMap ℚ ℚbar) ⟨f, (le_of_eq (laurentBaseChange_rat F).symm) f.2⟩ = x :=
      (Subtype.ext hf.symm).trans (w.injective hz)
    rw [← he]
    exact arithmeticGalois_smul_emb F (algebraMap ℚ ℚbar) s s.commutes _

#print axioms exists_fricke_intertwines_cyclotomicDiamondGalois
#print axioms fricke_fixed_iff_cyclotomicDiamond_fixed
#print axioms cyclotomicDiamond_fixed_iff_mem_fricke_rational_range

end
end Paper60.OggPort
