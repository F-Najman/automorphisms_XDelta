import CheckPicardCoefficientExtension
import Theorems.Thm_AlgebraicCurve_Divisor_exists_torsion_descent_of_constantFieldExtension

set_option autoImplicit false

/-! Torsion in the complex Fourier Picard group descends along the chosen coefficient embedding. -/

namespace Paper60.OggHecke

open AlgebraicCurve ModularCurve

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (ι : ℚbar →ₐ[ℚ] ℂ)
variable (K : IntermediateField ℚ (LaurentSeries ℚ))

local notation "Fa" => laurentBaseChange ℚbar K
local notation "Fc" => laurentBaseChange ℂ K

private theorem complexFourier_isCurveOver_for_torsion (L : Type) [Field L] [IsAlgClosed L] [Algebra ℚ L]
    (h : ∃ x : laurentBaseChange L K, Transcendental L x ∧ FiniteDimensional
      (IntermediateField.adjoin L ({x} : Set (laurentBaseChange L K))) (laurentBaseChange L K)) :
    IsCurveOver L (laurentBaseChange L K) := by
  obtain ⟨x, hx, hfin⟩ := h
  exact isCurveOver_of_isAlgClosed_of_transcendental x hx

private theorem picardMk_eq_zero_iff_principal {L E : Type} [Field L] [Field E] [Algebra L E]
    (D : Divisor.degZero (K := L) (F := E)) :
    Pic0.mk D = 0 ↔ (D : Divisor L E).IsPrincipal := by
  rw [Pic0.mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, Divisor.mem_principal]

/-- The arithmetic-to-complex conorm is onto the (n)-torsion for each nonzero (n).
The preimage is (n)-torsion for the same (n). -/
theorem complexFourierPicardConorm_surjectiveOn_torsion
    (hK : FourierFieldGenerators K) (n : ℕ) (hn : n ≠ 0)
    (y : Pic0 ℂ Fc) (hy : n • y = 0) :
    ∃ x : Pic0 ℚbar Fa, n • x = 0 ∧ complexFourierPicardConorm ι K hK x = y := by
  let : Algebra ℚbar ℂ := ι.toRingHom.toAlgebra
  let : Algebra ℚbar Fc := ((algebraMap ℂ Fc).comp ι.toRingHom).toAlgebra
  let : Algebra Fa Fc := complexFourierAlgebra ι K
  have : IsScalarTower ℚbar ℂ Fc := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℚbar Fa Fc := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℂ Fc (ι c) = complexFourierEmbedding ι K (algebraMap ℚbar Fa c)
    apply Subtype.ext
    change algebraMap ℂ (LaurentSeries ℂ) (ι c) =
      coeffMap ι.toRingHom (algebraMap ℚbar (LaurentSeries ℚbar) c)
    rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]
    rfl
  have := complexFourier_isCurveOver_for_torsion K ℚbar hK.1
  have := complexFourier_isCurveOver_for_torsion K ℂ hK.2
  obtain ⟨Dc, rfl⟩ := Pic0.mk_surjective y
  have hDc : ((n • Dc : Divisor.degZero (K := ℂ) (F := Fc)) : Divisor ℂ Fc).IsPrincipal := by
    rw [← picardMk_eq_zero_iff_principal, Pic0.mk, QuotientAddGroup.mk_nsmul]
    exact hy
  obtain ⟨g, hg, hgD⟩ := hDc
  have hgD' : ∃ g : Fc, g ≠ 0 ∧ ∀ w : Place ℂ Fc, (n : ℤ) * (Dc : Divisor ℂ Fc) w = w.ord g :=
    ⟨g, hg, fun w ↦ by
      simpa only [AddSubgroupClass.coe_nsmul, Finsupp.smul_apply, nsmul_eq_mul] using hgD w⟩
  obtain ⟨D, f, hf, ⟨g₀, hg₀, hg₀D⟩, hover, hoff⟩ :=
    Divisor.exists_torsion_descent_of_constantFieldExtension ℚbar Fa ℂ Fc hK.1 hK.2
      (adjoin_range_complexFourierEmbedding ι K) n hn (Dc : Divisor ℂ Fc) hgD'
  obtain ⟨E, hE, hE0⟩ := HasPrincipalDivisors.exists_divisor (K := ℂ) f hf
  obtain ⟨P, hP, hP0⟩ := HasPrincipalDivisors.exists_divisor (K := ℚbar) g₀ hg₀
  have hD0 : Divisor.degree D = 0 := by
    have he : n • D = P := by
      ext v
      rw [Finsupp.smul_apply, nsmul_eq_mul, hg₀D, hP]
    have hp : (n : ℤ) * Divisor.degree D = 0 := by
      rw [← hP0, ← he, map_nsmul, nsmul_eq_mul]
    exact (mul_eq_zero.mp hp).resolve_left (Int.natCast_ne_zero.mpr hn)
  let D₀ : Divisor.degZero (K := ℚbar) (F := Fa) := ⟨D, Divisor.mem_degZero.mpr hD0⟩
  let E₀ : Divisor.degZero (K := ℂ) (F := Fc) := ⟨E, Divisor.mem_degZero.mpr hE0⟩
  have hlift : Function.Injective (complexFourierPlaceLift ι K hK) := by
    intro v w h
    apply Place.ext
    rw [← complexFourierPlaceLift_comap ι K hK v, ← complexFourierPlaceLift_comap ι K hK w, h]
  have hsplit : complexFourierDegZeroConorm ι K hK D₀ + E₀ = Dc := by
    apply Subtype.ext
    ext w
    change complexFourierDivisorConorm ι K hK D w + E w = (Dc : Divisor ℂ Fc) w
    by_cases hw : w ∈ Set.range (complexFourierPlaceLift ι K hK)
    · obtain ⟨v, rfl⟩ := hw
      have he := hover v (complexFourierPlaceLift ι K hK v)
        (complexFourierPlaceLift_comap ι K hK v)
      rw [show complexFourierDivisorConorm ι K hK D (complexFourierPlaceLift ι K hK v) = D v from
        Finsupp.mapDomain_apply_of_injective hlift D v, hE]
      exact he.symm
    · have hnot : ∀ v : Place ℚbar Fa,
          w.toValuationSubring.comap (complexFourierEmbedding ι K) ≠ v.toValuationSubring := by
        intro v hv
        exact hw ⟨v, (eq_complexFourierPlaceLift ι K hK hv).symm⟩
      rw [show complexFourierDivisorConorm ι K hK D w = 0 from Finsupp.mapDomain_of_notMem_range D w hw,
        hE, zero_add]
      exact (hoff w hnot).symm
  have hzero : Pic0.mk E₀ = 0 := picardMk_eq_zero_iff_principal E₀ |>.mpr ⟨f, hf, hE⟩
  have hmap : complexFourierPicardConorm ι K hK (Pic0.mk D₀) = Pic0.mk Dc := by
    rw [complexFourierPicardConorm_mk, ← hsplit, Pic0.mk_add, hzero, add_zero]
  refine ⟨Pic0.mk D₀, complexFourierPicardConorm_injective ι K hK ?_, hmap⟩
  rw [map_nsmul, hmap, hy, map_zero]

#print axioms complexFourierPicardConorm_surjectiveOn_torsion

end
end Paper60.OggHecke
