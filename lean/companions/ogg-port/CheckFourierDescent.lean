import Definitions.Def_ModularCurve_GeometricBaseChange
import CheckHeckeCoefficientExtension

/-!
# Descent of individual elements of the complex Fourier field

Write a function as a quotient of two finite complex linear combinations of
rational Laurent series. Project both combinations by the same linear
functional over the algebraic closure of ℚ, chosen to keep the denominator
nonzero. Multiplying by the function commutes with the projection because its
coefficients lie in the smaller field.
-/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke
open scoped TensorProduct

local notation "ℚbar" => AlgebraicClosure ℚ

variable (ι : ℚbar →ₐ[ℚ] ℂ) (F : IntermediateField ℚ (LaurentSeries ℚ))

private theorem exists_projection {c : ℂ} (hc : c ≠ 0) :
    ∃ π : ℂ →+ ℚbar, (∀ a b, π (ι a * b) = a * π b) ∧ π c ≠ 0 := by
  let : Algebra ℚbar ℂ := ι.toRingHom.toAlgebra
  let B := Module.Free.chooseBasis ℚbar ℂ
  obtain ⟨j, hj⟩ := not_forall.mp (mt B.forall_coord_eq_zero_iff.mp hc)
  refine ⟨(B.coord j).toAddMonoidHom, fun a b => ?_, hj⟩
  exact (B.coord j).map_smul a b

private theorem project_tensor (π : ℂ →+ ℚbar) (hπ : ∀ a b, π (ι a * b) = a * π b)
    (x : ℂ ⊗[ℚ] ↥F) :
    ∃ y : laurentBaseChange ℚbar F, ∀ n : ℤ,
      (y : LaurentSeries ℚbar).coeff n = π ((baseChangeHom ℂ F x).coeff n) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u + v, fun n => ?_⟩
    change ((u : LaurentSeries ℚbar) + v).coeff n = _
    rw [map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, map_add, hu, hv]
  | tmul c x =>
    refine ⟨⟨algebraMap ℚbar (LaurentSeries ℚbar) (π c) * coeffEmb ℚbar x,
      mul_mem ((laurentBaseChange ℚbar F).algebraMap_mem _) (coeffEmb_mem_laurentBaseChange _ x.2)⟩,
      fun n => ?_⟩
    change (algebraMap ℚbar (LaurentSeries ℚbar) (π c) * coeffEmb ℚbar x).coeff n = _
    simp only [baseChangeHom_tmul, algebraMap_laurentSeries_eq_single,
      HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, coeffEmb_coeff]
    rw [mul_comm c, ← ι.commutes, hπ, mul_comm]

private theorem project_mul {f : LaurentSeries ℂ}
    (hf : ∀ i : ℤ, f.coeff i ∈ Set.range ι)
    (π : ℂ →+ ℚbar) (hπ : ∀ a b, π (ι a * b) = a * π b)
    {x y : LaurentSeries ℂ} (hy : ∀ n : ℤ, y.coeff n = ι (π (x.coeff n))) (n : ℤ) :
    (f * y).coeff n = ι (π ((f * x).coeff n)) := by
  have hs : y.support ⊆ x.support := by
    intro i hi
    rw [HahnSeries.mem_support] at hi ⊢
    intro he
    exact hi (by rw [hy, he, map_zero, map_zero])
  rw [HahnSeries.coeff_mul_right' x.isPWO_support hs, HahnSeries.coeff_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  obtain ⟨a, ha⟩ := hf ij.1
  rw [hy, ← ha, hπ, map_mul]

/-- A complex Fourier function whose Laurent coefficients are in the image
of the given algebraic closure descends along that same embedding. -/
theorem exists_preimage_complexFourierEmbedding (f : laurentBaseChange ℂ F)
    (hf : ∀ i : ℤ, (f : LaurentSeries ℂ).coeff i ∈ Set.range ι) :
    ∃ g : laurentBaseChange ℚbar F, complexFourierEmbedding ι F g = f := by
  have hle : Algebra.adjoin ℂ (⇑(coeffEmb ℂ) '' (F : Set (LaurentSeries ℚ))) ≤
      (baseChangeHom ℂ F).range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] (⟨x, hx⟩ : F), baseChangeHom_one_tmul ℂ F ⟨x, hx⟩⟩
  obtain ⟨a, ha, b, hb, he⟩ := IntermediateField.mem_adjoin_iff_div.mp f.2
  obtain ⟨u, rfl⟩ := hle ha
  obtain ⟨v, rfl⟩ := hle hb
  change (f : LaurentSeries ℂ) = baseChangeHom ℂ F u / baseChangeHom ℂ F v at he
  by_cases hv : baseChangeHom ℂ F v = 0
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact Subtype.ext (by rw [he, hv, div_zero]; rfl)
  have hc : ∃ i : ℤ, (baseChangeHom ℂ F v).coeff i ≠ 0 := by
    by_contra! h
    exact hv (HahnSeries.ext (funext fun i => h i))
  obtain ⟨i, hi⟩ := hc
  obtain ⟨π, hπ, hne⟩ := exists_projection ι hi
  obtain ⟨x, hx⟩ := project_tensor ι F π hπ u
  obtain ⟨y, hy⟩ := project_tensor ι F π hπ v
  have hy0 : complexFourierEmbedding ι F y ≠ 0 := by
    refine (map_ne_zero_iff _ (complexFourierEmbedding ι F).injective).mpr ?_
    intro h
    apply hne
    rw [← hy, h]
    rfl
  refine ⟨x / y, ?_⟩
  rw [map_div₀, div_eq_iff hy0]
  apply Subtype.ext
  change coeffMap ι.toRingHom x = (f : LaurentSeries ℂ) * coeffMap ι.toRingHom y
  refine HahnSeries.ext (funext fun n => ?_)
  rw [project_mul ι hf π hπ (x := baseChangeHom ℂ F v)
    (fun j => by rw [coeffMap_coeff, hy]; rfl), (eq_div_iff hv).mp he,
    coeffMap_coeff, hx]
  rfl

#print axioms exists_preimage_complexFourierEmbedding

end Paper60.OggPort
