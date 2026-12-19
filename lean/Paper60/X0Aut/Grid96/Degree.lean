import Paper60.X0Aut.Grid96.Model
import Paper60.X13ModelWork.SexticExtension.Result

/-! The two projections have degree at least four. Multiplying the nine
sections by a coordinate adds three independent sections. -/
namespace Paper60.X0Aut.Grid96
open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped IntermediateField
noncomputable section

local instance : CompactSpace XX :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType XX :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem g9 : genus ℂ K = 9 := L96.k_genus

private theorem transc {i : Fin 9} (hi : i ≠ 0) : Transcendental ℂ (r i / r 0) := by
  apply X13ModelWork.SexticExtension.transcendental_of_notMem_range
  rintro ⟨c, hc⟩
  have he : c • r 0 = r i := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ h0]
  have hl := r_independent.comp ![i,0] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hi hab).elim | exact (hi hab.symm).elim)
  exact (linearIndependent_fin2.mp hl).2 c he

theorem tx : Transcendental ℂ x := transc (i := 3) (by decide)
theorem ty : Transcendental ℂ y := transc (i := 1) (by decide)

private theorem lower (z : K) (hz : Transcendental ℂ z)
    (j : Fin 9) (he : r j = r 0 * z) (u : Fin 12 → Fin 24)
    (hu : Function.Injective u) (hp : ∀ i, (pairs (u i)).2 = 0 ∨ (pairs (u i)).2 = j) :
    4 ≤ Module.finrank ℂ⟮z⟯ K := by
  let hf : IsFunctionField ℂ K := MeromorphicFunction.isFunctionField
  let : FiniteDimensional ℂ⟮z⟯ K := hf.finiteDimensional_adjoin hz
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  let v := Units.mk0 z hz0
  let P := Divisor.poles hf v
  have hd : Divisor.degree P = (Module.finrank ℂ⟮z⟯ K : ℤ) := Divisor.degree_poles hf v hz
  let D := poles + P
  let f (i : Fin 12) := r (pairs (u i)).1 * (r (pairs (u i)).2 / r 0)
  have hm (i : Fin 12) : f i ∈ riemannRochSpace D := by
    refine mul_mem_riemannRochSpace_add (r_mem _) ?_
    rcases hp i with h|h
    · rw [h, div_self h0]
      exact one_mem_riemannRochSpace_iff.mpr (Divisor.poles_nonneg hf v)
    · rw [h, he, mul_div_cancel_left₀ _ h0]
      exact mem_riemannRochSpace_poles hf v
  have hl : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp (LinearMap.mulRight ℂ (r 0))
    have e : LinearMap.mulRight ℂ (r 0) ∘ f =
        (fun a : Fin 24 => r (pairs a).1 * r (pairs a).2) ∘ u := by
      funext i
      simp only [Function.comp_apply, LinearMap.mulRight_apply, f, mul_assoc, div_mul_cancel₀ _ h0]
    rw [e]
    exact products_r_independent.comp u hu
  have hl' : LinearIndependent ℂ (fun i => (⟨f i, hm i⟩ : riemannRochSpace D)) :=
    LinearIndependent.of_comp (riemannRochSpace D).subtype hl
  have := finiteDimensional_riemannRochSpace hf D
  have hlo : 12 ≤ D.dim := by simpa [Divisor.dim_def] using hl'.fintype_card_le_finrank
  have hpos := Module.finrank_pos (R := ℂ⟮z⟯) (M := K)
  have deg : Divisor.degree D = 16 + (Module.finrank ℂ⟮z⟯ K : ℤ) := by
    rw [Divisor.degree_add, poles_degree, hd]
  have hr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hf isIntegrallyClosedIn_of_isAlgClosed (D := D) (by rw [g9,deg]; omega)
  rw [deg, g9] at hr
  omega

theorem degree_x : 4 ≤ Module.finrank ℂ⟮x⟯ K :=
  lower x tx 3 r3 ![0,1,2,5,6,7,10,11,12,15,16,17] (by
    unfold Function.Injective; decide +kernel) (by decide +kernel)

theorem degree_y : 4 ≤ Module.finrank ℂ⟮y⟯ K :=
  lower y ty 1 r1 ![0,1,2,5,6,7,10,11,12,3,8,13] (by
    unfold Function.Injective; decide +kernel) (by decide +kernel)

end
end Paper60.X0Aut.Grid96
