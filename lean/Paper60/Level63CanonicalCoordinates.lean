import Paper60.Level63CanonicalQExpansion

/-! The Fourier jets force independent coordinate forms whose evaluations land in the cone. -/
namespace Paper60.Level63.CanonicalQExpansion
open ModularForm CanonicalGenerators UpperHalfPlane
open scoped Matrix ModularForm BigOperators UpperHalfPlane

private def pivots : Fin 9 → Fin 65 := ![1,2,3,4,5,7,8,10,14]

private theorem at_pivot : ∀ i j : Fin 9, jets i (pivots j) = if i = j then 1 else 0 := by
  decide +kernel

/-- The measured Fourier coefficients pick out each coordinate separately. -/
theorem independent (f : Fin 9 → ModularForm Group63 2)
    (coef : ∀ i (n : Fin 65), PowerSeries.coeff n.val
      (qExpansion Group63.strictWidthInfty (f i)) = (jets i n : ℂ)) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro w h i
  have hp := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := Group63)
  let Q := TauCeti.ModularForm.qExpansionLinearMap hp Group63.strictWidthInfty_mem_strictPeriods (2 : ℤ)
  have he := congrArg (fun m => PowerSeries.coeff (pivots i).val (Q m)) h
  have hf (a : Fin 9) : PowerSeries.coeff (pivots i).val (Q (f a)) =
      (jets a (pivots i) : ℂ) := coef _ _
  simpa [map_sum, map_smul, hf, at_pivot, apply_ite] using he

theorem values_onCone (f : Fin 9 → ModularForm Group63 2)
    (coef : ∀ i (n : Fin 65), PowerSeries.coeff n.val
      (qExpansion Group63.strictWidthInfty (f i)) = (jets i n : ℂ)) (τ : ℍ) :
    onCone (fun i => f i τ) := by
  intro q
  let ev : ModularForm Group63 4 →+ ℂ :=
    (Pi.evalAddMonoidHom (fun _ : ℍ => ℂ) τ).comp (FunLike.coeAddMonoidHom _ _ _)
  have he := congrArg ev (relations_zero f coef q)
  simp only [relation, map_sum, map_zero] at he
  change (∑ i, ∑ j, (quadrics q i j : ℂ) * (f i τ * f j τ)) = 0 at he
  rw [← he]
  unfold quadricValue Matrix.vecMul dotProduct quadric
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Paper60.Level63.CanonicalQExpansion
