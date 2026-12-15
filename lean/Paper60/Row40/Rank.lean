import Paper60.Row40.RankData

/-! # Fourier rank certificates for the level-40 canonical coordinates -/
namespace Paper60.Row40
open ModularForm UpperHalfPlane
noncomputable section

theorem sections_independent {f : Fin 5 → MF} (hf : HasJets f) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 5) := (jet j (secSample k) : ℂ)
  let Q2 := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G40))
    G40.strictWidthInfty_mem_strictPeriods (2 : ℤ)
  have he (j : Fin 5) (k : Fin 5) : PowerSeries.coeff (secSample k).val (Q2 (f j)) =
      (jet j (secSample k) : ℂ) := hf j _
  have hc (k : Fin 5) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m => PowerSeries.coeff (secSample k).val (Q2 m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using e
  have hi (j : Fin 5) : ∑ k, P j k * (secInv k i : ℂ) =
      if j = i then 4 else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (secCheck j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  have hzero : (∑ k, (∑ j, c j * P j k) * (secInv k i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

theorem products_independent {f : Fin 5 → MF} (hf : HasJets f) :
    LinearIndependent ℂ (fun a : Fin 12 => (f (pairs a).1).mul (f (pairs a).2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 12) := (prodJet (pairs j).1 (pairs j).2 (prodSample k) : ℂ)
  have hc (k : Fin 12) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m => PowerSeries.coeff (prodSample k).val (Q4 m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, coeff_prod hf, map_zero] using e
  have hi (j : Fin 12) : ∑ k, P j k * (prodInv k i : ℂ) =
      if j = i then 16 else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (prodCheck j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  have hzero : (∑ k, (∑ j, c j * P j k) * (prodInv k i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

end
end Paper60.Row40
