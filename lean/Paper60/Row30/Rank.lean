import Paper60.Row30.RankData

/-! # Fourier rank certificates for the level-30 canonical coordinates -/
namespace Paper60.Row30
open ModularForm UpperHalfPlane
noncomputable section

def lead (i : Fin 5) : Fin 49 := ⟨i.val + 1, by omega⟩

theorem lead_jet : ∀ i j, jet j (lead i) = if j = i then 12 else 0 := by
  decide +kernel

theorem sections_independent {f : Fin 5 → MF} (hf : HasJets f) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let L := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G30))
    G30.strictWidthInfty_mem_strictPeriods (2 : ℤ)
  have he (j : Fin 5) : PowerSeries.coeff (lead i).val (L (f j)) =
      if j = i then 12 else 0 := by
    change PowerSeries.coeff (lead i).val (qExpansion G30.strictWidthInfty (f j)) = _
    rw [hf, lead_jet]
    split <;> norm_num
  have hc := congrArg (fun m => PowerSeries.coeff (lead i).val (L m)) h
  simp [map_sum, map_smul, he] at hc
  exact hc

theorem products_independent {f : Fin 5 → MF} (hf : HasJets f) :
    LinearIndependent ℂ (fun a : Fin 12 => (f (pairs a).1).mul (f (pairs a).2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 12) := (prodJet (pairs j).1 (pairs j).2 (sample k) : ℂ)
  have hc (k : Fin 12) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m => PowerSeries.coeff (sample k).val (Q4 m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, coeff_prod hf, map_zero] using e
  have hi (j : Fin 12) : ∑ k, P j k * (invJet k i : ℂ) =
      if j = i then 432 else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (scaled_inv j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  have hzero : (∑ k, (∑ j, c j * P j k) * (invJet k i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

end
end Paper60.Row30
