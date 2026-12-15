import Paper60.Row45.FormsEuler
import Paper60.Row45.Translation

/-! # The five weight-two sections on Γ_Δ(45) and their first 49 coefficients

In order: `x = f|_{n ≡ 1 mod 3}`, `y = f|_{n ≡ 2 mod 3}`, `z = g = f(3τ)`, `u`, `v`, where
`f = η₁η₃η₅η₁₅`, `u = η₃³η₁₅` and `v = η₃η₁₅³`. The residue projections are genuine cusp forms on
Γ_Δ(45) (`Translation`). Their coefficients 0 through 48 are the supplied `jet`. -/

namespace Paper60.Row45
open TauCeti UpperHalfPlane

noncomputable section

/-- The five sections as cusp forms. -/
def section45 : Fin 5 → CuspForm G45 2 :=
  ![residueCuspForm 1 (etaPiece 0), residueCuspForm 2 (etaPiece 0), etaPiece 1, etaPiece 2,
    etaPiece 3]

/-- The five sections as modular forms. -/
def etaForm (i : Fin 5) : ModularForm G45 2 := section45 i

theorem coe_etaForm (i : Fin 5) : (etaForm i : ℍ → ℂ) = section45 i := rfl

theorem section45_three : section45 3 = denom := rfl

private theorem coeff_etaPiece (k : Fin 4) (n : Fin 49) :
    PowerSeries.coeff n.val (qExpansion 1 (etaPiece k)) = (etaJet k n.val : ℂ) := by
  rw [qExpansion_etaPiece, PowerSeries.coeff_map, etaJet_coeff k n]
  rfl

private theorem residue_iff : ∀ n : Fin 49,
    (((n.val : ZMod 3) = 1 ↔ n.val % 3 = 1) ∧ ((n.val : ZMod 3) = 2 ↔ n.val % 3 = 2)) := by
  decide

theorem qExpansion_etaForm (i : Fin 5) (n : Fin 49) :
    PowerSeries.coeff n.val (qExpansion 1 (etaForm i)) = (jet i n : ℂ) := by
  rw [coe_etaForm]
  obtain ⟨h0, h1, h2, h3, h4⟩ := jet_eq_etaJet n
  fin_cases i
  · change PowerSeries.coeff n.val (qExpansion 1 (residueCuspForm 1 (etaPiece 0))) = _
    rw [residueCuspForm_qExpansion_coeff, coeff_etaPiece]
    simp only [Fin.zero_eta, Fin.isValue] at h0 ⊢
    rw [h0]
    have := (residue_iff n).1
    split_ifs with h h' <;> simp_all
  · change PowerSeries.coeff n.val (qExpansion 1 (residueCuspForm 2 (etaPiece 0))) = _
    rw [residueCuspForm_qExpansion_coeff, coeff_etaPiece]
    simp only [Fin.mk_one, Fin.isValue] at h1 ⊢
    rw [h1]
    have := (residue_iff n).2
    split_ifs with h h' <;> simp_all
  · change PowerSeries.coeff n.val (qExpansion 1 (etaPiece 1)) = _
    rw [coeff_etaPiece]
    exact congrArg _ h2.symm
  · change PowerSeries.coeff n.val (qExpansion 1 (etaPiece 2)) = _
    rw [coeff_etaPiece]
    exact congrArg _ h3.symm
  · change PowerSeries.coeff n.val (qExpansion 1 (etaPiece 3)) = _
    rw [coeff_etaPiece]
    exact congrArg _ h4.symm

end
end Paper60.Row45
