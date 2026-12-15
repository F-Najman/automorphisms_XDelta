import Paper60.Row45.FormsJet
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # The three quadratic relations as identities of weight-four forms

`x² + 4yz = u²`, `xy + 2z² = -uv`, `y² + 4xz = 5v²`, in the coordinate order (x, y, z, u, v). -/

namespace Paper60.Row45
open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

/-- The three quadrics. -/
def quadrics {K : Type*} [CommRing K] (x : Fin 5 → K) : Prop :=
  x 0 ^ 2 + 4 * x 1 * x 2 - x 3 ^ 2 = 0 ∧
  x 0 * x 1 + 2 * x 2 ^ 2 + x 3 * x 4 = 0 ∧
  x 1 ^ 2 + 4 * x 0 * x 2 - 5 * x 4 ^ 2 = 0

theorem width_one : G45.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem sturm45 : sturmLength G45 4 = 49 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, NearHurwitzWork.L45.H_index]
  decide

abbrev MF := ModularForm G45 2
abbrev MF4 := ModularForm G45 4

def HasJets (g : Fin 5 → MF) : Prop :=
  ∀ i (n : Fin 49), PowerSeries.coeff n.val
    (qExpansion G45.strictWidthInfty (g i)) = (jet i n : ℂ)

def Q4 := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G45))
    G45.strictWidthInfty_mem_strictPeriods (4 : ℤ)

theorem coeff_prod {f : Fin 5 → MF} (hf : HasJets f) (i j : Fin 5) (n : Fin 49) :
    PowerSeries.coeff n.val (Q4 ((f i).mul (f j))) = (prodJet i j n : ℂ) := by
  change PowerSeries.coeff n.val (qExpansion G45.strictWidthInfty ((f i).mul (f j))) = _
  rw [ModularForm.qExpansion_mul
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G45))
    G45.strictWidthInfty_mem_strictPeriods, PowerSeries.coeff_mul, prodJet]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h₁ : p.1 < 49 := by omega
  have h₂ : p.2 < 49 := by omega
  have e₁ : Fin.ofNat 49 p.1 = ⟨p.1,h₁⟩ := Fin.ext (Nat.mod_eq_of_lt h₁)
  have e₂ : Fin.ofNat 49 p.2 = ⟨p.2,h₂⟩ := Fin.ext (Nat.mod_eq_of_lt h₂)
  rw [e₁, e₂, ← hf i, ← hf j]

theorem rel_mf {f : Fin 5 → MF} (hf : HasJets f) (q : Fin 3) :
    rel (fun i j => (f i).mul (f j)) q = (0 : MF4) := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  change n < sturmLength G45 4 at hn
  rw [sturm45] at hn
  let k : Fin 49 := ⟨n,hn⟩
  change PowerSeries.coeff k.val (Q4 (rel (fun i j => (f i).mul (f j)) q)) =
    PowerSeries.coeff k.val (Q4 0)
  have h := congrArg (Int.cast : ℤ → ℂ) (rel_jet q k)
  fin_cases q <;> simp only [rel, Fin.reduceFinMk, Matrix.cons_val, map_zero, map_sub,
    map_add, coeff_prod hf, Int.cast_add, Int.cast_sub, Int.cast_zero,
    map_nsmul] at h ⊢ <;>
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] at h ⊢ <;> exact h

theorem eval_relations {f : Fin 5 → MF} (hf : HasJets f) (τ : ℍ) :
    quadrics (fun i => f i τ) := by
  let ev : MF4 →+ ℂ :=
    (Pi.evalAddMonoidHom (fun _ : ℍ => ℂ) τ).comp (FunLike.coeAddMonoidHom _ _ _)
  have h (q : Fin 3) := congrArg ev (rel_mf hf q)
  have H (i j : Fin 5) : ev ((f i).mul (f j)) = f i τ * f j τ := rfl
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [rel, Matrix.cons_val, map_add, map_sub, map_zero, H, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat] at h₀ h₁ h₂
  exact ⟨by linear_combination h₀, by linear_combination h₁, by linear_combination h₂⟩

theorem etaForm_jets : HasJets etaForm := by
  intro i n
  rw [width_one]
  exact qExpansion_etaForm i n

/-- **The five sections satisfy the three quadrics on the upper half-plane.** -/
theorem etaForm_quadrics (τ : ℍ) : quadrics (fun i => etaForm i τ) :=
  eval_relations etaForm_jets τ

end
end Paper60.Row45
