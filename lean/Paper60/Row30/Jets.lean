import Paper60.Row30.JetData
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # The three quadratic relations as analytic identities -/

namespace Paper60.Row30
open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm UpperHalfPlane
open SectionEight.ThirtyCovers
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

theorem width_one : G30.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem sturm30 : sturmLength G30 4 = 49 := by
  have hi : (Gamma0 30).index = 72 := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by decide, Gamma0_index_mul_of_coprime (by decide),
      Gamma0_index_mul_of_coprime (by decide : Nat.Coprime 3 5),
      Gamma0_prime_index 2 (by decide), Gamma0_prime_index 3 (by decide),
      Gamma0_prime_index 5 (by decide)]
  unfold G30
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, gammaDelta,
    Subgroup.index_map_subtype, D.index_comap_of_surjective
      (show Function.Surjective (gamma0UnitMap 30) from Gamma0Map_toHomUnits_surjective (N := 30)),
    index_D, hi]
  decide

abbrev MF := ModularForm G30 2
abbrev MF4 := ModularForm G30 4
def echelon (f : Fin 5 → MF) (i : Fin 5) : MF :=
  ∑ j, (changeMatrix i j : ℂ) • f j

theorem echelon_eval (f : Fin 5 → MF) (i : Fin 5) (τ : ℍ) :
    echelon f i τ = change (fun j => f j τ) i := by
  let ev : MF →ₗ[ℂ] ℂ :=
    { toFun m := m τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change ev (echelon f i) = _
  rw [echelon, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

def HasJets (g : Fin 5 → MF) : Prop :=
  ∀ i (n : Fin 49), PowerSeries.coeff n.val
    (qExpansion G30.strictWidthInfty (g i)) = (jet i n : ℂ)

theorem echelon_coeff (f : Fin 5 → MF)
    (hf : ∀ i, qExpansion 1 (f i) = (formSeries i).map (Int.castRingHom ℂ)) :
    HasJets (echelon f) := by
  intro i n
  let L := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G30))
    G30.strictWidthInfty_mem_strictPeriods (2 : ℤ)
  have hc k : PowerSeries.coeff n.val (L (f k)) = (inputJet k n : ℂ) := by
    change PowerSeries.coeff n.val (qExpansion G30.strictWidthInfty (f k)) = _
    rw [width_one, hf, PowerSeries.coeff_map, inputJet_coeff]
    simp
  change PowerSeries.coeff n.val (L (echelon f i)) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (jet_change i n)
  push_cast at he
  simpa only [echelon, map_sum, map_smul, hc, smul_eq_mul] using he

def prodJet (i j : Fin 5) (n : Fin 49) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.val,
    jet i (Fin.ofNat 49 p.1) * jet j (Fin.ofNat 49 p.2)

def Q4 := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G30))
    G30.strictWidthInfty_mem_strictPeriods (4 : ℤ)

theorem coeff_prod {f : Fin 5 → MF} (hf : HasJets f) (i j : Fin 5) (n : Fin 49) :
    PowerSeries.coeff n.val (Q4 ((f i).mul (f j))) = (prodJet i j n : ℂ) := by
  change PowerSeries.coeff n.val (qExpansion G30.strictWidthInfty ((f i).mul (f j))) = _
  rw [ModularForm.qExpansion_mul
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G30))
    G30.strictWidthInfty_mem_strictPeriods, PowerSeries.coeff_mul, prodJet]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h₁ : p.1 < 49 := by omega
  have h₂ : p.2 < 49 := by omega
  have e₁ : Fin.ofNat 49 p.1 = ⟨p.1,h₁⟩ := Fin.ext (Nat.mod_eq_of_lt h₁)
  have e₂ : Fin.ofNat 49 p.2 = ⟨p.2,h₂⟩ := Fin.ext (Nat.mod_eq_of_lt h₂)
  rw [e₁, e₂, ← hf i, ← hf j]

def rel {A : Type*} [AddCommGroup A] (p : Fin 5 → Fin 5 → A) : Fin 3 → A :=
  ![p 0 2 - p 1 1 + p 1 4 + p 2 3 - p 2 4 + p 3 3 - (p 3 4 + p 3 4),
    p 0 3 - p 1 2 + p 2 4 - p 3 3 - p 4 4,
    p 0 4 - p 1 3 + p 2 3 + p 3 3 - (p 3 4 + p 3 4) - p 4 4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem rel_jet : ∀ q (n : Fin 49), rel (fun i j => prodJet i j n) q = 0 := by
  decide +kernel

theorem rel_mf {f : Fin 5 → MF} (hf : HasJets f) (q : Fin 3) :
    rel (fun i j => (f i).mul (f j)) q = (0 : MF4) := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  change n < sturmLength G30 4 at hn
  rw [sturm30] at hn
  let k : Fin 49 := ⟨n,hn⟩
  change PowerSeries.coeff k.val (Q4 (rel (fun i j => (f i).mul (f j)) q)) = PowerSeries.coeff k.val (Q4 0)
  have h := congrArg (Int.cast : ℤ → ℂ) (rel_jet q k)
  fin_cases q <;> simp only [rel, Fin.reduceFinMk, Matrix.cons_val, map_zero, map_sub,
    map_add, coeff_prod hf, Int.cast_add, Int.cast_sub, Int.cast_zero] at h ⊢ <;> exact h

theorem eval_relations (f : Fin 5 → MF)
    (hf : ∀ i, qExpansion 1 (f i) = (formSeries i).map (Int.castRingHom ℂ)) (τ : ℍ) :
    quadrics (change (fun i => f i τ)) := by
  let ev : MF4 →+ ℂ :=
    (Pi.evalAddMonoidHom (fun _ : ℍ => ℂ) τ).comp (FunLike.coeAddMonoidHom _ _ _)
  have h (q : Fin 3) := congrArg ev (rel_mf (echelon_coeff f hf) q)
  have H (i j : Fin 5) : ev ((echelon f i).mul (echelon f j)) =
      change (fun i => f i τ) i * change (fun i => f i τ) j := by
    rw [← echelon_eval, ← echelon_eval]
    rfl
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [rel, Matrix.cons_val, map_add, map_sub, map_zero, H] at h₀ h₁ h₂
  unfold quadrics
  simp only [sq, two_mul]
  exact ⟨by linear_combination h₀, h₁, by linear_combination h₂⟩

end
end Paper60.Row30
