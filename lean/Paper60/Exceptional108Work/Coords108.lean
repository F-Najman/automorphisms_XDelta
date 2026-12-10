import Paper60.Exceptional108Work.EtaJets108
import Paper60.Exceptional108Work.Quadrics
import Paper60.Congruence
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Harrison's coordinates on the actual curve `X₀(108)`

The ten weight-two cusp forms `coordinate i` are explicit rational combinations of the eta
quotients `etaForm j`.  Their Fourier coefficients through `q⁷²` are those of Harrison's
basis `e₁, e₂, e₄, e₃, e₅, …, e₁₀` (printed `e₃, e₄` swapped).  Through the weight-four
Sturm bound (`73` for index `216`), all 28 quadrics of `Quadrics.lean` vanish on them,
pointwise on `ℍ`.
-/

namespace Paper60.Exceptional108

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

/-- The coordinates as cusp forms: `2 xᵢ = ∑ⱼ coordNumerator i j · ηⱼ`. -/
def coordinate (i : Fin 10) : CuspForm G108 2 :=
  (2 : ℂ)⁻¹ • ∑ j, (coordNumerator i j : ℂ) • etaForm j

theorem width_one : G108.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

private theorem coordNumerator_jets :
    ∀ (i : Fin 10) (n : Fin 73), ∑ j, coordNumerator i j * etaJets j n = 2 * coordJets i n := by
  decide +kernel

theorem coordinate_coeff (i : Fin 10) (n : Fin 73) :
    PowerSeries.coeff n.val (qExpansion G108.strictWidthInfty (coordinate i : ℍ → ℂ)) =
      (coordJets i n : ℂ) := by
  let L := (TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G108))
    G108.strictWidthInfty_mem_strictPeriods (2 : ℤ)).comp CuspForm.toModularFormₗ
  have hc k : PowerSeries.coeff n.val (L (etaForm k)) = (etaJets k n : ℂ) := by
    change PowerSeries.coeff n.val (qExpansion G108.strictWidthInfty (etaForm k : ℍ → ℂ)) = _
    rw [width_one]
    exact etaForm_coeff_table k n
  change PowerSeries.coeff n.val (L (coordinate i)) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (coordNumerator_jets i n)
  push_cast at he
  simp only [coordinate, map_smul, map_sum, smul_eq_mul, map_sum, hc]
  rw [he]
  field_simp

/-! ### The 28 quadrics as lists of terms -/

/-- `q j x = ∑ c · x a · x b` over the listed triples `(a, b, c)`. -/
def quadTerms : Fin 28 → List (Fin 10 × Fin 10 × ℤ) := ![
  [(2,3,1),(5,8,1),(4,9,-1)],
  [(0,1,1),(5,8,-1),(4,9,-1)],
  [(1,5,1),(2,6,-1),(0,9,1)],
  [(3,4,1),(0,7,-1),(5,9,1)],
  [(0,7,1),(2,8,-1),(5,9,1)],
  [(3,5,1),(0,6,1),(2,9,-1)],
  [(3,6,1),(7,8,-2),(1,9,1)],
  [(2,6,1),(4,7,-2),(0,9,1)],
  [(1,4,1),(2,7,-2),(0,8,1)],
  [(1,4,1),(5,6,-2),(0,8,-1)],
  [(1,3,1),(6,8,1),(7,9,-2)],
  [(0,6,1),(4,8,-2),(2,9,1)],
  [(1,2,1),(4,6,-1),(5,7,-2)],
  [(1,2,1),(0,3,1),(4,6,-2)],
  [(6,6,1),(1,7,-1),(3,8,-1),(9,9,1)],
  [(0,0,1),(2,2,-1),(4,5,2)],
  [(0,4,3),(3,7,-2),(1,8,-1)],
  [(5,5,3),(6,6,-1),(9,9,1)],
  [(0,2,3),(6,8,-1),(7,9,-2)],
  [(0,5,3),(3,6,1),(1,9,-1)],
  [(2,5,3),(1,6,-1),(3,9,1)],
  [(2,4,3),(6,6,-1),(1,7,-1),(9,9,-1)],
  [(0,0,3),(3,3,-1),(8,9,-2)],
  [(1,1,1),(2,2,-3),(8,9,2)],
  [(1,1,1),(3,3,1),(6,7,-4),(8,9,2)],
  [(1,6,1),(7,7,-4),(8,8,2),(3,9,1)],
  [(3,7,1),(1,8,1),(6,9,-2)],
  [(4,4,3),(1,6,-1),(8,8,-1),(3,9,-1)]]

/-- Evaluation of a term list. -/
def termSum {R : Type*} [CommRing R] (l : List (Fin 10 × Fin 10 × ℤ)) (x : Fin 10 → R) : R :=
  (l.map fun t ↦ (t.2.2 : R) * x t.1 * x t.2.1).sum

theorem q_eq_termSum {R : Type*} [CommRing R] (x : Fin 10 → R) (j : Fin 28) :
    q x j = termSum (quadTerms j) x := by
  fin_cases j <;> simp [q, quadTerms, termSum] <;> ring

def prodJet (a b : Fin 10) (n : Fin 73) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.val,
    coordJets a (Fin.ofNat 73 p.1) * coordJets b (Fin.ofNat 73 p.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem quadric_jets_zero : ∀ (j : Fin 28) (n : Fin 73),
    ((quadTerms j).map fun t ↦ t.2.2 * prodJet t.1 t.2.1 n).sum = 0 := by
  decide +kernel

private theorem gamma0_108_index : (Gamma0 108).index = 216 := by
  have h := Gamma0_index_mul_prod_primeFactors (N := 108)
  have hp : (108 : ℕ).primeFactors = {2, 3} := by decide +kernel
  rw [hp] at h
  simp at h
  omega

theorem weightFour_sturmLength : sturmLength G108 4 = 73 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index]
  have h : gammaDelta 108 ⊤ = Gamma0 108 := by
    rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [h, gamma0_108_index]
  decide

/-- The weight-four form `q_j(x)`. -/
def relation (f : Fin 10 → ModularForm G108 2) (j : Fin 28) : ModularForm G108 4 :=
  ((quadTerms j).map fun t ↦ (t.2.2 : ℂ) • (f t.1).mul (f t.2.1)).sum

abbrev coordinateForm (i : Fin 10) : ModularForm G108 2 := CuspForm.toModularFormₗ (coordinate i)

theorem relation_zero (j : Fin 28) : relation coordinateForm j = 0 := by
  have hpos := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G108)
  have hperiod := G108.strictWidthInfty_mem_strictPeriods
  have prodCoeff (a b : Fin 10) (n : Fin 73) :
      PowerSeries.coeff n.val (qExpansion G108.strictWidthInfty
        ((coordinateForm a).mul (coordinateForm b))) = (prodJet a b n : ℂ) := by
    rw [ModularForm.qExpansion_mul hpos hperiod, PowerSeries.coeff_mul, prodJet]
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h₁ : p.1 < 73 := by omega
    have h₂ : p.2 < 73 := by omega
    have e₁ : Fin.ofNat 73 p.1 = ⟨p.1, h₁⟩ := Fin.ext (Nat.mod_eq_of_lt h₁)
    have e₂ : Fin.ofNat 73 p.2 = ⟨p.2, h₂⟩ := Fin.ext (Nat.mod_eq_of_lt h₂)
    rw [e₁, e₂, ← coordinate_coeff a, ← coordinate_coeff b]
    rfl
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [weightFour_sturmLength] at hn
  let k : Fin 73 := ⟨n, hn⟩
  let Q := TauCeti.ModularForm.qExpansionLinearMap hpos hperiod (4 : ℤ)
  change PowerSeries.coeff k.val (Q (relation coordinateForm j)) = PowerSeries.coeff k.val (Q 0)
  rw [map_zero, map_zero]
  have prodQ (a b : Fin 10) : PowerSeries.coeff k.val (Q ((coordinateForm a).mul (coordinateForm b))) =
      (prodJet a b k : ℂ) := prodCoeff a b k
  have h := congrArg (Int.cast : ℤ → ℂ) (quadric_jets_zero j k)
  unfold relation
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  simpa [Function.comp_def, prodQ, Int.cast_list_sum, List.map_map] using h

/-- **Harrison's quadrics vanish on the actual coordinates**, pointwise on `ℍ`. -/
theorem coordinate_values_quadric (τ : ℍ) (j : Fin 28) :
    q (fun i ↦ coordinate i τ) j = 0 := by
  let ev : ModularForm G108 4 →+ ℂ :=
    (Pi.evalAddMonoidHom (fun _ : ℍ => ℂ) τ).comp (FunLike.coeAddMonoidHom _ _ _)
  have term (c : ℤ) (a b : Fin 10) :
      ev ((c : ℂ) • (coordinateForm a).mul (coordinateForm b)) =
        (c : ℂ) * coordinate a τ * coordinate b τ := by
    change (c : ℂ) • (coordinate a τ * coordinate b τ) = _
    rw [smul_eq_mul, mul_assoc]
  have key : ∀ l : List (Fin 10 × Fin 10 × ℤ),
      ev ((l.map fun t ↦ (t.2.2 : ℂ) • (coordinateForm t.1).mul (coordinateForm t.2.1)).sum) =
        termSum l (fun i ↦ coordinate i τ) := by
    intro l
    induction l with
    | nil => simp [termSum]
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, map_add, ih, term]
      simp only [termSum, List.map_cons, List.sum_cons]
  have he := congrArg ev (relation_zero j)
  rw [map_zero] at he
  unfold relation at he
  rw [q_eq_termSum, ← key, he]

#print axioms coordinate_coeff
#print axioms relation_zero
#print axioms coordinate_values_quadric

end
end Paper60.Exceptional108
