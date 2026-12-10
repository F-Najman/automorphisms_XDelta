import Paper60.Level63CanonicalForms
import Paper60.Level63CuspPoleOrders
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import Paper60.Level63ProjectiveGeneration
import Paper60.Level63Lifts
import Paper60.HomogeneousEvaluation
import Paper60.Level63DegreeEvaluation

/-! Pole orders of the normalized meromorphic coordinates on the actual curve.
Distinct orders supply both independent quadratic products and a lower bound
for the homogeneous Hilbert function in every sufficiently large degree. -/

namespace Paper60.Level63.CanonicalQExpansion
open TauCeti TauCeti.RiemannSurface MeromorphicFunction UpperHalfPlane MvPolynomial
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

def ratioCoord (i : Fin 9) : CoverField := etaCuspRatio (coordinate i)

def leading : Fin 9 → Fin 65 := ![1,2,3,4,5,7,8,10,14]

private theorem leading_spec : ∀ i, jets i (leading i) = 1 ∧
    ∀ n : Fin 65, n < leading i → jets i n = 0 := by decide +kernel

theorem coordinate_order (i : Fin 9) : (qExpansion 1 (coordinate i : ℍ → ℂ)).order = (leading i).val := by
  apply PowerSeries.order_eq_nat.mpr
  have hc := coordinate_coeff i
  rw [width_one] at hc
  constructor
  · rw [hc (leading i), (leading_spec i).1]
    norm_num
  · intro j hj
    let l : Fin 65 := ⟨j, by have := (leading i).isLt; omega⟩
    rw [show j = l.val from rfl, hc l, (leading_spec i).2 l hj, Int.cast_zero]

private abbrev H := gammaDelta 63 delta63
private abbrev Y := Analytic.Curve H
private instance : CompactSpace Y := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

def infinityPoint : Y := Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z 1)
def infinityPlace : Place ℂ CoverField := place infinityPoint

theorem ratio_order (i : Fin 9) : order infinityPoint (ratioCoord i) =
    (((leading i).val - 3 : ℤ) : WithTop ℤ) :=
  etaCuspRatio_order_infty _ _ (coordinate_order i)

theorem ratio_ne_zero (i : Fin 9) : ratioCoord i ≠ 0 := by
  intro h
  have he := ratio_order i
  rw [h, AddValuation.map_zero] at he
  exact WithTop.coe_ne_top he.symm

theorem ratio_ord (i : Fin 9) : infinityPlace.ord (ratioCoord i) = (leading i).val - 3 := by
  exact WithTop.coe_injective ((coe_ord_place infinityPoint (ratio_ne_zero i)).trans (ratio_order i))

/-- The selected products have consecutive orders after a common shift. -/
def quadraticPairs : Fin 18 → Fin 9 × Fin 9 :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(0,6),(1,6),
    (0,7),(1,7),(2,7),(3,7),(0,8),(1,8),(2,8),(3,8),(4,8)]

theorem quadraticProducts_independent : LinearIndependent ℂ
    (fun i => ratioCoord (quadraticPairs i).1 * ratioCoord (quadraticPairs i).2) := by
  apply infinityPlace.linearIndependent_of_injective_ord (fun i => mul_ne_zero (ratio_ne_zero _) (ratio_ne_zero _))
  have he : ∀ i : Fin 18, (leading (quadraticPairs i).1).val + (leading (quadraticPairs i).2).val = i.val + 2 := by decide
  intro i j h
  simp only [infinityPlace.ord_mul (ratio_ne_zero _) (ratio_ne_zero _), ratio_ord] at h
  have hi := he i
  have hj := he j
  apply Fin.ext
  omega

theorem ratio_independent : LinearIndependent ℂ ratioCoord := by
  apply infinityPlace.linearIndependent_of_injective_ord ratio_ne_zero
  have inj : Function.Injective leading := by decide
  intro i j h
  change infinityPlace.ord (ratioCoord i) = infinityPlace.ord (ratioCoord j) at h
  simp only [ratio_ord] at h
  apply inj
  apply Fin.ext
  omega

theorem projectiveField_eq_top (s : Fin 9) :
    projectiveCoordinateField ℂ ratioCoord s = ⊤ :=
  projectiveCoordinateField_etaRatios_eq_top_of_products s quadraticPairs quadraticProducts_independent

def projectiveEval : MvPolynomial (Fin 9) ℂ →ₐ[ℂ] CoverField :=
  aeval (ratioCoord ∘ projectionCoordinates)

/-- Monomials with distinct orders at infinity. In projection coordinates the three
variables chosen have orders −2, −1 and 11. -/
private def growthMonomial (n : ℕ) (u : Fin 9 × Fin (n-7)) : MvPolynomial (Fin 9) ℂ :=
  X 7 ^ (n-u.1.val-u.2.val) * X 0 ^ u.1.val * X 8 ^ u.2.val

private theorem growth_eval (n : ℕ) (u : Fin 9 × Fin (n-7)) :
    projectiveEval (growthMonomial n u) =
      ratioCoord 0 ^ (n-u.1.val-u.2.val) * ratioCoord 1 ^ u.1.val * ratioCoord 8 ^ u.2.val := by
  simp [projectiveEval, growthMonomial, projectionCoordinates]

theorem growth_lower (n : ℕ) : 9*n ≤ HomogeneousEvaluation.imageRank projectiveEval n + 63 := by
  by_cases hn : n < 8
  · omega
  have hsum (u : Fin 9 × Fin (n-7)) : (n-u.1.val-u.2.val) + u.1.val + u.2.val = n := by omega
  have H := HomogeneousEvaluation.card_le_imageRank_of_linearIndependent projectiveEval (growthMonomial n)
    (n := n) (fun u => by
      have ha := (isHomogeneous_X (R := ℂ) (7 : Fin 9)).pow (n-u.1.val-u.2.val)
      have hb := (isHomogeneous_X (R := ℂ) (0 : Fin 9)).pow u.1.val
      have hd := (isHomogeneous_X (R := ℂ) (8 : Fin 9)).pow u.2.val
      have hh := (ha.mul hb).mul hd
      simpa [growthMonomial, hsum u] using hh) (by
      apply infinityPlace.linearIndependent_of_injective_ord
      · intro u
        simp [growth_eval, ratio_ne_zero]
      · intro u v huv
        have ho (s : Fin 9 × Fin (n-7)) : infinityPlace.ord (projectiveEval (growthMonomial n s)) =
            -2*(n : ℤ) + s.1.val + 13*s.2.val := by
          rw [growth_eval, infinityPlace.ord_mul (mul_ne_zero (pow_ne_zero _ (ratio_ne_zero _))
            (pow_ne_zero _ (ratio_ne_zero _))) (pow_ne_zero _ (ratio_ne_zero _)),
            infinityPlace.ord_mul (pow_ne_zero _ (ratio_ne_zero _)) (pow_ne_zero _ (ratio_ne_zero _))]
          simp only [Place.ord_pow, ratio_ord]
          change _ * ((1 : ℤ)-3) + _ * ((2 : ℤ)-3) + _ * ((14 : ℤ)-3) = _
          have := hsum s
          omega
        change infinityPlace.ord (projectiveEval (growthMonomial n u)) = infinityPlace.ord (projectiveEval (growthMonomial n v)) at huv
        rw [ho u, ho v] at huv
        apply Prod.ext <;> apply Fin.ext <;> omega)
  simp only [Fintype.card_prod, Fintype.card_fin] at H
  omega

end
end Paper60.Level63.CanonicalQExpansion
