import TauCeti.FieldTheory.FunctionField.Gonality.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-! Divisor rigidity below gonality, reused from the Paper 63 intersection argument. -/

open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The gonality bounds the degree of either of two distinct, linearly equivalent effective
divisors. In particular no assumption on the constant field is needed. -/
theorem effective_eq_of_linearlyEquivalent_of_degree_lt_gonality (hF : IsFunctionField k F)
    {D E : Divisor k F} (hD : 0 ≤ D) (hE : 0 ≤ E) (hdegree : Divisor.degree D < gonality k F)
    (hlin : (Place.orderSystem hF).LinearlyEquivalent D E) : D = E := by
  by_contra hne
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin.symm
  have htrans : Transcendental k (z : F) := by
    intro hzalg
    exact hne (sub_eq_zero.mp (hz.symm.trans
      (Divisor.principal_eq_zero_of_isAlgebraic hF hzalg))).symm
  have hpole : Divisor.poles hF z ≤ D := by
    intro P
    change (Divisor.poles hF z).coeff P ≤ D.coeff P
    rw [Divisor.coeff_poles]
    have hzP : P.ord (z : F) = E.coeff P - D.coeff P := by
      rw [← Divisor.coeff_principal hF z, hz, WeilDivisor.coeff_sub]
    rw [hzP]
    refine sup_le ?_ (WeilDivisor.coeff_le_coeff hD P)
    have hE' : 0 ≤ E.coeff P := WeilDivisor.coeff_le_coeff hE P
    omega
  have hle := Divisor.degree_le_of_le hpole
  rw [Divisor.degree_poles hF z htrans] at hle
  exact (not_le_of_gt hdegree)
    ((Int.ofNat_le.mpr (gonality_le_finrank_adjoin htrans)).trans hle)

#print axioms effective_eq_of_linearlyEquivalent_of_degree_lt_gonality

end GonalityDensity
