import TauCeti.FieldTheory.FunctionField.Automorphism.Rigidity
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
import TauCeti.FieldTheory.FunctionField.Consequences.PointSeparation
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Faithfulness of the degree-zero divisor class action

Clifford's bound obstructs an automorphism from moving a point while
fixing all divisor classes of differences of rational points.
-/

namespace Paper60

open TauCeti TauCeti.AlgebraicGeometry

variable {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

/-- Over algebraically closed constants, an automorphism of a function field of genus
at least two is determined by its action on the degree-zero divisor class group.
In fact, differences of pairs of places suffice to detect a nonidentity automorphism. -/
theorem eq_one_of_fixes_degreeZeroDivisorClasses (hF : IsFunctionField k F)
    (hg : 2 ≤ genus k F) {σ : F ≃ₐ[k] F}
    (hfix : ∀ P Q : Place k F,
      (Place.orderSystem hF).divisorClass
        (WeilDivisor.pointDifference (σ • P) (σ • Q)) =
      (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference P Q)) :
    σ = 1 := by
  classical
  have hdeg (P : Place k F) : P.degree = 1 :=
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  let D : Place k F → Divisor k F := WeilDivisor.ofPoint
  let : Infinite (Place k F) := Place.infinite hF
  have hex : IsIntegrallyClosedIn k F := by
    obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
    exact P.isIntegrallyClosedIn_of_degree_eq_one (hdeg P)
  have hP (P : Place k F) : σ • P = P := by
    by_contra hp
    have nonneg (Q : Place k F) : 0 ≤ D Q := WeilDivisor.ofPoint_nonneg Q
    have two (Q : Place k F) (hQ : Q ≠ P) : 2 ≤ Divisor.dim (D P + D (σ • Q)) := by
      have hA := add_nonneg (nonneg P) (nonneg (σ • Q))
      have hB := add_nonneg (nonneg (σ • P)) (nonneg Q)
      have hd := Divisor.dim_mono hF hA
      rw [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at hd
      by_contra hdim
      have hd1 : Divisor.dim (D P + D (σ • Q)) = 1 := by omega
      have he : (Place.orderSystem hF).LinearlyEquivalent
          (D P + D (σ • Q)) (D (σ • P) + D Q) := by
        apply ((Place.orderSystem hF).divisorClass_eq_iff).mp
        have hh := hfix P Q
        simp only [WeilDivisor.pointDifference, map_sub] at hh
        simp only [map_add, D]
        exact (sub_eq_sub_iff_add_eq_add.mp hh).symm
      have hdiv := Divisor.eq_of_linearlyEquivalent_of_dim_eq_one hF hA hB hd1 he
      have hc := congrArg (fun A : Divisor k F ↦ A.coeff P) hdiv
      simp only [WeilDivisor.coeff_add, D, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hp), WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQ),
        zero_add] at hc
      by_cases he : P = σ • Q
      · simp [he] at hc
      · simp [WeilDivisor.coeff_ofPoint_of_ne he] at hc
    obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset ({P} : Finset (Place k F))
    obtain ⟨R, hR⟩ := Infinite.exists_notMem_finset ({P, Q} : Finset (Place k F))
    have hQP : Q ≠ P := by simpa using hQ
    have hRP : R ≠ P := fun e ↦ hR (by simp [e])
    have hRQ : R ≠ Q := fun e ↦ hR (by simp [e])
    let A := D P + D (σ • Q)
    let B := D P + D (σ • R)
    let C := D P + D (σ • Q) + D (σ • R)
    have hAB : A ⊓ B = D P := by
      apply WeilDivisor.ext
      intro S
      have hneq : σ • R ≠ σ • Q := (MulAction.injective σ).ne hRQ
      by_cases hSQ : S = σ • Q
      · subst S
        simp [A, B, D, WeilDivisor.coeff_inf, WeilDivisor.coeff_add,
          WeilDivisor.coeff_ofPoint_of_ne hneq.symm]
      · by_cases hSR : S = σ • R
        · subst S
          simp [A, B, D, WeilDivisor.coeff_inf, WeilDivisor.coeff_add,
            WeilDivisor.coeff_ofPoint_of_ne hneq]
        · simp [A, B, D, WeilDivisor.coeff_inf, WeilDivisor.coeff_add,
            WeilDivisor.coeff_ofPoint_of_ne hSQ, WeilDivisor.coeff_ofPoint_of_ne hSR]
    have hCA : A ≤ C := le_add_of_nonneg_right (nonneg _)
    have hCB : B ≤ C := by
      dsimp [B,C]
      rw [add_right_comm]
      exact le_add_of_nonneg_right (nonneg _)
    have := finiteDimensional_riemannRochSpace hF A
    have := finiteDimensional_riemannRochSpace hF B
    have := finiteDimensional_riemannRochSpace hF C
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (riemannRochSpace A) (riemannRochSpace B)
    rw [← riemannRochSpace_inf, hAB, ← Divisor.dim_def, ← Divisor.dim_def,
      ← Divisor.dim_def, Divisor.dim_ofPoint_eq_one_of_genus_pos hF hex (by omega) (hdeg P)]
      at hsup
    have hmon := Submodule.finrank_mono
      (sup_le (riemannRochSpace_mono hCA) (riemannRochSpace_mono hCB))
    rw [← Divisor.dim_def] at hmon
    have ha := two Q hQP
    have hb := two R hRP
    change 2 ≤ Divisor.dim A at ha
    change 2 ≤ Divisor.dim B at hb
    have hC : Divisor.degree C = 3 := by
      simp [C, D, Divisor.degree_add, Divisor.degree_ofPoint, hdeg]
    by_cases htwo : genus k F = 2
    · have hhi := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        hF hex (D := C) (by rw [hC, htwo]; norm_num)
      rw [hC, htwo] at hhi
      norm_num at hhi
      omega
    · have hhi := Divisor.two_mul_dim_le_degree_add_two hF hex (D := C) (by omega)
        (by omega)
      omega
  obtain ⟨S, hS⟩ := Finset.exists_card_eq (α := Place k F) (2 * genus k F + 3)
  exact eq_one_of_two_mul_genus_add_three_le_card hF hex (fun P _ ↦ ⟨hdeg P, hP P⟩)
    hS.ge

/-- The canonical action on degree-zero divisor classes is faithful. -/
theorem faithful_on_degreeZeroClassGroup (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) :
    Function.Injective (fun (σ : F ≃ₐ[k] F) (c : (Divisor.degreeClass hF).ker) ↦
      σ • (c : (Place.orderSystem hF).ClassGroup)) := by
  intro σ τ h
  have ht : τ⁻¹ * σ = 1 := by
    apply eq_one_of_fixes_degreeZeroDivisorClasses hF hg
    intro P Q
    have hdeg (S : Place k F) : S.degree = 1 :=
      S.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    let D : Divisor k F := WeilDivisor.pointDifference P Q
    let c : (Divisor.degreeClass hF).ker := ⟨(Place.orderSystem hF).divisorClass D, by
      simp [D, WeilDivisor.pointDifference, Divisor.degree_ofPoint, hdeg]⟩
    have hc := congrFun h c
    have he := congrArg (fun x : (Place.orderSystem hF).ClassGroup ↦ τ⁻¹ • x) hc
    simpa [c, D, ← mul_smul, WeilDivisor.pointDifference, smul_sub,
      WeilDivisor.smul_ofPoint] using he
  exact (inv_mul_eq_one.mp ht).symm

end Paper60
