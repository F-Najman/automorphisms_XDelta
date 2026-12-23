import CheckFourierClassification
import Paper60.FullLevel.TableTwo

/-! Full level over the algebraic closure of the rationals, using the
Fourier field of X_Δ(M²) for Δ the units congruent to ±1 modulo M. -/

namespace Paper60.FullLevel
open ModularCurve AlgebraicCurve Paper60.OggPort
open scoped MatrixGroups

noncomputable section

local notation "Qb" => AlgebraicClosure ℚ

variable (M : ℕ) [NeZero M] (ι : Qb →ₐ[ℚ] ℂ)

abbrev fullField := xHFunctionFieldBar (M ^ 2) (squareDelta M)

/-- For each complex embedding, inverse pullback followed by the diagonal
change of level identifies the arithmetic group with SL₂(ℤ/M) modulo ±I. -/
def fourierEquiv (hM : 7 ≤ M) :
    (fullField M ≃ₐ[Qb] fullField M) ≃* SignedQuotient M :=
  (fourierAutEquiv (M ^ 2) (squareDelta M) ι (square_genus_ge_two M hM)).trans
    (squareAutEquiv M hM)

/-- All geometric automorphisms in this family are modular. The count uses
the two central signs even when M is composite. -/
theorem full_level (hM : 7 ≤ M) :
    2 * Nat.card (fullField M ≃ₐ[Qb] fullField M) = Nat.card SL(2, ZMod M) ∧
    ∀ a : fullField M ≃ₐ[Qb] fullField M, IsFourierModular (M ^ 2) (squareDelta M) ι a := by
  have hg := square_genus_ge_two M hM
  refine ⟨?_, (fourier_all_modular_iff _ _ ι hg).mpr (square_all_modular M hM)⟩
  rw [fullField, card_fourierAut_eq_analytic _ _ hg]
  exact square_twice_card_aut M hM

theorem full_level_index (hM : 7 ≤ M) :
    (Nat.card (fullField M ≃ₐ[Qb] fullField M) : ℚ) =
      (squareDelta M).index * NormalizerLean.psi (M ^ 2) := by
  rw [fullField, card_fourierAut_eq_analytic _ _ (square_genus_ge_two M hM)]
  exact square_card_formula M hM

/-- The paper's full-level order formula with the actual geometric genus
and the cardinality of the projective quotient modulo the two signs. -/
theorem full_level_remark (hM : 7 ≤ M) :
    2 ≤ genusFF Qb (fullField M) ∧
    (Nat.card (fullField M ≃ₐ[Qb] fullField M) : ℚ) =
      (squareDelta M).index * NormalizerLean.psi (M ^ 2) ∧
    Nat.card (fullField M ≃ₐ[Qb] fullField M) = Nat.card (SignedQuotient M) ∧
    ∀ a : fullField M ≃ₐ[Qb] fullField M, IsFourierModular (M ^ 2) (squareDelta M) ι a := by
  refine ⟨?_, full_level_index M hM, Nat.card_congr (fourierEquiv M ι hM).toEquiv,
    (full_level M ι hM).2⟩
  rw [fullField, Specialization.genusFF_eq_analyticGenus]
  exact square_genus_ge_two M hM

/-- The equivalence of Theorem 1.1 on this infinite family. -/
theorem full_level_classification (hM : 7 ≤ M) :
    (∃ a : fullField M ≃ₐ[Qb] fullField M, ¬ IsFourierModular (M ^ 2) (squareDelta M) ι a) ↔
      IsExceptionalLevel (M ^ 2) (squareDelta M) := by
  refine ⟨?_, fun he => (fourier_exceptional _ _ ι he).1⟩
  rintro ⟨a, ha⟩
  exact (ha ((full_level M ι hM).2 a)).elim

/-- On these eight rows the normalizer index in Table 2 counts *all*
geometric automorphisms of the corresponding Fourier field. -/
theorem TableTwo.geometric_orders (i : Fin 28) (hi : i ∈ TableTwo.provedRows) :
    let r := NormalizerLean.Table2.entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let L := xHFunctionFieldBar r.level r.subgroup
    Nat.card (L ≃ₐ[Qb] L) = r.normalizerIndex ∧
    ∀ a : L ≃ₐ[Qb] L, IsFourierModular r.level r.subgroup ι a := by
  intro r
  let : NeZero r.level := ⟨r.level_ne_zero⟩
  obtain ⟨hg, hc, hm⟩ := TableTwo.full_orders i hi
  exact ⟨(card_fourierAut_eq_analytic _ _ hg).trans hc,
    (fourier_all_modular_iff _ _ ι hg).mpr hm⟩

#print axioms full_level_remark
#print axioms full_level_classification
#print axioms TableTwo.geometric_orders
#print axioms full_level_index
#print axioms fourierEquiv
#print axioms full_level

end
end Paper60.FullLevel
