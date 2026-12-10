import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import Mathlib.Tactic

/-! # Generation of function fields by sections with bounded poles -/

namespace Paper60
open TauCeti TauCeti.AlgebraicGeometry
noncomputable section

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
variable [Algebra E L] [IsScalarTower k E L] [IsAlgClosed k]

/-- For `n` independent downstairs functions and extension degree `e`, every common
upstairs pole divisor has degree at least `e * (n - 1)`. -/
theorem degree_bound_for_independent_sections [FiniteDimensional E L]
    (hL : IsFunctionField k L) {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → E) (hx : LinearIndependent k x) {D : Divisor k L}
    (hD : 0 ≤ D) (hm : ∀ i, algebraMap E L (x i) ∈ riemannRochSpace D) :
    (Module.finrank E L : ℤ) * ((Fintype.card ι : ℤ) - 1) ≤ Divisor.degree D := by
  classical
  have hE : IsFunctionField k E := hL.of_isAlgebraic_top
  let u (i : ι) := Units.mk0 (x i) (hx.ne_zero i)
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Divisor.poles hE (u i))
  have hi (i : ι) : Divisor.poles hE (u i) ≤ M :=
    Finset.le_sup' (fun j ↦ Divisor.poles hE (u j)) (Finset.mem_univ i)
  have hM : 0 ≤ M := (Divisor.poles_nonneg hE _).trans (hi (Classical.arbitrary ι))
  have hcon : Divisor.conorm k L M ≤ D := by
    refine Finset.sup'_induction _ _ (p := fun A : Divisor k E ↦ Divisor.conorm k L A ≤ D) ?_ ?_
    · intro A hA B hB
      have hs : Divisor.conorm k L (A ⊔ B) = Divisor.conorm k L A ⊔ Divisor.conorm k L B := by
        refine WeilDivisor.ext fun P ↦ ?_
        simp only [Divisor.coeff_conorm, WeilDivisor.coeff_sup]
        exact mul_max_of_nonneg _ _ (Int.natCast_nonneg _)
      exact hs ▸ sup_le hA hB
    · intro i _
      rw [Divisor.conorm_poles k L hE hL]
      exact (poles_le_iff_mem_riemannRochSpace hL hD _).mpr (hm i)
  have hxi (i : ι) : x i ∈ riemannRochSpace M :=
    riemannRochSpace_mono (hi i) (mem_riemannRochSpace_poles hE (u i))
  have hli : LinearIndependent k (fun i ↦ (⟨x i, hxi i⟩ : riemannRochSpace M)) :=
    LinearIndependent.of_comp (riemannRochSpace M).subtype hx
  have _ := finiteDimensional_riemannRochSpace hE M
  have hcard : Fintype.card ι ≤ Divisor.dim M := hli.fintype_card_le_finrank
  have hdim := Divisor.dim_le_degree_posPart_add_one hE isIntegrallyClosedIn_of_isAlgClosed M
  rw [posPart_eq_self.mpr hM] at hdim
  have hlow : (Fintype.card ι : ℤ) - 1 ≤ Divisor.degree M := by omega
  calc
    _ ≤ (Module.finrank E L : ℤ) * Divisor.degree M :=
      mul_le_mul_of_nonneg_left hlow (Int.natCast_nonneg _)
    _ = Divisor.degree (Divisor.conorm k L M) :=
      (Divisor.degree_conorm_of_finrank_eq_one k L hE (Module.finrank_self k) M).symm
    _ ≤ _ := Divisor.degree_le_of_le hcon

/-- A family of `n > 1` independent sections generates the entire function field if its
common pole divisor has degree strictly below `2 * (n - 1)`. -/
theorem intermediateField_eq_top_of_independent_sections
    (hL : IsFunctionField k L) {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → L) (hx : LinearIndependent k x) (hcard : 1 < Fintype.card ι)
    {D : Divisor k L} (hD : 0 ≤ D) (hm : ∀ i, x i ∈ riemannRochSpace D)
    (hd : Divisor.degree D < 2 * ((Fintype.card ι : ℤ) - 1))
    (K : IntermediateField k L) (hK : ∀ i, x i ∈ K) : K = ⊤ := by
  classical
  have hik (J : IntermediateField k L) (hJ : ∀ i, x i ∈ J) :
      LinearIndependent k (fun i ↦ (⟨x i, hJ i⟩ : J)) :=
    LinearIndependent.of_comp J.val.toLinearMap hx
  have hn : ¬K ≤ ⊥ := by
    intro hb
    have h := (hik ⊥ (fun i ↦ hb (hK i))).fintype_card_le_finrank
    rw [IntermediateField.finrank_bot] at h
    omega
  obtain ⟨t, htK, htb⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  have ht : Transcendental k t := by
    intro ha
    apply htb
    rw [← algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr
      (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn k L)]
    exact mem_algebraicClosure_iff.mpr ha
  let T := IntermediateField.adjoin k {t}
  have hTK : T ≤ K := IntermediateField.adjoin_simple_le_iff.mpr htK
  let : Algebra T K := (IntermediateField.inclusion hTK).toRingHom.toAlgebra
  have : IsScalarTower T K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional T L := hL.finiteDimensional_adjoin ht
  have : FiniteDimensional K L := FiniteDimensional.right T K L
  have hb := degree_bound_for_independent_sections hL _ (hik K hK) hD hm
  apply IntermediateField.finrank_eq_one_iff_eq_top.mp
  have hp := Module.finrank_pos (R := K) (M := L)
  by_contra hn
  have hh : (2 : ℤ) ≤ Module.finrank K L := by omega
  have hpos : (0 : ℤ) ≤ (Fintype.card ι : ℤ) - 1 := by omega
  exact (not_le_of_gt hd) ((mul_le_mul_of_nonneg_right hh hpos).trans hb)

/-- Eighteen independent quadratic products of sections sharing a pole divisor of degree at
most sixteen force the original sections to generate the function field. -/
theorem adjoin_eq_top_of_eighteen_independent_products
    (hL : IsFunctionField k L) {ι : Type*} (r : ι → L)
    {D : Divisor k L} (hD : 0 ≤ D) (hd : Divisor.degree D ≤ 16)
    (hr : ∀ i, r i ∈ riemannRochSpace D) (p : Fin 18 → ι × ι)
    (hp : LinearIndependent k (fun j ↦ r (p j).1 * r (p j).2)) :
    IntermediateField.adjoin k (Set.range r) = ⊤ := by
  let K := IntermediateField.adjoin k (Set.range r)
  have hK (i : ι) : r i ∈ K := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  apply intermediateField_eq_top_of_independent_sections hL _ hp (by simp)
    (add_nonneg hD hD) (fun j ↦ mul_mem_riemannRochSpace_add (hr (p j).1) (hr (p j).2))
  · rw [Divisor.degree_add]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    omega
  · exact fun j ↦ K.mul_mem (hK _) (hK _)

/-- Rank formulation for a certificate that computes the dimension of a span of products. -/
theorem adjoin_eq_top_of_product_span_rank
    (hL : IsFunctionField k L) {ι κ : Type*} (r : ι → L) (p : κ → ι × ι)
    {D : Divisor k L} (hD : 0 ≤ D) (hd : Divisor.degree D ≤ 16)
    (hr : ∀ i, r i ∈ riemannRochSpace D)
    (hspan : 18 ≤ Module.finrank k
      (Submodule.span k (Set.range fun j ↦ r (p j).1 * r (p j).2))) :
    IntermediateField.adjoin k (Set.range r) = ⊤ := by
  let V := Submodule.span k (Set.range fun j ↦ r (p j).1 * r (p j).2)
  let K := IntermediateField.adjoin k (Set.range r)
  have hK (i : ι) : r i ∈ K := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  have hVK : V ≤ K.toSubalgebra.toSubmodule := Submodule.span_le.mpr <| by
    rintro _ ⟨j, rfl⟩
    exact K.mul_mem (hK _) (hK _)
  have hVD : V ≤ riemannRochSpace (D + D) := Submodule.span_le.mpr <| by
    rintro _ ⟨j, rfl⟩
    exact mul_mem_riemannRochSpace_add (hr _) (hr _)
  obtain ⟨a, ha⟩ : ∃ a : Fin 18 → V, LinearIndependent k a :=
    exists_linearIndependent_of_le_finrank hspan
  apply intermediateField_eq_top_of_independent_sections hL _ (ha.map' V.subtype V.ker_subtype)
    (by simp) (add_nonneg hD hD) (fun j ↦ hVD (a j).property)
  · rw [Divisor.degree_add]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    omega
  · exact fun j ↦ hVK (a j).property

end
end Paper60
