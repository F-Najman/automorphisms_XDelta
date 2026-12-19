import Paper60.OpusBases.T1R3.Complete
import Paper60.OpusBases.T1R3.NoSwap
import Paper60.OpusBases.T1R3.BranchData
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismTables

/-! # Table 1, row 3: `X_Δ(25)`, `Δ = {1, 7, 18, 24}`, has exactly 10 automorphisms

`X_Δ(25)` is the curve `F(u, w) = 0` of bidegree `(3, 3)` on the quadric `Y₀Y₃ = Y₁Y₂`
(`T1R3.Complete`). The branch points of the two rulings are the roots of
`G_u = GU0 + γ5 GU1` and `G_w = GW0 + γ5 GW1` (`Split.disc_id`, `Split.discW_id`;
`γ5 = (1 + √5)/2`), monic of degree twelve over `ℤ[γ5]`.

Modulo `p = 21851` the polynomial `X² − X − 1` has the roots `r₁, r₂`, and for both reductions
`γ5 ↦ rᵢ` the two branch polynomials have twelve distinct roots (`T1R3.BranchData`). The image of
`γ5` modulo a prime of the algebraic integers above `p` is one of the `rᵢ`
(`LiftG.exists_lift_two`). For either one:

* the stabilizer count of the roots of `G_u` modulo `p` (ordered triples of roots whose cross
  ratios match those of the first three) is ten (`stabU1`, `stabU2`), so at most ten Möbius maps
  permute the complex branch points of the first ruling
  (`OpusFour.Mobius.ncard_images_le_reduction`);
* no ordered triple of roots of `G_w` modulo `p` has the cross ratios of the first three roots of
  `G_u` (`isoUW1`, `isoUW2`), so no Möbius map carries the branch points of the first ruling into
  those of the second (`LiftG.iso_reduction`), and no automorphism exchanges the rulings.

By `NoSwap.card_le_noswap`, `#Aut ≤ 10`, the number of modular automorphisms
(`Paper60.table1_modularAutomorphisms 3`). -/

namespace Paper60.OpusBases.T1R3
open TauCeti TauCeti.RiemannSurface Paper60.Analytic Polynomial
open Split _root_.Paper60.OpusBases.T1R3.Branch
open Paper60.OpusBases.Genus4
open Paper60.OpusFour.Mobius (images stabCountF mob ncard_images_le_reduction)

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

local instance : Fact (Nat.Prime 21851) := ⟨by norm_num⟩

/-- The complex roots of `G_u` are the zeros of the discriminant of the first ruling. -/
theorem branchU_iff (z : ℂ) : discT phi z = 0 ↔ (LiftG.twist GU0 GU1 γ5).IsRoot z := by
  rw [disc_id, mul_eq_zero, or_iff_right kappaU_ne, IsRoot, LiftG.twist_eval]
  simp only [eval_map, GU0, GU1]
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Int.coe_castRingHom]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- The complex roots of `G_w` are the zeros of the discriminant of the second ruling. -/
theorem branchW_iff (z : ℂ) :
    discT (fun i j ↦ phi j i) z = 0 ↔ (LiftG.twist GW0 GW1 γ5).IsRoot z := by
  rw [discW_id, mul_eq_zero, or_iff_right kappaW_ne, IsRoot, LiftG.twist_eval]
  simp only [eval_map, GW0, GW1]
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Int.coe_castRingHom]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- The upper bound on the function-field automorphism group of `X_Δ(25)`. -/
theorem field_bound : Nat.card (L ≃ₐ[ℂ] L) ≤ 10 := by
  classical
  obtain ⟨A, _, ι, hι, k, _, φ', ψ', LU, LW, hLU, hLW, hU, hW, hred⟩ :=
    LiftG.exists_lift_two γ5 γ5_sq 21851 r₁ r₂ r_sum r_prod GU0 GU1 GW0 GW1
      GU0_monic GU1_natDegree GW0_monic GW1_natDegree SU1 SU2 SW1 SW2
      ⟨SU1_nodup, by rw [GU0_natDegree]; rfl, SU1_isRoot⟩
      ⟨SU2_nodup, by rw [GU0_natDegree]; rfl, SU2_isRoot⟩
      ⟨SW1_nodup, by rw [GW0_natDegree]; rfl, SW1_isRoot⟩
      ⟨SW2_nodup, by rw [GW0_natDegree]; rfl, SW2_isRoot⟩
  have hR : ∀ z, discT phi z = 0 ↔ z ∈ LU.map ι := fun z ↦ (branchU_iff z).trans (hU z)
  have hR' : ∀ z, discT (fun i j ↦ phi j i) z = 0 ↔ z ∈ LW.map ι :=
    fun z ↦ (branchW_iff z).trans (hW z)
  -- the counts modulo `p`, for either reduction of `γ5`
  have key : (LU.map φ').Nodup ∧ (LW.map φ').Nodup ∧ LU.length = 12 ∧ LW.length = 12 ∧
      stabCountF (LU.map φ') = 10 ∧ LiftG.isoCountF (LU.map φ') (LW.map φ') = 0 := by
    have hl (L₁ : List A) (S₁ : List (ZMod 21851)) (h : L₁.map φ' = S₁.map ψ') :
        L₁.length = S₁.length := by
      rw [← List.length_map (f := φ'), h, List.length_map]
    rcases hred with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, (hl _ _ h1).trans rfl, (hl _ _ h2).trans rfl, ?_, ?_⟩
      · rw [h1]; exact SU1_nodup.map ψ'.injective
      · rw [h2]; exact SW1_nodup.map ψ'.injective
      · rw [h1, Lift.stabCountF_map, stabU1]
      · rw [h1, h2, LiftG.isoCountF_map, isoUW1]
    · refine ⟨?_, ?_, (hl _ _ h1).trans rfl, (hl _ _ h2).trans rfl, ?_, ?_⟩
      · rw [h1]; exact SU2_nodup.map ψ'.injective
      · rw [h2]; exact SW2_nodup.map ψ'.injective
      · rw [h1, Lift.stabCountF_map, stabU2]
      · rw [h1, h2, LiftG.isoCountF_map, isoUW2]
  obtain ⟨hnd, hndW, hlenU, hlenW, hst, hiso⟩ := key
  obtain ⟨a, b, c, rest, rfl⟩ : ∃ a b c rest, LU = a :: b :: c :: rest := by
    rcases LU with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hlenU ⊢
  -- no Möbius map carries the first branch set into the second
  have hno : ∀ a' b' c' d' : ℂ, a' * d' - b' * c' ≠ 0 →
      (∀ z ∈ (a :: b :: c :: rest).map ι, c' * z + d' ≠ 0) →
      (∀ z ∈ (a :: b :: c :: rest).map ι, mob a' b' c' d' z ∈ LW.map ι) → False := by
    intro a' b' c' d' hdet hfin hmaps
    have hlen : LW.length = rest.length + 3 := by
      simp only [List.length_cons] at hlenU
      omega
    have := LiftG.iso_reduction ι hι φ' a b c rest LW hnd hndW hlen a' b' c' d' hdet hfin hmaps
    rw [hiso] at this
    exact lt_irrefl 0 this
  have himg : (images ((a :: b :: c :: rest).map ι)).ncard ≤ 10 :=
    (ncard_images_le_reduction ι hι φ' a b c rest hnd).trans hst.le
  have hle := NoSwap.card_le_noswap MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed genus_field poles_degree Yp Yp_mem Yp_independent Yp_quad
    u w Yp_one Yp_two adjoin_eq_top indep22 phi curve complete33
    (by rw [lead_id]; exact kappaU_ne) (by rw [leadW_id]; exact kappaW_ne) phi_ker
    ((a :: b :: c :: rest).map ι) hLU (by simp) hR (LW.map ι) hR' hno
  exact hle.trans himg

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X_Δ(25)| = 10** for `Δ = {1, 7, 18, 24}`. -/
theorem card_aut : Nat.card (Aut H) = 10 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · have hc : Nat.card {u : Aut H // IsModular u} = 10 := Paper60.table1_modularAutomorphisms 3
    rw [← hc]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  have hc : Nat.card {u : Aut H // IsModular u} = 10 := Paper60.table1_modularAutomorphisms 3
  rw [hc, card_aut] at hlt
  exact lt_irrefl _ hlt

end

/-- **Table 1, row 3**: `X_Δ(25)` with `Δ = (entries 3).subgroup` has exactly `10` automorphisms,
and all of them are modular. -/
theorem table1_row3_full_aut :
    let r := NormalizerLean.Table1.entries (3 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 10 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  ⟨card_aut, all_modular⟩

end Paper60.OpusBases.T1R3

#print axioms Paper60.OpusBases.T1R3.field_bound
#print axioms Paper60.OpusBases.T1R3.table1_row3_full_aut
