import Paper60.OpusBases.T1R5.Complete
import Paper60.OpusBases.Lift
import Paper60.OpusFour.Sextics
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismTables

/-! # Table 1, row 5: `X_Δ(26)`, `Δ = {1, 5, 21, 25}`, has exactly 12 automorphisms

`X_Δ(26)` is the curve `F'(u, w) = 0` of bidegree `(3, 3)` on the quadric `Y'₀Y'₃ = Y'₁Y'₂`
(`T1R5.Complete`). By `X38.Bidegree.card_le` it has at most `2 · #(Möbius permutations of the
branch points of u)` automorphisms. The branch points are the twelve roots of
`G = disc_w F'(u, ·)/2643840` (`branchZ`, `Split.disc_id`; rational after the change
`u = 85√−3 (1 − t)/(1 + t)` of `split.py`). They reduce to twelve distinct roots modulo `109`,
permuted by exactly six Möbius maps over `𝔽_109` (`stab`). So `#Aut ≤ 2 · 6 = 12`, the number of
modular automorphisms (`Paper60.table1_modularAutomorphisms 5`). -/

namespace Paper60.OpusBases.T1R5
open TauCeti TauCeti.RiemannSurface Paper60.Analytic Polynomial
open Split
open Paper60.OpusBases.Genus4

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

local instance : Fact (Nat.Prime 109) := ⟨by norm_num⟩

/-- The branch polynomial: the discriminant of `F'(u, ·)` divided by `2643840`. -/
def branchZ : ℤ[X] :=
  Polynomial.X ^ 12 + C 189 * Polynomial.X ^ 11 - C 74205 * Polynomial.X ^ 10 +
    C 103974975 * Polynomial.X ^ 9 - C 1492323750 * Polynomial.X ^ 8 -
    C 9665780928750 * Polynomial.X ^ 7 + C 45284564193750 * Polynomial.X ^ 6 +
    C 153417634264968750 * Polynomial.X ^ 5 + C 5258265690533203125 * Polynomial.X ^ 4 -
    C 1126320510912212109375 * Polynomial.X ^ 3 + C 41030247183230583984375 * Polynomial.X ^ 2 +
    C 3487571010574599638671875 * Polynomial.X

theorem branchZ_monic : branchZ.Monic := by
  unfold branchZ
  monicity!

theorem branchZ_natDegree : branchZ.natDegree = 12 := by
  unfold branchZ
  compute_degree!

/-- The twelve roots of the branch polynomial modulo `109`. -/
abbrev rootsP : List (ZMod 109) := [0, 6, 13, 17, 37, 52, 56, 65, 72, 74, 78, 104]

/-- The root check modulo `109`, as a Boolean computation over the list of roots. -/
theorem rootsP_all : rootsP.all (fun s ↦ decide
    (s ^ 12 + 189 * s ^ 11 - 74205 * s ^ 10 + 103974975 * s ^ 9 - 1492323750 * s ^ 8 -
      9665780928750 * s ^ 7 + 45284564193750 * s ^ 6 + 153417634264968750 * s ^ 5 +
      5258265690533203125 * s ^ 4 - 1126320510912212109375 * s ^ 3 +
      41030247183230583984375 * s ^ 2 + 3487571010574599638671875 * s = 0)) = true := by
  decide +kernel

theorem branchZ_roots :
    ∀ s ∈ rootsP, (branchZ.map (Int.castRingHom (ZMod 109))).IsRoot s := by
  intro s hs
  have := of_decide_eq_true (List.all_eq_true.mp rootsP_all s hs)
  simp only [IsRoot, eval_map, branchZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  linear_combination this

theorem branch_nodup : rootsP.Nodup := by decide +kernel

theorem stab : OpusFour.Mobius.stabCountF rootsP = 6 := by
  rw [← OpusFour.Sextics.stabCount_eq_stabCountF]
  decide +kernel

/-- The complex roots of the branch polynomial are the zeros of the discriminant. -/
theorem branch_root_iff (z : ℂ) :
    (branchZ.map (Int.castRingHom ℂ)).IsRoot z ↔ discT phi z = 0 := by
  rw [disc_id]
  simp only [IsRoot, eval_map, branchZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  constructor
  · intro h
    linear_combination 2643840 * h
  · intro h
    apply mul_left_cancel₀ (show (2643840 : ℂ) ≠ 0 by norm_num)
    linear_combination h

/-- The upper bound on the function-field automorphism group of `X_Δ(26)`. -/
theorem field_bound : Nat.card (L ≃ₐ[ℂ] L) ≤ 12 := by
  obtain ⟨R, hRnd, hR, -, h3, himg⟩ := Lift.ncard_images_le_of_split branchZ 109
    branchZ_monic 0 6 13 [17, 37, 52, 56, 65, 72, 74, 78, 104] branch_nodup
    (by rw [branchZ_natDegree]; rfl) branchZ_roots
  rw [stab] at himg
  have hR' : ∀ z, discT phi z = 0 ↔ z ∈ R := fun z ↦ (branch_root_iff z).symm.trans (hR z)
  have hle := X38.Bidegree.card_le MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed genus_field poles_degree Yp Yp_mem Yp_independent Yp_quad
    u w Yp_one Yp_two adjoin_eq_top indep22 phi curve complete33 (by rw [lead_id]; norm_num)
    phi_ker R hRnd h3 hR'
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ 2 * (OpusFour.Mobius.images R).ncard := hle
    _ ≤ 2 * 6 := Nat.mul_le_mul_left 2 himg
    _ = 12 := by norm_num

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X_Δ(26)| = 12** for `Δ = {1, 5, 21, 25}`. -/
theorem card_aut : Nat.card (Aut H) = 12 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · have hc : Nat.card {u : Aut H // IsModular u} = 12 := Paper60.table1_modularAutomorphisms 5
    rw [← hc]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  have hc : Nat.card {u : Aut H // IsModular u} = 12 := Paper60.table1_modularAutomorphisms 5
  rw [hc, card_aut] at hlt
  exact lt_irrefl _ hlt

end

/-- **Table 1, row 5**: `X_Δ(26)` with `Δ = (entries 5).subgroup` has exactly `12` automorphisms,
and all of them are modular. -/
theorem table1_row5_full_aut :
    let r := NormalizerLean.Table1.entries (5 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 12 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  ⟨card_aut, all_modular⟩

end Paper60.OpusBases.T1R5

#print axioms Paper60.OpusBases.T1R5.field_bound
#print axioms Paper60.OpusBases.T1R5.table1_row5_full_aut
