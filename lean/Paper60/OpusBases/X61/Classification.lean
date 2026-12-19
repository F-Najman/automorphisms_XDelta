import Paper60.OpusBases.X61.Complete
import Paper60.OpusBases.Lift
import Paper60.OpusFour.Sextics
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.X0Batch.Modular

/-! # The full analytic automorphism group of X₀(61)

X₀(61) is the curve `F'(u, w) = 0` of bidegree `(3, 3)` on the quadric `Y'₀Y'₃ = Y'₁Y'₂`
(`X61.Complete`). By `X38.Bidegree.card_le` it has at most `2 · #(Möbius permutations of the
branch points of u)` automorphisms. The branch points are the twelve roots of the discriminant
`G = disc_w F'(u, ·)/(−320)` (`branchZ`, `Split.disc_id`); they reduce to twelve distinct roots
modulo `p = 3112295429`, permuted by exactly one Möbius map over `𝔽_p` (`stab`). So
`#Aut ≤ 2 · 1 = 2`, the number of modular automorphisms. -/

namespace Paper60.OpusBases.X61
open TauCeti TauCeti.RiemannSurface Paper60.Analytic Polynomial
open Split
open Paper60.OpusBases.Genus4

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

set_option maxRecDepth 100000 in
local instance : Fact (Nat.Prime 3112295429) := ⟨by norm_num⟩

/-- The branch polynomial: the discriminant of `F'(u, ·)` divided by `−320`. -/
def branchZ : ℤ[X] :=
  X ^ 12 - C 304 * X ^ 11 - C 2130 * X ^ 10 + C 346800 * X ^ 9 + C 7926375 * X ^ 8 +
    C 62740000 * X ^ 7 + C 189062500 * X ^ 6 - C 418500000 * X ^ 5 - C 5622890625 * X ^ 4 -
    C 29093750000 * X ^ 3 - C 80019531250 * X ^ 2 - C 103906250000 * X - C 49365234375

theorem branchZ_monic : branchZ.Monic := by
  unfold branchZ
  monicity!

theorem branchZ_natDegree : branchZ.natDegree = 12 := by
  unfold branchZ
  compute_degree!

/-- The twelve roots of the branch polynomial modulo `3112295429`. -/
abbrev rootsP : List (ZMod 3112295429) :=
  [417660522, 958086156, 1239491956, 1396579418, 1805224586, 1856723983, 1910309649, 2319971203,
   2367169567, 2404581983, 2479269160, 2631000124]

/-- The root check modulo `3112295429`, as a Boolean computation over the list of roots. -/
theorem rootsP_all : rootsP.all (fun s ↦ decide
    (s ^ 12 - 304 * s ^ 11 - 2130 * s ^ 10 + 346800 * s ^ 9 + 7926375 * s ^ 8 + 62740000 * s ^ 7 +
      189062500 * s ^ 6 - 418500000 * s ^ 5 - 5622890625 * s ^ 4 - 29093750000 * s ^ 3 -
      80019531250 * s ^ 2 - 103906250000 * s - 49365234375 = 0)) = true := by
  decide +kernel

theorem branchZ_roots :
    ∀ s ∈ rootsP, (branchZ.map (Int.castRingHom (ZMod 3112295429))).IsRoot s := by
  intro s hs
  have := of_decide_eq_true (List.all_eq_true.mp rootsP_all s hs)
  simp only [IsRoot, eval_map, branchZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  linear_combination this

theorem branch_nodup : rootsP.Nodup := by decide +kernel

theorem stab : OpusFour.Mobius.stabCountF rootsP = 1 := by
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
    linear_combination (-320) * h
  · intro h
    apply mul_left_cancel₀ (show (-320 : ℂ) ≠ 0 by norm_num)
    linear_combination h

/-- The upper bound on the function-field automorphism group of X₀(61). -/
theorem field_bound : Nat.card (L61 ≃ₐ[ℂ] L61) ≤ 2 := by
  obtain ⟨R, hRnd, hR, -, h3, himg⟩ := Lift.ncard_images_le_of_split branchZ 3112295429
    branchZ_monic 417660522 958086156 1239491956
    [1396579418, 1805224586, 1856723983, 1910309649, 2319971203, 2367169567, 2404581983,
      2479269160, 2631000124] branch_nodup (by rw [branchZ_natDegree]; rfl) branchZ_roots
  rw [stab] at himg
  have hR' : ∀ z, discT phi z = 0 ↔ z ∈ R := fun z ↦ (branch_root_iff z).symm.trans (hR z)
  have hle := X38.Bidegree.card_le MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed genus_field poles_degree Yp Yp_mem Yp_independent Yp_quad
    u w Yp_one Yp_two adjoin_eq_top indep22 phi curve complete33 (by rw [lead_id]; norm_num)
    phi_ker R hRnd h3 hR'
  calc Nat.card (L61 ≃ₐ[ℂ] L61) ≤ 2 * (OpusFour.Mobius.images R).ncard := hle
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 himg
    _ = 2 := by norm_num

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X₀(61)| = 2** on the compact analytic curve. -/
theorem card_aut : Nat.card (Aut H) = 2 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← X0Batch.modular61]
    exact Finite.card_subtype_le _

theorem all_modular (v : Aut H) : IsModular v := by
  by_contra hv
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hv
  rw [X0Batch.modular61, card_aut] at hlt
  exact lt_irrefl _ hlt

/-- **Section 8(a), level 61.** X₀(61) has genus four and exactly two analytic automorphisms,
all modular. -/
theorem full61 : X0Batch.Full 61 4 2 :=
  ⟨X0Batch.genus61, card_aut, all_modular⟩

end
end Paper60.OpusBases.X61

#print axioms Paper60.OpusBases.X61.field_bound
#print axioms Paper60.OpusBases.X61.full61
