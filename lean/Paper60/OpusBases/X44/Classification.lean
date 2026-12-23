import Paper60.OpusBases.X44.Complete
import Paper60.OpusBases.Lift
import Paper60.OpusFour.Sextics
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.X0Batch.Modular

/-! # The full analytic automorphism group of X₀(44)

X₀(44) is the curve `F'(u, w) = 0` of bidegree `(3, 3)` on the quadric `Y'₀Y'₃ = Y'₁Y'₂`
(`X44.Complete`). By `X38.Bidegree.card_le` it has at most `2 · #(Möbius permutations of the
branch points of u)` automorphisms. The branch points are the twelve roots of the discriminant
`g = disc_w F'(u, ·)/548864` (`branchZ`, `Split.disc_id`); they reduce to twelve distinct roots
modulo `617`, permuted by exactly six Möbius maps over `𝔽₆₁₇` (`stab`). So `#Aut ≤ 2 · 6 = 12`,
the number of modular automorphisms. -/

namespace Paper60.OpusBases.X44
open TauCeti TauCeti.RiemannSurface Paper60.Analytic Polynomial
open Split
open Paper60.OpusBases.Genus4

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

local instance : Fact (Nat.Prime 617) := ⟨by norm_num⟩

/-- The branch polynomial: the discriminant of `F'(u, ·)` divided by `548864`. -/
def branchZ : ℤ[X] :=
  X ^ 12 - C 48 * X ^ 11 + C 74236 * X ^ 10 + C 6176864 * X ^ 9 + C 458362812 * X ^ 8 -
    C 23214091392 * X ^ 7 - C 35470486811104 * X ^ 6 + C 208416112517376 * X ^ 5 +
    C 36946097946049008 * X ^ 4 - C 4469992994543504128 * X ^ 3 +
    C 482317441777516820416 * X ^ 2 + C 2799878867791505585664 * X +
    C 523694009896502857251904

theorem branchZ_monic : branchZ.Monic := by
  unfold branchZ
  monicity!

theorem branchZ_natDegree : branchZ.natDegree = 12 := by
  unfold branchZ
  compute_degree!

/-- The twelve roots of the branch polynomial modulo `617`. -/
abbrev rootsP : List (ZMod 617) :=
  [1, 23, 53, 110, 113, 173, 270, 277, 278, 342, 349, 527]

/-- The root check modulo `617`, as a Boolean computation over the list of roots. -/
theorem rootsP_all : rootsP.all (fun s ↦ decide
    (s ^ 12 - 48 * s ^ 11 + 74236 * s ^ 10 + 6176864 * s ^ 9 + 458362812 * s ^ 8 -
      23214091392 * s ^ 7 - 35470486811104 * s ^ 6 + 208416112517376 * s ^ 5 +
      36946097946049008 * s ^ 4 - 4469992994543504128 * s ^ 3 +
      482317441777516820416 * s ^ 2 + 2799878867791505585664 * s +
      523694009896502857251904 = 0)) = true := by
  decide +kernel

theorem branchZ_roots :
    ∀ s ∈ rootsP, (branchZ.map (Int.castRingHom (ZMod 617))).IsRoot s := by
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
    linear_combination 548864 * h
  · intro h
    apply mul_left_cancel₀ (show (548864 : ℂ) ≠ 0 by norm_num)
    linear_combination h

/-- The upper bound on the function-field automorphism group of X₀(44). -/
theorem field_bound : Nat.card (L44 ≃ₐ[ℂ] L44) ≤ 12 := by
  obtain ⟨R, hRnd, hR, -, h3, himg⟩ := Lift.ncard_images_le_of_split branchZ 617 branchZ_monic
    1 23 53 [110, 113, 173, 270, 277, 278, 342, 349, 527] branch_nodup
    (by rw [branchZ_natDegree]; rfl) branchZ_roots
  rw [stab] at himg
  have hR' : ∀ z, discT phi z = 0 ↔ z ∈ R := fun z ↦ (branch_root_iff z).symm.trans (hR z)
  have hle := X38.Bidegree.card_le MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed genus_field poles_degree Yp Yp_mem Yp_independent Yp_quad
    u w Yp_one Yp_two adjoin_eq_top indep22 phi curve complete33 (by rw [lead_id]; norm_num)
    phi_ker R hRnd h3 hR'
  calc Nat.card (L44 ≃ₐ[ℂ] L44) ≤ 2 * (OpusFour.Mobius.images R).ncard := hle
    _ ≤ 2 * 6 := Nat.mul_le_mul_left 2 himg
    _ = 12 := by norm_num

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X₀(44)| = 12** on the compact analytic curve. -/
theorem card_aut : Nat.card (Aut H) = 12 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← X0Batch.modular44]
    exact Finite.card_subtype_le _

theorem all_modular (v : Aut H) : IsModular v := by
  by_contra hv
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hv
  rw [X0Batch.modular44, card_aut] at hlt
  exact lt_irrefl _ hlt

/-- **Section 8(a), level 44.** X₀(44) has genus four and exactly twelve analytic automorphisms,
all modular. -/
theorem full44 : X0Batch.Full 44 4 12 :=
  ⟨X0Batch.genus44, card_aut, all_modular⟩

end
end Paper60.OpusBases.X44

#print axioms Paper60.OpusBases.X44.field_bound
#print axioms Paper60.OpusBases.X44.full44
