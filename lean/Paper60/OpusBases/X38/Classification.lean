import Paper60.OpusBases.X38.Complete
import Paper60.OpusBases.Lift
import Paper60.OpusFour.Sextics
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.X0Batch.Modular

/-! # The full analytic automorphism group of X₀(38)

X₀(38) is the curve `F'(u, w) = 0` of bidegree `(3, 3)` on the quadric `Y'₀Y'₃ = Y'₁Y'₂`
(`X38.Complete`). By `Bidegree.card_le` it has at most `2 · #(Möbius permutations of the branch
points of u)` automorphisms. The branch points are the twelve roots of the discriminant
`g = disc_w F'(u, ·)/108` (`branchZ`, `Split.disc_id`); they reduce to twelve distinct roots
modulo `59699`, permuted by exactly two Möbius maps over `𝔽₅₉₆₉₉` (`stab`). So `#Aut ≤ 2 · 2 = 4`,
the number of modular automorphisms. -/

namespace Paper60.OpusBases.X38
open TauCeti TauCeti.RiemannSurface Paper60.Analytic Polynomial
open Split
open Paper60.OpusBases.Genus4

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

local instance : Fact (Nat.Prime 59699) := ⟨by norm_num⟩

/-- The branch polynomial: the discriminant of `F'(u, ·)` divided by `108`. -/
def branchZ : ℤ[X] :=
  X ^ 12 - C 6 * X ^ 11 - C 78 * X ^ 10 + C 864 * X ^ 9 - C 243 * X ^ 8 - C 21492 * X ^ 7 +
    C 109296 * X ^ 6 - C 239760 * X ^ 5 + C 251991 * X ^ 4 - C 187110 * X ^ 3 + C 14094 * X ^ 2 -
    C 548208 * X + C 538731

theorem branchZ_monic : branchZ.Monic := by
  unfold branchZ
  monicity!

theorem branchZ_natDegree : branchZ.natDegree = 12 := by
  unfold branchZ
  compute_degree!

/-- The twelve roots of the branch polynomial modulo `59699`. -/
abbrev rootsP : List (ZMod 59699) :=
  [8193, 10189, 16976, 17007, 24929, 34173, 34785, 43346, 53036, 55884, 59688, 59693]

/-- The root check modulo `59699`, as a Boolean computation over the list of roots. (A
`∀ s ∈ rootsP` statement would be decided by enumerating all of `ZMod 59699`.) -/
theorem rootsP_all : rootsP.all (fun s ↦ decide
    (s ^ 12 - 6 * s ^ 11 - 78 * s ^ 10 + 864 * s ^ 9 - 243 * s ^ 8 - 21492 * s ^ 7 +
      109296 * s ^ 6 - 239760 * s ^ 5 + 251991 * s ^ 4 - 187110 * s ^ 3 + 14094 * s ^ 2 -
      548208 * s + 538731 = 0)) = true := by
  decide +kernel

theorem branchZ_roots :
    ∀ s ∈ rootsP, (branchZ.map (Int.castRingHom (ZMod 59699))).IsRoot s := by
  intro s hs
  have := of_decide_eq_true (List.all_eq_true.mp rootsP_all s hs)
  simp only [IsRoot, eval_map, branchZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  linear_combination this

theorem branch_nodup : rootsP.Nodup := by decide +kernel

theorem stab : OpusFour.Mobius.stabCountF rootsP = 2 := by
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
    linear_combination 108 * h
  · intro h
    apply mul_left_cancel₀ (show (108 : ℂ) ≠ 0 by norm_num)
    linear_combination h

/-- The upper bound on the function-field automorphism group of X₀(38). -/
theorem field_bound : Nat.card (L38 ≃ₐ[ℂ] L38) ≤ 4 := by
  obtain ⟨R, hRnd, hR, -, h3, himg⟩ := Lift.ncard_images_le_of_split branchZ 59699 branchZ_monic
    8193 10189 16976 [17007, 24929, 34173, 34785, 43346, 53036, 55884, 59688, 59693] branch_nodup
    (by rw [branchZ_natDegree]; rfl) branchZ_roots
  rw [stab] at himg
  have hR' : ∀ z, discT phi z = 0 ↔ z ∈ R := fun z ↦ (branch_root_iff z).symm.trans (hR z)
  have hle := Bidegree.card_le MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed genus_field poles_degree Yp Yp_mem Yp_independent Yp_quad
    u w Yp_one Yp_two adjoin_eq_top indep22 phi curve complete33 (by rw [lead_id]; norm_num)
    phi_ker R hRnd h3 hR'
  calc Nat.card (L38 ≃ₐ[ℂ] L38) ≤ 2 * (OpusFour.Mobius.images R).ncard := hle
    _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 himg
    _ = 4 := by norm_num

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X₀(38)| = 4** on the compact analytic curve. -/
theorem card_aut : Nat.card (Aut H) = 4 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← X0Batch.modular38]
    exact Finite.card_subtype_le _

theorem all_modular (v : Aut H) : IsModular v := by
  by_contra hv
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hv
  rw [X0Batch.modular38, card_aut] at hlt
  exact lt_irrefl _ hlt

/-- **Section 8(a), level 38.** X₀(38) has genus four and exactly four analytic automorphisms,
all modular. -/
theorem full38 : X0Batch.Full 38 4 4 :=
  ⟨X0Batch.genus38, card_aut, all_modular⟩

end
end Paper60.OpusBases.X38

#print axioms Paper60.OpusBases.X38.field_bound
#print axioms Paper60.OpusBases.X38.full38
