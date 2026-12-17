import Paper60.OpusBases.T1R4.Complete
import Paper60.OpusBases.Lift
import Paper60.OpusFour.Sextics
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismTables

/-! # Table 1, row 4: `X_Δ(26)`, `Δ = {1, 3, 9, 17, 23, 25}`, has exactly 8 automorphisms

`X_Δ(26)` is the curve `F'(u, w) = 0` of bidegree `(3, 3)` on the quadric `Y'₀Y'₃ = Y'₁Y'₂`
(`T1R4.Complete`). By `X38.Bidegree.card_le` it has at most `2 · #(Möbius permutations of the
branch points of u)` automorphisms. The discriminant is `disc_w F'(u, ·) = −588 · A(u) · B(u)²`
(`Split.disc_id`) with `A = u(u + 21)(u² + 7u − 147)` (simple branch points) and
`B = u⁴ + 36u³ + 504u² + 3969u + 27783` (total ramification); the branch points are the eight roots
of `G = A · B` (`branchZ`). They reduce to eight distinct roots modulo `43`, permuted by exactly
four Möbius maps over `𝔽₄₃` (`stab`). So `#Aut ≤ 2 · 4 = 8`, the number of modular automorphisms
(`Paper60.table1_modularAutomorphisms 4`). -/

namespace Paper60.OpusBases.T1R4
open TauCeti TauCeti.RiemannSurface Paper60.Analytic Polynomial
open Split
open Paper60.OpusBases.Genus4

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

local instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩

/-- The branch polynomial `G = A · B`. -/
def branchZ : ℤ[X] :=
  Polynomial.X ^ 8 + C 64 * Polynomial.X ^ 7 + C 1512 * Polynomial.X ^ 6 +
    C 14994 * Polynomial.X ^ 5 + C 27783 * Polynomial.X ^ 4 - C 777924 * Polynomial.X ^ 3 -
    C 12252303 * Polynomial.X ^ 2 - C 85766121 * Polynomial.X

theorem branchZ_monic : branchZ.Monic := by
  unfold branchZ
  monicity!

theorem branchZ_natDegree : branchZ.natDegree = 8 := by
  unfold branchZ
  compute_degree!

/-- The eight roots of the branch polynomial modulo `43`. -/
abbrev rootsP : List (ZMod 43) := [0, 1, 2, 3, 10, 22, 34, 36]

/-- The root check modulo `43`, as a Boolean computation over the list of roots. -/
theorem rootsP_all : rootsP.all (fun s ↦ decide
    (s ^ 8 + 64 * s ^ 7 + 1512 * s ^ 6 + 14994 * s ^ 5 + 27783 * s ^ 4 - 777924 * s ^ 3 -
      12252303 * s ^ 2 - 85766121 * s = 0)) = true := by
  decide +kernel

theorem branchZ_roots :
    ∀ s ∈ rootsP, (branchZ.map (Int.castRingHom (ZMod 43))).IsRoot s := by
  intro s hs
  have := of_decide_eq_true (List.all_eq_true.mp rootsP_all s hs)
  simp only [IsRoot, eval_map, branchZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  linear_combination this

theorem branch_nodup : rootsP.Nodup := by decide +kernel

theorem stab : OpusFour.Mobius.stabCountF rootsP = 4 := by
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
    linear_combination (-588 * (27783 + 3969 * z + 504 * z ^ 2 + 36 * z ^ 3 + 1 * z ^ 4)) * h
  · intro h
    have h' : (-3087 * z + 28 * z ^ 3 + 1 * z ^ 4) *
        (27783 + 3969 * z + 504 * z ^ 2 + 36 * z ^ 3 + 1 * z ^ 4) ^ 2 = 0 := by
      linear_combination h / (-588)
    rcases mul_eq_zero.mp h' with h1 | h1
    · linear_combination (27783 + 3969 * z + 504 * z ^ 2 + 36 * z ^ 3 + 1 * z ^ 4) * h1
    · have h2 := (pow_eq_zero_iff two_ne_zero).mp h1
      linear_combination (-3087 * z + 28 * z ^ 3 + 1 * z ^ 4) * h2

/-- The upper bound on the function-field automorphism group of `X_Δ(26)`. -/
theorem field_bound : Nat.card (L ≃ₐ[ℂ] L) ≤ 8 := by
  obtain ⟨R, hRnd, hR, -, h3, himg⟩ := Lift.ncard_images_le_of_split branchZ 43
    branchZ_monic 0 1 2 [3, 10, 22, 34, 36] branch_nodup (by rw [branchZ_natDegree]; rfl)
    branchZ_roots
  rw [stab] at himg
  have hR' : ∀ z, discT phi z = 0 ↔ z ∈ R := fun z ↦ (branch_root_iff z).symm.trans (hR z)
  have hle := X38.Bidegree.card_le MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed genus_field poles_degree Yp Yp_mem Yp_independent Yp_quad
    u w Yp_one Yp_two adjoin_eq_top indep22 phi curve complete33 (by rw [lead_id]; norm_num)
    phi_ker R hRnd h3 hR'
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ 2 * (OpusFour.Mobius.images R).ncard := hle
    _ ≤ 2 * 4 := Nat.mul_le_mul_left 2 himg
    _ = 8 := by norm_num

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X_Δ(26)| = 8** for `Δ = {1, 3, 9, 17, 23, 25}`. -/
theorem card_aut : Nat.card (Aut H) = 8 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · have hc : Nat.card {u : Aut H // IsModular u} = 8 := Paper60.table1_modularAutomorphisms 4
    rw [← hc]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  have hc : Nat.card {u : Aut H // IsModular u} = 8 := Paper60.table1_modularAutomorphisms 4
  rw [hc, card_aut] at hlt
  exact lt_irrefl _ hlt

end

/-- **Table 1, row 4**: `X_Δ(26)` with `Δ = (entries 4).subgroup` has exactly `8` automorphisms,
and all of them are modular. -/
theorem table1_row4_full_aut :
    let r := NormalizerLean.Table1.entries (4 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  ⟨card_aut, all_modular⟩

end Paper60.OpusBases.T1R4

#print axioms Paper60.OpusBases.T1R4.field_bound
#print axioms Paper60.OpusBases.T1R4.table1_row4_full_aut
