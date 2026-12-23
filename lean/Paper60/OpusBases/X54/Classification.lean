import Paper60.OpusBases.X54.Model
import Paper60.Row30.Canonical
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.X0Batch.Modular

/-! # The full analytic automorphism group of X₀(54)

X₀(54) is the curve `t³(w³ − 8) + w³ + 1 = 0` on the quadric `y₀y₃ = y₁y₂` (`X54.Model`).
Every automorphism acts on the canonical coordinates projectively, so it preserves the ruling `w`,
acting on `w` by a Möbius map permuting the six roots of `(w³ + 1)(w³ − 8)`, or exchanges the two
rulings (`X54.ruling`). The exchanging automorphisms form at most one coset of the preserving ones
(`card_le_two_mul`). The roots reduce to six distinct roots modulo `19`, permuted by exactly six
Möbius maps over `𝔽₁₉` (`stab`), and at most three automorphisms fix `ℂ(w)` (`fixing_le`). So
`#Aut ≤ 2 · 3 · 6 = 36`, the number of modular automorphisms. -/

namespace Paper60.OpusBases.X54
open TauCeti TauCeti.RiemannSurface Paper60.Analytic Polynomial
open scoped IntermediateField

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The branch sextic `w⁶ − 7w³ − 8 = (w³ + 1)(w³ − 8)`. -/
def branchZ : ℤ[X] := X ^ 6 - C 7 * X ^ 3 - C 8

theorem branchZ_monic : branchZ.Monic := by
  unfold branchZ
  monicity!

theorem branchZ_natDegree : branchZ.natDegree = 6 := by
  unfold branchZ
  compute_degree!

theorem branchZ_roots :
    ∀ s ∈ ([2, 3, 8, 12, 14, 18] : List (ZMod 19)),
      (branchZ.map (Int.castRingHom (ZMod 19))).IsRoot s := by
  have h : ∀ s ∈ ([2, 3, 8, 12, 14, 18] : List (ZMod 19)), s ^ 6 - 7 * s ^ 3 - 8 = 0 := by
    decide +kernel
  intro s hs
  have := h s hs
  simp only [IsRoot, eval_map, branchZ, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  linear_combination this

theorem branch_nodup : ([2, 3, 8, 12, 14, 18] : List (ZMod 19)).Nodup := by decide

theorem stab : OpusFour.Mobius.stabCountF ([2, 3, 8, 12, 14, 18] : List (ZMod 19)) = 6 := by
  rw [← OpusFour.Sextics.stabCount_eq_stabCountF]
  decide +kernel

theorem branch_root_iff (z : ℂ) :
    (branchZ.map (Int.castRingHom ℂ)).IsRoot z ↔ z ^ 3 = 8 ∨ z ^ 3 = -1 := by
  simp only [IsRoot, eval_map, branchZ, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat,
    eq_intCast, Int.cast_ofNat]
  constructor
  · intro h
    have : (z ^ 3 - 8) * (z ^ 3 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · rintro (h | h) <;> rw [show z ^ 6 = (z ^ 3) ^ 2 by ring, h] <;> norm_num

local notation "ι" => algebraMap ℂ L54

/-- Every automorphism preserves the ruling `w` with a Möbius action on the roots, or maps
`ℂ(t)` onto `ℂ(w)`. -/
theorem dich (R : List ℂ) (hR : ∀ z, z ∈ R ↔ z ^ 3 = 8 ∨ z ^ 3 = -1) (σ : L54 ≃ₐ[ℂ] L54) :
    MobAct w transcendental_w R σ ∨ ℂ⟮σ t⟯ = ℂ⟮w⟯ := by
  obtain ⟨A, k, -, hk, hact⟩ := Row30.canonical_action_of_card_eq_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by simp [genus_field]) poles (by rw [poles_degree, genus_field]; norm_num) r r_mem
    r_independent σ
  have h0 := r_zero_ne
  have hl (i : Fin 4) : k * σ (r i) = ell (A i) t w * r 0 := by
    rw [← hact i, Fin.sum_univ_four, r_eq_one, r_eq_two, r_eq_three, ell]
    simp only [Algebra.smul_def]
    ring
  have hσ0 : σ (r 0) ≠ 0 := (map_ne_zero σ).mpr h0
  have hl0 : ell (A 0) t w ≠ 0 := by
    intro e
    have := hl 0
    rw [e, zero_mul] at this
    exact mul_ne_zero hk hσ0 this
  have hσt : σ t * ell (A 0) t w = ell (A 1) t w := by
    apply mul_right_cancel₀ h0
    rw [mul_assoc, ← hl 0, ← hl 1, r_eq_one, map_mul]
    ring
  have hσw : σ w * ell (A 0) t w = ell (A 2) t w := by
    apply mul_right_cancel₀ h0
    rw [mul_assoc, ← hl 0, ← hl 2, r_eq_two, map_mul]
    ring
  have hq : ell (A 0) t w * ell (A 3) t w = ell (A 1) t w * ell (A 2) t w := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h0)
    have e := congrArg σ r_quad
    rw [map_mul, map_mul] at e
    linear_combination (k ^ 2) * e - (r 0 * ell (A 3) t w) * hl 0 - (k * σ (r 0)) * hl 3 +
      (r 0 * ell (A 2) t w) * hl 1 + (k * σ (r 1)) * hl 2
  rcases ruling transcendental_w curve R hR σ A hl0 hσt hσw hq with h | ⟨a, b, c, d, hP, h⟩
  · exact Or.inl h
  · right
    have htt : Transcendental ℂ t :=
      X13ModelWork.SexticExtension.transcendental_of_notMem_range fun ⟨c, hc⟩ ↦
        t_not_mem transcendental_w curve (hc ▸ IntermediateField.algebraMap_mem _ c)
    have hst : Transcendental ℂ (σ t) := fun halg ↦
      htt ((isAlgebraic_algHom_iff (σ : L54 →ₐ[ℂ] L54) σ.injective).mp halg)
    exact adjoin_eq σ hst a b c d hP h

theorem adjoin_map_equiv (f : L54 ≃ₐ[ℂ] L54) (x : L54) :
    (ℂ⟮x⟯).map (f : L54 →ₐ[ℂ] L54) = ℂ⟮f x⟯ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rfl

/-- The upper bound on the function-field automorphism group of X₀(54). -/
theorem field_bound : Nat.card (L54 ≃ₐ[ℂ] L54) ≤ 36 := by
  obtain ⟨R, hRnd, hR, -, h3, himg⟩ := Lift.ncard_images_le_of_split branchZ 19 branchZ_monic
    2 3 8 [12, 14, 18] branch_nodup (by rw [branchZ_natDegree]; rfl) branchZ_roots
  rw [stab] at himg
  have hR' : ∀ z, z ∈ R ↔ z ^ 3 = 8 ∨ z ^ 3 = -1 := fun z ↦ (hR z).symm.trans (branch_root_iff z)
  have hcount := card_mobius_le w transcendental_w R hRnd h3
    (fixing_le transcendental_w curve adjoin_eq_top)
  have htwo := card_le_two_mul (G := L54 ≃ₐ[ℂ] L54) (MobAct w transcendental_w R)
    (fun σ ↦ ℂ⟮σ t⟯ = ℂ⟮w⟯) (dich R hR') (by
      intro g h hg hh
      have hρ : ℂ⟮(h⁻¹ * g) t⟯ = ℂ⟮t⟯ := by
        rw [AlgEquiv.mul_apply, ← adjoin_map_equiv, hg, ← hh, adjoin_map_equiv,
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rcases dich R hR' (h⁻¹ * g) with hP | hS
      · exact hP
      · exfalso
        apply t_not_mem transcendental_w curve
        rw [← hS, hρ]
        exact IntermediateField.mem_adjoin_simple_self ℂ t)
  calc Nat.card (L54 ≃ₐ[ℂ] L54) ≤ 2 * (3 * (OpusFour.Mobius.images R).ncard) :=
        htwo.trans (Nat.mul_le_mul_left 2 hcount)
    _ ≤ 2 * (3 * 6) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 3 himg)
    _ = 36 := by norm_num

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X₀(54)| = 36** on the compact analytic curve. -/
theorem card_aut : Nat.card (Aut H) = 36 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · rw [← X0Batch.modular54]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  rw [X0Batch.modular54, card_aut] at hlt
  exact lt_irrefl _ hlt

/-- **Section 8(a), level 54.** X₀(54) has genus four and exactly thirty-six analytic
automorphisms, all modular. -/
theorem full54 : X0Batch.Full 54 4 36 :=
  ⟨X0Batch.genus54, card_aut, all_modular⟩

end
end Paper60.OpusBases.X54

#print axioms Paper60.OpusBases.X54.full54
