import Paper60.Level63BaseStructure
import Paper60.Level63Elkies

/-! Proposition 9.1 of Hexagon 2611.00443v1 in its literal form, with X₀(63) as a single type.

Let X = X_{Δ₆₃}(63), Y = X₀(63) and δ the nontrivial diamond on X. Then
`Aut(X) ⧸ ⟨δ⟩ ≃* Aut(Y)` (`quotientZpowersDeckEquivBaseAut`), this group is S₄ × C₂
(`quotientZpowersDeck_mulEquiv`, `baseAut_mulEquiv`), and exactly 24 of the 48 automorphisms of Y
are modular (`gamma0_63_modularAut_count'`, `card_nonmodular_baseAut`).

The statements and proofs below were suggested by the adversarial statement review of 2026-12-03
(`review/2026-12-03-adversarial.md`, findings S1, S2 and W1). -/

namespace Paper60.Level63

open scoped Pointwise

/-- Every automorphism of the cover descends, since the deck is central. -/
noncomputable def descentHomTop : CoverAut →* BaseAut where
  toFun u := descentHom ⟨u, Subgroup.mem_centralizer_singleton_iff.mpr (deck_central u)⟩
  map_one' := by
    change descentHom ⟨1, _⟩ = 1
    exact descentHom.map_one
  map_mul' u v := by
    change descentHom ⟨u * v, _⟩ = descentHom ⟨u, _⟩ * descentHom ⟨v, _⟩
    exact descentHom.map_mul ⟨u, _⟩ ⟨v, _⟩

theorem descentHomTop_apply (u : CoverAut) (x : CoverCurve) :
    level63Forgetful (u x) = descentHomTop u (level63Forgetful x) :=
  descentHom_apply ⟨u, Subgroup.mem_centralizer_singleton_iff.mpr (deck_central u)⟩ x

theorem descentHomTop_surjective : Function.Surjective descentHomTop := by
  intro a
  obtain ⟨⟨u, hu⟩, rfl⟩ := (mem_descentHom_range a).mpr (all_baseAut_lift a)
  exact ⟨u, rfl⟩

theorem deck_mem_ker_descentHomTop : deck ∈ descentHomTop.ker := by
  rw [MonoidHom.mem_ker]
  exact descentHom_eq_of_lifts _ 1 (fun x => deck_over x)

theorem ker_descentHomTop : descentHomTop.ker = Subgroup.zpowers deck := by
  symm
  have hfin : Finite descentHomTop.ker := by
    have : Finite CoverAut := Nat.finite_of_card_ne_zero (by rw [card_coverAut_eq_96]; decide)
    infer_instance
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr deck_mem_ker_descentHomTop)
  have h2 : orderOf deck = 2 := orderOf_eq_prime deck_squared deck_ne_one
  rw [Nat.card_zpowers, h2]
  -- the kernel of the descent has two elements: it is in bijection with `descentHom.ker`
  have e : descentHomTop.ker ≃ descentHom.ker :=
    { toFun := fun u => ⟨⟨u.val, Subgroup.mem_centralizer_singleton_iff.mpr (deck_central u.val)⟩,
        u.property⟩
      invFun := fun u => ⟨u.val.val, u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_descentHom_ker]

instance zpowersDeck_normal : (Subgroup.zpowers deck).Normal :=
  ker_descentHomTop ▸ descentHomTop.normal_ker

/-- **Proposition 9.1**, literal form: `Aut(X_{Δ₆₃}(63)) ⧸ ⟨δ⟩ ≅ Aut(X₀(63))`. -/
noncomputable def quotientZpowersDeckEquivBaseAut :
    CoverAut ⧸ Subgroup.zpowers deck ≃* BaseAut :=
  (QuotientGroup.quotientMulEquivOfEq ker_descentHomTop.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective descentHomTop descentHomTop_surjective)

/-- `Aut(X_{Δ₆₃}(63)) ⧸ ⟨δ⟩ ≅ S₄ × C₂`, combining with `baseAut_mulEquiv`. -/
theorem quotientZpowersDeck_mulEquiv :
    Nonempty ((CoverAut ⧸ Subgroup.zpowers deck) ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) :=
  ⟨quotientZpowersDeckEquivBaseAut.trans baseAut_mulEquiv.some⟩

end Paper60.Level63

namespace Paper60

/-- `gamma0_63_modularAut_count` for `Gamma0 63` itself (the type of `Level63.BaseAut`):
X₀(63) has exactly 24 modular automorphisms. -/
theorem gamma0_63_modularAut_count' :
    Nat.card {u : Level63.BaseAut // Analytic.IsModular u} = 24 := by
  have h := gamma0_63_modularAut_count
  rw [gammaDelta_top] at h
  exact h

theorem exists_nonmodular_baseAut : ∃ u : Level63.BaseAut, ¬ Analytic.IsModular u := by
  have h := exists_nonmodular_gamma0_63
  rw [gammaDelta_top] at h
  exact h

/-- Exactly 24 of the 48 automorphisms of `X₀(63)` are not modular (Elkies: the modular automorphisms
have index 2). -/
theorem card_nonmodular_baseAut : Nat.card {u : Level63.BaseAut // ¬ Analytic.IsModular u} = 24 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun u : Level63.BaseAut ↦ Analytic.IsModular u))
  rw [Nat.card_sum, gamma0_63_modularAut_count', Level63.card_baseAut_eq_48] at h
  omega

end Paper60

namespace Paper60

/-! The exceptional pairs of Theorem 1.1, without `HEq`. -/

theorem isExceptionalLevel_37_iff (Δ : Subgroup (ZMod 37)ˣ) :
    IsExceptionalLevel 37 Δ ↔ Δ = ⊤ ∨ Δ = delta37 := by
  rw [isExceptionalLevel_iff]
  simp

theorem isExceptionalLevel_63_iff (Δ : Subgroup (ZMod 63)ˣ) :
    IsExceptionalLevel 63 Δ ↔ Δ = ⊤ ∨ Δ = delta63 := by
  rw [isExceptionalLevel_iff]
  simp

theorem isExceptionalLevel_108_iff (Δ : Subgroup (ZMod 108)ˣ) :
    IsExceptionalLevel 108 Δ ↔ Δ = ⊤ := by
  rw [isExceptionalLevel_iff]
  simp

theorem not_isExceptionalLevel {N : ℕ} (Δ : Subgroup (ZMod N)ˣ) (h37 : N ≠ 37) (h63 : N ≠ 63)
    (h108 : N ≠ 108) : ¬ IsExceptionalLevel N Δ := by
  rw [isExceptionalLevel_iff]
  omega

end Paper60
