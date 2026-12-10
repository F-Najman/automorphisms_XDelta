import Paper60.Level63Picard
import Paper60.Level63LiftElkies
import Paper60.AutomorphismTables

/-! Applying the lifting and counting results to the exceptional double cover. -/
namespace Paper60.Level63
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open MeromorphicFunction
noncomputable section

/-- On the actual base, the nonzero class of the double cover is fixed by the
order-twelve group in the Elkies tower. -/
theorem exists_class_fixed_by_elkies :
    ∃ D : WeilDivisor BaseCurve, WeilDivisor.degree D = 0 ∧
      (orderSystem BaseCurve).divisorClass D ≠ 0 ∧
      (orderSystem BaseCurve).divisorClass D + (orderSystem BaseCurve).divisorClass D = 0 ∧
      ∀ a ∈ elkiesBaseAction.range,
        (orderSystem BaseCurve).divisorClass (divisorPullback (baseAutMap a) D) =
          (orderSystem BaseCurve).divisorClass D := by
  obtain ⟨D, hd, hn, ht, h⟩ := cover_class_lifting
  exact ⟨D, hd, hn, ht, fun a ha =>
    (h a).1.mp ((mem_descentHom_range a).mp (elkiesBaseAction_le_liftable ha))⟩

/-- A faithful specialization with at most 96 automorphisms, and 96 distinct actual
automorphisms commuting with the diamond, give centrality and the exact upstairs order.
The projection to the base then has kernel of order two. -/
theorem central_and_order_of_distinct_descending {G : Type*} [Finite G]
    (sp : CoverAut ↪ G) (bound : Nat.card G ≤ 96) (lifts : Fin 96 ↪ descending) :
    (∀ a : CoverAut, Commute a deck) ∧ Nat.card CoverAut = 96 := by
  let : Finite CoverAut := Finite.of_injective _ sp.injective
  have lower : 96 ≤ Nat.card descending := by
    simpa using Nat.card_le_card_of_injective lifts lifts.injective
  have upper : Nat.card CoverAut ≤ 96 := (Nat.card_le_card_of_injective sp sp.injective).trans bound
  have inc : Nat.card descending ≤ Nat.card CoverAut :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have he : descending = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top]; omega)
  exact ⟨fun a => Subgroup.mem_centralizer_singleton_iff.mp
    (show a ∈ descending by rw [he]; exact Subgroup.mem_top _), by omega⟩

/-- If the base has at most 48 automorphisms, the same witnesses account for all
of them, so quotienting the upstairs centralizer by its deck kernel gives the full base. -/
theorem all_lift_of_distinct_descending (hb : Finite BaseAut) (hbase : Nat.card BaseAut ≤ 48)
    (lifts : Fin 96 ↪ descending) :
    Nat.card BaseAut = 48 ∧ ∀ a : BaseAut, Nonempty (CurveLifts a) := by
  have : Finite descending := Nat.finite_of_card_ne_zero (by
    rw [card_descending]
    exact Nat.mul_ne_zero (by decide) Nat.card_pos.ne')
  have lower : 96 ≤ Nat.card descending := by
    simpa using Nat.card_le_card_of_injective lifts lifts.injective
  rw [card_descending] at lower
  have inc : Nat.card descentHom.range ≤ Nat.card BaseAut :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have he : descentHom.range = ⊤ :=
    Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top]; omega)
  exact ⟨by omega, fun a => (mem_descentHom_range a).mp (he ▸ Subgroup.mem_top a)⟩

end
end Paper60.Level63
