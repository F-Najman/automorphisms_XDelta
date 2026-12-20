import Check69Biquadratic
import Check69Squares
import Check69Group

/-! The sign changes have order four on the actual meromorphic field. -/
namespace Paper60.OpusBases.X69
open Model TauCeti TauCeti.RiemannSurface Polynomial
open scoped IntermediateField

noncomputable section
set_option maxHeartbeats 600000
local instance : CompactSpace (Analytic.Curve H) :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType (Analytic.Curve H) :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
local instance : FiniteDimensional K L :=
  (MeromorphicFunction.isFunctionField (X := Analytic.Curve H)).finiteDimensional_adjoin
    transcendental_t
private theorem poly_mem (P : ℂ[X]) : aeval t P ∈ K := by
  have hh := (aeval (IntermediateField.AdjoinSimple.gen ℂ t) P).property
  simpa only [IntermediateField.AdjoinSimple.coe_aeval_gen_apply] using hh

theorem v_sq_mem : v^2 ∈ K := v_sq.symm ▸ poly_mem A
theorem z_sq_mem : z^2 ∈ K := z_sq.symm ▸ poly_mem B

private theorem in_base (x : L) : x ∈ Set.range (algebraMap K L) ↔ x ∈ K :=
  ⟨fun ⟨r, hr⟩ => hr ▸ r.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

theorem field_result :
    K⟮v⟯ ⊔ K⟮z⟯ = ⊤ ∧ Module.finrank K L = 4 ∧ IsGalois K L := by
  apply Biquadratic.full deg_v deg_z degree_le_four
  · exact mt (in_base _).mp v_out
  · exact mt (in_base _).mp z_out
  · exact mt (in_base _).mp vz_out
  · exact (in_base _).mpr v_sq_mem
  · exact (in_base _).mpr z_sq_mem

theorem degree_four : Module.finrank K L = 4 := field_result.2.1
theorem galois : IsGalois K L := field_result.2.2

theorem deck_eq : deck = K.fixingSubgroup := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg x hx
    let F : IntermediateField ℂ L :=
      (AlgHom.equalizer (g : L →ₐ[ℂ] L) (AlgHom.id ℂ L)).toIntermediateField fun y hy => by
        simp only [AlgHom.mem_equalizer, map_inv₀] at hy ⊢
        rw [hy]
    have hs : K ≤ F := IntermediateField.adjoin_simple_le_iff.mpr hg
    exact hs hx
  · intro h
    exact h t (IntermediateField.mem_adjoin_simple_self _ _)

theorem deck_card : Nat.card deck = 4 := by
  have := galois
  rw [deck_eq, Nat.card_congr (IntermediateField.fixingSubgroupEquiv K).toEquiv,
    IsGalois.card_aut_eq_finrank, degree_four]

end
end Paper60.OpusBases.X69

#print axioms Paper60.OpusBases.X69.degree_four
#print axioms Paper60.OpusBases.X69.deck_card
