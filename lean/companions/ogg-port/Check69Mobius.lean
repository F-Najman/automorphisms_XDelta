import Check69Deck
import Check69Signs
import Paper60.OpusBases.Branch

/-! # The quotient parameter and its three quadratic subfields -/
namespace Paper60.OpusBases.X69
open Model TauCeti TauCeti.RiemannSurface Polynomial
open X13ModelWork.SexticExtension
open scoped IntermediateField

noncomputable section
set_option maxHeartbeats 1500000

theorem mem_base_iff (x : L) : x ∈ K ↔ ∀ s ∈ deck, s x = x := by
  have := galois
  rw [deck_eq, ← IntermediateField.mem_fixedField_iff, IntermediateField.fixedField_fixingSubgroup]

theorem norm_mem {g : Aut69} (hg : g ∈ Subgroup.normalizer (deck : Set Aut69))
    {x : L} (hx : x ∈ K) : g x ∈ K := by
  apply (mem_base_iff _).mpr
  intro s hs
  have h := (Subgroup.mem_normalizer_iff.mp
    ((Subgroup.normalizer (deck : Set Aut69)).inv_mem hg) s).mp hs
  have e := (mem_base_iff x).mp hx _ h
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at e
  exact g.symm_apply_eq.mp e

theorem norm_iff {g : Aut69} (hg : g ∈ Subgroup.normalizer (deck : Set Aut69))
    (x : L) : g x ∈ K ↔ x ∈ K := by
  refine ⟨fun h => ?_, norm_mem hg⟩
  have hh := norm_mem ((Subgroup.normalizer (deck : Set Aut69)).inv_mem hg) h
  change g.symm (g x) ∈ K at hh
  rwa [g.symm_apply_apply] at hh

local notation "ι" => algebraMap ℂ L

theorem mobius {g : Aut69} (hg : g ∈ Subgroup.normalizer (deck : Set Aut69)) :
    ∃ a b c d : ℂ, a*d - b*c ≠ 0 ∧
      g t = (ι a * t + ι b) / (ι c * t + ι d) := by
  have hm := norm_mem hg (show t ∈ K from IntermediateField.mem_adjoin_simple_self _ _)
  have he : K.map g.toAlgHom = K := by
    apply le_antisymm
    · rw [K, IntermediateField.adjoin_map, Set.image_singleton]
      exact IntermediateField.adjoin_simple_le_iff.mpr hm
    · intro w hw
      exact ⟨g.symm w, norm_mem ((Subgroup.normalizer (deck : Set Aut69)).inv_mem hg) hw,
        g.apply_symm_apply w⟩
  let e := ratFuncEmb t transcendental_t
  have hrange : e.fieldRange = K := by
    ext w
    exact mem_range_ratFuncEmb_iff transcendental_t w
  obtain ⟨q,hq⟩ := (mem_range_ratFuncEmb_iff transcendental_t _).mpr hm
  have htop : ℂ⟮q⟯ = ⊤ := by
    apply IntermediateField.map_injective e
    rw [IntermediateField.adjoin_map, Set.image_singleton, show e q = g t from hq,
      IntermediateField.map_top, hrange, ← he, K, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  obtain ⟨a,b,c,d,hd,eq⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  refine ⟨a,b,c,d,hd,?_⟩
  rw [← hq, ← eq, RatFunc.mobiusOf_def, map_div₀, map_add, map_add, map_mul, map_mul,
      ratFuncEmb_X]
  simp only [← RatFunc.algebraMap_eq_C, AlgHom.commutes]

private theorem range_iff (x : L) : x ∈ Set.range (algebraMap K L) ↔ x ∈ K :=
  ⟨fun ⟨r, hr⟩ => hr ▸ r.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

theorem classes {w : L} (hw : w^2 ∈ K) (ho : w ∉ K) :
    w*v ∈ K ∨ w*z ∈ K ∨ w*(v*z) ∈ K := by
  have := galois
  let : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [degree_four]; decide)
  simpa only [range_iff] using Biquadratic.square_class degree_four field_result.1
    ((range_iff _).mpr v_sq_mem) ((range_iff _).mpr z_sq_mem)
    ((range_iff _).mpr hw) (mt (range_iff _).mp ho)

theorem denom_ne {a b c d : ℂ} (hd : a*d-b*c ≠ 0) : ι c * t + ι d ≠ 0 := by
  intro he
  apply transcendental_t
  exact ⟨C c * X + C d, Branch.den_ne_zero hd, by simpa using he⟩

end
end Paper60.OpusBases.X69

#print axioms Paper60.OpusBases.X69.mobius
#print axioms Paper60.OpusBases.X69.classes
