import Paper60.X0Aut.Grid96.Degree
import Paper60.X0Aut.Grid96.Pencil
import TauCeti.FieldTheory.RatFunc.Mobius

/-! Any automorphism of order three acts on both rulings by Möbius transformations. -/
namespace Paper60.X0Aut.Grid96
open TauCeti TauCeti.RiemannSurface MeromorphicFunction Module
open X13ModelWork.SexticExtension
open scoped IntermediateField
noncomputable section
set_option maxHeartbeats 1500000
local instance : CompactSpace XX :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType XX :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

abbrev Aut := K ≃ₐ[ℂ] K

private theorem alternative (σ : Aut) (E : IntermediateField ℂ K) (hd : 4 ≤ finrank E K)
    (u : Fin 3 → K) (hu : ∀ i, r i ∈ Submodule.span E (Set.range u)) :
    σ x ∈ E ∨ σ y ∈ E := by
  obtain ⟨A,k,_,hk,ha⟩ := Row30.canonical_action_of_card_eq_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [g9]; rfl) poles (by rw [poles_degree,g9]; norm_num) r r_mem r_independent σ
  have ht : ℂ⟮σ x, σ y⟯ = ⊤ := by
    have e := congrArg (IntermediateField.map σ.toAlgHom) generated
    rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton] at e
    apply top_unique
    intro z _
    obtain ⟨v,hv⟩ := σ.surjective z
    exact (show z ∈ (⊤ : IntermediateField ℂ K).map σ.toAlgHom from
      ⟨v,trivial,hv⟩) |> fun hz => e.symm ▸ hz
  let W := Submodule.span E (Set.range u)
  have hw : finrank E W ≤ 3 := finrank_range_le_card u
  apply pencil_alternative ht hd (mul_ne_zero hk ((map_ne_zero σ).mpr h0)) W hw
  intro i j hi hj
  let t : Fin 9 := ⟨3*i+j, by omega⟩
  have he : r t = r 0 * x^i * y^j := by
    rw [grid t, show t.val / 3 = i by dsimp [t]; omega, show t.val % 3 = j by dsimp [t]; omega]
  have hv : k * σ (r t) ∈ W := by
    rw [← ha t]
    exact W.sum_mem fun l _ => W.smul_mem (algebraMap ℂ E (A t l)) (hu l)
  simpa only [he, map_mul, map_pow, mul_assoc] using hv

theorem alt_x (σ : Aut) : σ x ∈ ℂ⟮x⟯ ∨ σ y ∈ ℂ⟮x⟯ := by
  let u (j : Fin 3) := r 0 * y^j.val
  apply alternative σ _ degree_x u
  intro i
  have hx := IntermediateField.mem_adjoin_simple_self ℂ x
  have h := (Submodule.span ℂ⟮x⟯ (Set.range u)).smul_mem
    (⟨x^(i.val / 3), pow_mem hx _⟩ : ℂ⟮x⟯)
    (Submodule.subset_span (Set.mem_range_self (f := u) ⟨i.val%3,by omega⟩))
  rw [grid i]
  change x^(i.val / 3) * (r 0 * y^(i.val % 3)) ∈ _ at h
  rwa [← mul_assoc, mul_comm _ (r 0)] at h

theorem alt_y (σ : Aut) : σ y ∈ ℂ⟮y⟯ ∨ σ x ∈ ℂ⟮y⟯ := by
  let u (j : Fin 3) := r 0 * x^j.val
  apply Or.symm
  apply alternative σ _ degree_y u
  intro i
  have hy := IntermediateField.mem_adjoin_simple_self ℂ y
  have h := (Submodule.span ℂ⟮y⟯ (Set.range u)).smul_mem
    (⟨y^(i.val % 3), pow_mem hy _⟩ : ℂ⟮y⟯)
    (Submodule.subset_span (Set.mem_range_self (f := u) ⟨i.val/3,by omega⟩))
  rw [grid i]
  change y^(i.val % 3) * (r 0 * x^(i.val / 3)) ∈ _ at h
  rwa [mul_comm] at h

theorem not_both (E : IntermediateField ℂ K) (hd : 4 ≤ finrank E K) (hx : x ∈ E) (hy : y ∈ E) :
    False := by
  have h : E = ⊤ := by
    apply top_unique
    rw [← generated, IntermediateField.adjoin_le_iff]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  subst E
  rw [show finrank (⊤ : IntermediateField ℂ K) K = 1 from
    IntermediateField.finrank_eq_one_iff_eq_top.mpr rfl] at hd
  omega

private theorem move (σ : Aut) {u v w : K} (hu : σ u ∈ ℂ⟮v⟯) (hw : w ∈ ℂ⟮u⟯) :
    σ w ∈ ℂ⟮v⟯ := by
  have hm : σ w ∈ ℂ⟮u⟯.map σ.toAlgHom := ⟨w, hw, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  exact IntermediateField.adjoin_simple_le_iff.mpr hu hm

theorem cube_apply {σ : Aut} (hc : σ^3 = 1) (z : K) : σ (σ (σ z)) = z := by
  have he := DFunLike.congr_fun hc z
  rw [pow_succ, sq] at he
  exact he

private theorem keep (σ : Aut) (hc : σ^3 = 1) {u v : K}
    (hne : v ∉ ℂ⟮u⟯) (hu : σ u ∈ ℂ⟮u⟯ ∨ σ v ∈ ℂ⟮u⟯)
    (hv : σ v ∈ ℂ⟮v⟯ ∨ σ u ∈ ℂ⟮v⟯) : σ u ∈ ℂ⟮u⟯ := by
  rcases hu with h|h
  · exact h
  rcases hv with e|e
  · exact (hne (by simpa only [cube_apply hc] using move σ h (move σ e e))).elim
  · have hs : (σ*σ) u ∈ ℂ⟮u⟯ := move σ h e
    have he := move (σ*σ) hs hs
    simpa only [AlgEquiv.mul_apply, cube_apply hc] using he

theorem mobius {σ : Aut} (hc : σ^3 = 1) {z : K} (ht : Transcendental ℂ z)
    (hm : σ z ∈ ℂ⟮z⟯) :
    ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
      σ z = (algebraMap ℂ K a * z + algebraMap ℂ K b) /
        (algebraMap ℂ K c * z + algebraMap ℂ K d) := by
  have he : ℂ⟮z⟯.map σ.toAlgHom = ℂ⟮z⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact IntermediateField.adjoin_simple_le_iff.mpr hm
    · exact IntermediateField.adjoin_simple_le_iff.mpr ⟨_, move σ hm hm, cube_apply hc z⟩
  let e := ratFuncEmb z ht
  have hrange : e.fieldRange = ℂ⟮z⟯ := by
    ext w
    exact mem_range_ratFuncEmb_iff ht w
  obtain ⟨q,hq⟩ := (mem_range_ratFuncEmb_iff ht _).mpr hm
  have htop : ℂ⟮q⟯ = ⊤ := by
    apply IntermediateField.map_injective e
    rw [IntermediateField.adjoin_map, Set.image_singleton, show e q = σ z from hq,
      IntermediateField.map_top, hrange, ← he, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  obtain ⟨a,b,c,d,hd,eq⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  refine ⟨a,b,c,d,hd,?_⟩
  rw [← hq, ← eq, RatFunc.mobiusOf_def, map_div₀, map_add, map_add, map_mul, map_mul,
      ratFuncEmb_X]
  simp only [← RatFunc.algebraMap_eq_C, AlgHom.commutes]

theorem keep_x {σ : Aut} (hc : σ^3 = 1) : σ x ∈ ℂ⟮x⟯ :=
  keep σ hc (fun h => not_both _ degree_x (IntermediateField.mem_adjoin_simple_self _ _) h)
    (alt_x σ) (alt_y σ)
theorem keep_y {σ : Aut} (hc : σ^3 = 1) : σ y ∈ ℂ⟮y⟯ :=
  keep σ hc (fun h => not_both _ degree_y h (IntermediateField.mem_adjoin_simple_self _ _))
    (alt_y σ) (alt_x σ)

end
end Paper60.X0Aut.Grid96
