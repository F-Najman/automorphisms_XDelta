import Paper60.OpenAILevel16Work.QuadraticModel
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.Mobius

/-! Automorphisms of the meromorphic function field of X₁(16) act on its
rational subfield by fractional linear substitution. -/

namespace Paper60.OpenAILevel16Work.MobiusAction

open Model QuadraticModel
open Paper60.IndependentWork.X16Hyperelliptic (f16)
open Paper60.X13ModelWork.SexticExtension (mem_range_ratFuncEmb_iff)
open scoped IntermediateField

noncomputable section

variable {f g : F16curve} (hf : Extends16 f x16) (hg : Extends16 g y16)
  (σ : F16curve ≃ₐ[ℂ] F16curve)

theorem fieldRange_ratFuncTo : (ratFuncTo hf).fieldRange = ℂ⟮f⟯ := by
  ext z
  exact mem_range_ratFuncEmb_iff (x_transcendental hf) z

include hf in
theorem apply_mem_adjoin_x_iff (z : F16curve) : σ z ∈ ℂ⟮f⟯ ↔ z ∈ ℂ⟮f⟯ := by
  constructor
  · intro h
    rw [← map_adjoin_x hf σ] at h
    obtain ⟨w, hw, he⟩ := h
    rwa [← σ.injective he]
  · intro h
    rw [← map_adjoin_x hf σ]
    exact ⟨z, h, rfl⟩

/-- Every field automorphism acts on the degree-two coordinate by a Möbius map. -/
theorem exists_mobius :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ σ f = ratFuncTo hf (RatFunc.mobiusOf a b c d) := by
  have hx : σ f ∈ ℂ⟮f⟯ :=
    (apply_mem_adjoin_x_iff hf σ _).mpr (IntermediateField.mem_adjoin_simple_self ℂ f)
  rw [← fieldRange_ratFuncTo hf] at hx
  obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.mp hx
  have htop : ℂ⟮r⟯ = ⊤ := by
    apply IntermediateField.map_injective (ratFuncTo hf)
    rw [IntermediateField.adjoin_map, Set.image_singleton, hr, ← AlgHom.fieldRange_eq_map,
      fieldRange_ratFuncTo hf, ← map_adjoin_x hf σ, IntermediateField.adjoin_map,
      Set.image_singleton]
    rfl
  obtain ⟨a, b, c, d, hdet, hm⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  exact ⟨a, b, c, d, hdet, by rw [hm, hr]⟩

private theorem adjoin_eq_top_of_notMem {E : IntermediateField ℂ F16curve}
    (hdeg : Module.finrank E F16curve = 2) {z : F16curve} (hz : z ∉ E) : E⟮z⟯ = ⊤ := by
  let : IsSimpleOrder (IntermediateField E F16curve) :=
    IntermediateField.isSimpleOrder_of_finrank_prime E F16curve (by rw [hdeg]; decide)
  exact (eq_bot_or_eq_top _).resolve_left fun hb ↦ hz <| by
    obtain ⟨r, rfl⟩ := IntermediateField.adjoin_simple_eq_bot_iff.mp hb
    exact r.property

private theorem apply_eq_neg_of_ne_one {E : IntermediateField ℂ F16curve}
    (hdeg : Module.finrank E F16curve = 2) {z : F16curve} (hz : z ∉ E) (hz2 : z ^ 2 ∈ E)
    {τ : F16curve ≃ₐ[E] F16curve} (hτ : τ ≠ 1) : τ z = -z := by
  have hs : τ z ^ 2 = z ^ 2 := by
    rw [← map_pow]
    exact τ.commutes ⟨_, hz2⟩
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left fun he ↦ hτ ?_
  apply TauCeti.IntermediateField.algEquiv_ext_of_adjoin_eq_top (adjoin_eq_top_of_notMem hdeg hz)
  intro w hw
  rw [Set.mem_singleton_iff] at hw
  subst w
  exact he

/-- The image of the second coordinate is a rational-function multiple of that coordinate. -/
theorem exists_apply_y {g : F16curve} (hg : Extends16 g y16) :
    ∃ v : RatFunc ℂ, σ g = ratFuncTo hf v * g := by
  let E := ℂ⟮f⟯
  have hdeg : Module.finrank E F16curve = 2 := x_function_field_degree hf
  let : CharZero E := Algebra.charZero_of_charZero ℂ E
  let : Algebra.IsQuadraticExtension E F16curve := ⟨hdeg⟩
  have hy : g ∉ E := y_notMem_x_field hf hg
  have hy0 : g ≠ 0 := fun h ↦ hy (h ▸ E.zero_mem)
  have hy2 : g ^ 2 ∈ E := by
    rw [QuinticIdentity.quintic_identity hf hg]
    exact (f16 (⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩ : E)).property
  have hσy : σ g ∉ E := fun h ↦ hy ((apply_mem_adjoin_x_iff hf σ g).mp h)
  have hσy2 : σ g ^ 2 ∈ E := by
    rw [← map_pow]
    exact (apply_mem_adjoin_x_iff hf σ _).mpr hy2
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := E) (σ g / g)).mpr (by
    intro τ
    by_cases hτ : τ = 1
    · simp [hτ]
    rw [map_div₀, apply_eq_neg_of_ne_one hdeg hσy hσy2 hτ,
      apply_eq_neg_of_ne_one hdeg hy hy2 hτ, neg_div_neg_eq])
  have hr' : σ g / g ∈ (ratFuncTo hf).fieldRange := by
    rw [fieldRange_ratFuncTo hf, ← hr]
    exact r.property
  obtain ⟨v, hv⟩ := AlgHom.mem_fieldRange.mp hr'
  exact ⟨v, (eq_div_iff hy0).mp hv |>.symm⟩

end

end Paper60.OpenAILevel16Work.MobiusAction
