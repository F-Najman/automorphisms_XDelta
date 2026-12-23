import MFFunction
import MF82Fixed
import MF82DeckNormalizer
import CheckFourierForgetIff
import Paper60.ClaudeWork.DescentModular
import Theorems.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv

/-! Marked descent and modularity along the compact forgetful morphism. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.OggPort Paper60.OggHecke Paper60.MarkedCurve Paper60.Specialization

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
  (h : Δ ≤ Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)

local notation "B" d:max => ↥(xHFunctionFieldBar N d)

theorem genus_fixed (h : Δ ≤ Δ') :
    genusFF Qbar (IntermediateField.fixedField (Deck.group N Δ Δ')) = genusFF Qbar (B Δ') := by
  rw [Deck.fixedField_eq h]
  exact (genusFF_eq_of_algEquiv (fourierForget N h).equivFieldRange).symm

/-- Riemann–Hurwitz gives genus at least two on a cover of a base of genus at least two. -/
theorem genus_upstairs (h : Δ ≤ Δ') (hg : 2 ≤ genusFF Qbar (B Δ')) : 2 ≤ genusFF Qbar (B Δ) := by
  let f := fourierForget N h
  let := algebraAlong f
  have := isScalarTower_along f
  have hE : TauCeti.IsFunctionField Qbar (B Δ') := (intermediateFourierFieldGenerators N Δ').1
  have hL : TauCeti.IsFunctionField Qbar (B Δ) := (intermediateFourierFieldGenerators N Δ).1
  have : Algebra.IsAlgebraic (B Δ') (B Δ) := hE.isAlgebraic_of_isFunctionField hL
  have : Algebra.EssFiniteType Qbar (B Δ) := hL.essFiniteType
  have : Algebra.EssFiniteType (B Δ') (B Δ) := Algebra.EssFiniteType.of_comp Qbar _ _
  have : Module.Finite (B Δ') (B Δ) := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero (B Δ') := charZero_of_injective_ringHom (algebraMap Qbar (B Δ')).injective
  rw [Specialization.genusFF_eq_genus hE] at hg
  rw [Specialization.genusFF_eq_genus hL]
  have hHurwitz := TauCeti.hurwitz_genus_formula hE hL
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  rw [Module.finrank_self, Nat.cast_one, one_mul, one_mul] at hHurwitz
  have hdiff := TauCeti.Divisor.degree_different_nonneg Qbar (B Δ) hE
  have hpos : (0 : ℤ) < Module.finrank (B Δ') (B Δ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank (B Δ') (B Δ))
  change 2 ≤ TauCeti.genus Qbar (B Δ') at hg
  have hgpos : (0 : ℤ) < 2 * (TauCeti.genus Qbar (B Δ') : ℤ) - 2 := by omega
  have hm := mul_pos hpos hgpos
  nlinarith only [hHurwitz, hdiff, hm]

section Modularity
open TauCeti.RiemannSurface MeromorphicFunction
open Paper60.ClaudeWork.DescentModular

private theorem analytic_modular_iff
    {ι : Qbar →ₐ[ℚ] ℂ} {a : (B Δ) ≃ₐ[Qbar] (B Δ)} {u : Analytic.Aut (gammaDelta N Δ)}
    (hu : AnalyticAutDescends N Δ ι u a⁻¹) :
    IsFourierModular N Δ ι a ↔ Analytic.IsModular u := by
  constructor
  · rintro ⟨v,hv,hm⟩
    rwa [analyticAut_eq_of_common_descent N Δ ι hu hv]
  · exact fun h => ⟨u,hu,h⟩

private theorem meromorphic_pull {ι : Qbar →ₐ[ℚ] ℂ} {a : (B Δ) ≃ₐ[Qbar] (B Δ)}
    {u : Analytic.Aut (gammaDelta N Δ)} (hu : AnalyticAutDescends N Δ ι u a⁻¹)
    (f : B Δ) : fourierMeromorphic N Δ ι (a⁻¹ f) =
      comapAlgEquiv u (fourierMeromorphic N Δ ι f) :=
  (analyticFourierEquiv N Δ).symm_apply_eq.mpr (hu f)

/-- Lemma 5.2 on the marked curves. Only extension to the complex numbers is
needed, so this applies to any genera, including zero and one. -/
theorem lemma52 (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (ι : Qbar →ₐ[ℚ] ℂ) {u : CurveAut R} {v : CurveAut S} (hv : LiesOver h R S u v) :
    IsModular ι R u ↔ IsModular ι S v := by
  let a := pull R u
  let b := pull S v
  obtain ⟨U,hU⟩ := exists_analyticAutDescends N Δ ι a⁻¹
  obtain ⟨V,hV⟩ := exists_analyticAutDescends N Δ' ι b⁻¹
  change IsFourierModular N Δ ι a ↔ IsFourierModular N Δ' ι b
  rw [analytic_modular_iff hU,analytic_modular_iff hV]
  let π := ClaudeWork.DescentModular.forget h
  apply isModular_iff_of_descends hs h
  intro x
  have ha : ∀ f, a (fourierForget N h f) = fourierForget N h (b f) :=
    (liesOver_iff h R S u v).mp hv
  have hi (f : B Δ') : a⁻¹ (fourierForget N h f) = fourierForget N h (b⁻¹ f) := by
    apply a.symm_apply_eq.mpr
    rw [ha, show b (b⁻¹ f) = f from b.apply_symm_apply f]
  let P := comapₐ π π.holomorphic π.nonconstant
  have he : (comapAlgEquiv U).toAlgHom.comp P = P.comp (comapAlgEquiv V).toAlgHom := by
    apply fourierMeromorphic_ext N ι
    intro f
    change comapAlgEquiv U (P (fourierMeromorphic N Δ' ι f)) =
      P (comapAlgEquiv V (fourierMeromorphic N Δ' ι f))
    unfold P
    rw [← fourierMeromorphic_forget N ι h π (forget_ofQuotient h), ← meromorphic_pull hU,
      ← meromorphic_pull hV, hi, fourierMeromorphic_forget N ι h π (forget_ofQuotient h)]
  have : CompactSpace (Analytic.Curve (gammaDelta N Δ')) :=
    (gammaDelta N Δ').isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  by_contra hn
  obtain ⟨f,hf⟩ := exists_apply_ne_apply_of_ne hn
  exact hf (congrArg (fun t : MeromorphicFunction (Analytic.Curve (gammaDelta N Δ)) => t x)
    (DFunLike.congr_fun he f))

#print axioms lemma52
end Modularity

/-- The deck subgroup consists exactly of the automorphisms that lie over the identity. -/
theorem mem_diamondsOver_iff_liesOver_one (u : CurveAut R) :
    u ∈ diamondsOver R Δ' ↔ LiesOver h R S u 1 := by
  change (pull R u)⁻¹ ∈ Deck.group N Δ Δ' ↔ _
  have h1 : pull S (1 : CurveAut S) = 1 := by
    have he := (pushMulEquiv S).map_one
    change (pull S (1 : CurveAut S))⁻¹ = 1 at he
    simpa only [inv_eq_one] using he
  rw [inv_mem_iff, ← Deck.fixingSubgroup_eq h, IntermediateField.mem_fixingSubgroup_iff,
    liesOver_iff h R S, h1]
  constructor
  · intro hu x
    exact hu _ ⟨x,rfl⟩
  · rintro hu _ ⟨x,rfl⟩
    exact hu x

/-- On the marked curves the deck group is the quotient of the level subgroups. -/
def diamondsOverQuotientEquiv (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (Δ' ⧸ Δ.subgroupOf Δ') ≃* diamondsOver R Δ' :=
  let f := (pushMulEquiv R).toMonoidHom
  let D := Deck.group N Δ Δ'
  (Deck.quotientEquiv hs).trans
    (MulEquiv.ofBijective (f.subgroupComap D)
      (⟨MonoidHom.subgroupComap_injective f D (pushMulEquiv R).injective,
        MonoidHom.subgroupComap_surjective f D (pushMulEquiv R).surjective⟩)).symm

/-- A normal deck group gives unique descent on the marked curves. -/
theorem descent_of_normal (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (ι : Qbar →ₐ[ℚ] ℂ)
    (hn : (Deck.group N Δ Δ').Normal) : DescentConclusion h R S ι := by
  have hdesc (u : CurveAut R) : ∃! v : CurveAut S, LiesOver h R S u v := by
    have ha : pull R u ∈ Subgroup.normalizer (↑(Deck.group N Δ Δ') :
        Set (B Δ ≃ₐ[Qbar] B Δ)) :=
      (Subgroup.normalizer_eq_top_iff.mpr hn).symm ▸ Subgroup.mem_top _
    obtain ⟨b,hb,huniq⟩ := (Deck.mem_normalizer_iff_existsUnique h (pull R u)).mp ha
    refine ⟨(pullEquiv S).symm b, (liesOver_iff h R S _ _).mpr ?_, fun v hv => ?_⟩
    · change ∀ x, pull R u (fourierForget N h x) = fourierForget N h ((pullEquiv S)
        ((pullEquiv S).symm b) x)
      rw [Equiv.apply_symm_apply]
      exact hb
    · apply (pullEquiv S).injective
      rw [Equiv.apply_symm_apply]
      exact huniq _ ((liesOver_iff h R S _ _).mp hv)
  exact ⟨hn.comap (pushMulEquiv R).toMonoidHom, hdesc,
    fun hm u => by
      obtain ⟨v,hv,-⟩ := hdesc u
      exact (lemma52 h R S hs ι hv).mpr (hm v)⟩

#print axioms genus_fixed
#print axioms genus_upstairs
#print axioms mem_diamondsOver_iff_liesOver_one
#print axioms diamondsOverQuotientEquiv
#print axioms descent_of_normal

end
end Paper60.Forget
