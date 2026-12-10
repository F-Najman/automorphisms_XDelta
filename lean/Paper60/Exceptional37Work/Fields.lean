import Paper60.Exceptional37Work.Cover
import Paper60.Exceptional37Work.Lifting
import Paper60.Level63LiftComparison
import Paper60.ModularAutomorphisms
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The function fields of the diamond cover `X_Δ₃₇(37) → X₀(37)`: it is a cyclic Kummer
extension of degree three, and every place of the base has `ord` divisible by three on the
radicand. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Subgroup.CompactifiedQuotient
open scoped Manifold IntermediateField MatrixGroups

abbrev CoverCurve := Analytic.Curve H
abbrev BaseCurve := Analytic.Curve G

noncomputable instance : CompactSpace CoverCurve :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : CompactSpace BaseCurve :=
  G.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

abbrev BaseField := MeromorphicFunction BaseCurve
abbrev CoverField := MeromorphicFunction CoverCurve

/-- The embedding `ℂ(X₀(37)) → ℂ(X_Δ(37))` induced by the forgetful map. -/
noncomputable def pullback : BaseField →ₐ[ℂ] CoverField :=
  comapₐ forgetful forgetful.holomorphic forgetful.nonconstant

noncomputable instance pullbackAlgebra : Algebra BaseField CoverField :=
  pullback.toRingHom.toAlgebra

instance : IsScalarTower ℂ BaseField CoverField :=
  .of_algebraMap_eq fun c => (pullback.commutes c).symm

theorem algebraMap_eq (f : BaseField) : algebraMap BaseField CoverField f = pullback f := rfl

theorem finrank_coverField : Module.finrank BaseField CoverField = 3 :=
  (finrank_meromorphicFunction_eq_degree forgetful rfl).trans forgetful_degree

instance : FiniteDimensional BaseField CoverField :=
  Module.finite_of_finrank_pos (by rw [finrank_coverField]; norm_num)

theorem order_pullback(x : CoverCurve) (f : BaseField) :
    order x (pullback f) = order (forgetful x) f := by
  simpa only [pullback, comapₐ_apply, order_apply, forgetful_unramified,
    Nat.cast_one, mul_one] using
    meromorphicOrderAt_finitePart_comap forgetful forgetful.holomorphic
      forgetful.nonconstant f x

/-- The radicand of a cube-root presentation has `ord` divisible by three at every place. -/
theorem cube_ord (kd : Kummer BaseField CoverField) (P : Place ℂ BaseField) :
    ∃ n : ℤ, P.ord kd.h = 3 * n := by
  obtain ⟨y, rfl⟩ : ∃ y, place y = P := ⟨placeEquiv.symm P, place_placeEquiv_symm P⟩
  obtain ⟨x, rfl⟩ := forgetful.surjective y
  have hs := kd.w_ne
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((order x).ne_top_iff.mpr hs)
  have ho : order x (pullback kd.h) = order (forgetful x) kd.h := order_pullback x _
  have hsq : kd.w * kd.w * kd.w = pullback kd.h := by
    rw [← algebraMap_eq, ← kd.pow_eq]; ring
  have h1 : (((place (forgetful x)).ord kd.h : ℤ) : WithTop ℤ) = order (forgetful x) kd.h :=
    coe_ord_place _ kd.h_ne
  have h2 : order (forgetful x) kd.h = ((n + n + n : ℤ) : WithTop ℤ) := by
    rw [← ho, ← hsq, AddValuation.map_mul, AddValuation.map_mul, ← hn]
    norm_cast
  have h3 : (place (forgetful x)).ord kd.h = n + n + n := by
    have := h1.trans h2
    exact_mod_cast this
  exact ⟨n, by omega⟩

/-! ### Deck transformations -/

theorem diamond_over {g : PSL(2, ℝ)} (hg : g ∈ GR) (x : CoverCurve) :
    forgetful (Analytic.normalizerAut (H := H) ⟨g, GR_le_normalizer hg⟩ x) = forgetful x := by
  have hH := Subgroup.conjAct_pointwise_smul_eq_self (GR_le_normalizer hg)
  have hG := Subgroup.conjAct_pointwise_smul_eq_self (GR.le_normalizer hg)
  change Subgroup.compactifiedQuotientMap cover_le (Subgroup.compactifiedQuotientConj hH x) = _
  rw [Subgroup.compactifiedQuotientMap_compactifiedQuotientConj hH hG cover_le cover_le,
    Subgroup.compactifiedQuotientConj_of_mem hg hG]
  rfl

theorem card_quotient : Nat.card (GR ⧸ HR.subgroupOf GR) = 3 := by
  rw [← Subgroup.index_eq_card]; exact projectiveRelIndex

noncomputable instance : Finite (GR ⧸ HR.subgroupOf GR) :=
  Nat.finite_of_card_ne_zero (by rw [card_quotient]; norm_num)

noncomputable def quotientEquiv : GR ⧸ HR.subgroupOf GR ≃ Fin 3 :=
  Finite.equivFinOfCardEq card_quotient

/-- Representatives of the three cosets of `Γ_Δ` in `Γ₀(37)`. -/
noncomputable def rep (i : Fin 3) : GR :=
  Function.surjInv (QuotientGroup.mk_surjective (s := HR.subgroupOf GR)) (quotientEquiv.symm i)

theorem rep_mk (i : Fin 3) :
    (QuotientGroup.mk (rep i) : GR ⧸ HR.subgroupOf GR) = quotientEquiv.symm i :=
  Function.surjInv_eq _ _

theorem rep_injective : Function.Injective rep := by
  intro i j h
  have := congrArg (fun a : GR => (QuotientGroup.mk a : GR ⧸ HR.subgroupOf GR)) h
  simp only [rep_mk] at this
  exact quotientEquiv.symm.injective this

/-- The diamond automorphism attached to an element of `Γ₀(37)`. -/
noncomputable def diamond (g : GR) : Analytic.Aut H :=
  Analytic.normalizerAut (H := H) ⟨g, GR_le_normalizer g.2⟩

theorem diamond_eq_iff {a b : GR} :
    diamond a = diamond b ↔
      (QuotientGroup.mk a : GR ⧸ HR.subgroupOf GR) = QuotientGroup.mk b := by
  constructor
  · intro h
    have := (Analytic.normalizerAut_eq_iff H).mp h
    rw [QuotientGroup.eq] at this ⊢
    exact this
  · intro h
    apply (Analytic.normalizerAut_eq_iff H).mpr
    rw [QuotientGroup.eq] at h ⊢
    exact h

theorem diamond_over' (g : GR) (x : CoverCurve) : forgetful (diamond g x) = forgetful x :=
  diamond_over g.2 x

noncomputable def deckAut (g : GR) : CoverField ≃ₐ[BaseField] CoverField :=
  AlgEquiv.ofRingEquiv
    (f := (MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)
      (diamond g)).toRingEquiv)
    (fun f => by
      apply MeromorphicFunction.ext
      intro x
      exact congrArg f (diamond_over' g x))

theorem deckAut_injective : Function.Injective (fun i : Fin 3 => deckAut (rep i)) := by
  intro i j h
  have h1 : MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve) (diamond (rep i)) =
      MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve) (diamond (rep j)) := by
    ext f : 1
    exact congrArg (fun e : CoverField ≃ₐ[BaseField] CoverField => e f) h
  have h2 := (MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)).injective h1
  have h3 := diamond_eq_iff.mp h2
  apply quotientEquiv.symm.injective
  rw [← rep_mk i, ← rep_mk j]
  exact h3

theorem isGalois_cover : IsGalois BaseField CoverField := by
  haveI : FiniteDimensional BaseField CoverField :=
    Module.finite_of_finrank_pos (by rw [finrank_coverField]; norm_num)
  apply IsGalois.of_card_aut_eq_finrank
  have hge : 3 ≤ Nat.card (CoverField ≃ₐ[BaseField] CoverField) := by
    have := Nat.card_le_card_of_injective _ deckAut_injective
    simpa using this
  have hle : Nat.card (CoverField ≃ₐ[BaseField] CoverField) ≤ 3 := by
    have := AlgEquiv.card_le (F := BaseField) (K := CoverField)
    rw [finrank_coverField] at this
    rwa [← Nat.card_eq_fintype_card] at this
  rw [finrank_coverField]; omega

theorem nonempty_kummer : Nonempty (Kummer BaseField CoverField) := by
  haveI : FiniteDimensional BaseField CoverField :=
    Module.finite_of_finrank_pos (by rw [finrank_coverField]; norm_num)
  haveI := isGalois_cover
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : IsCyclic (CoverField ≃ₐ[BaseField] CoverField) :=
    isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, finrank_coverField])
  have hK : (primitiveRoots (Module.finrank BaseField CoverField) BaseField).Nonempty := by
    rw [finrank_coverField]
    refine ⟨algebraMap ℂ BaseField (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))), ?_⟩
    rw [mem_primitiveRoots (by norm_num)]
    exact (Complex.isPrimitiveRoot_exp 3 (by norm_num)).map_of_injective
      (algebraMap ℂ BaseField).injective
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic BaseField CoverField hK
  rw [finrank_coverField] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h0 : α = 0 := by
      have : α ^ 3 = 0 := by rw [← ha]; simp
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have hbot : (⊤ : IntermediateField BaseField CoverField) = ⊥ := by
      rw [← hα, h0]
      exact IntermediateField.adjoin_simple_eq_bot_iff.mpr (zero_mem _)
    have h1 := congrArg (fun E : IntermediateField BaseField CoverField =>
      Module.finrank BaseField E) hbot
    simp only [IntermediateField.finrank_top', IntermediateField.finrank_bot,
      finrank_coverField] at h1
    omega
  exact ⟨⟨α, a, ha0, finrank_coverField, ha.symm, hα⟩⟩

#print axioms cube_ord
#print axioms isGalois_cover
#print axioms nonempty_kummer
#print axioms deckAut_injective

end Level37
end Paper60
