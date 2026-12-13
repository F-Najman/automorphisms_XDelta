import Paper60.ClaudeWork.DescentModular
import Paper60.Exceptional37Work.Cover
import Paper60.Level63LiftComparison
import Paper60.ModularAutomorphisms
import NormalizerLean.Defs
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

/-! # Descent of meromorphic functions for Remark 9.3

For the natural map of compact complex curves, the invariant functions under
the projective diamond action are exactly the pullbacks. The relative index
counts both the deck transformations and the degree of the field extension.
This argument works for any inclusion of diamond subgroups. -/

noncomputable section

namespace Paper60.Yang37.Descent

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Analytic ClaudeWork.DescentModular
open scoped MatrixGroups Manifold UpperHalfPlane

variable {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ}

abbrev Γ (D : Subgroup (ZMod N)ˣ) := projectiveGroup (gammaDelta N D)
abbrev X (D : Subgroup (ZMod N)ˣ) := Curve (gammaDelta N D)
abbrev K (D : Subgroup (ZMod N)ˣ) := MeromorphicFunction (X D)

local instance compact (D : Subgroup (ZMod N)ˣ) : CompactSpace (X D) :=
  (gammaDelta N D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

def deck (D : Subgroup (ZMod N)ˣ) (g : Γ E) : Analytic.Aut (gammaDelta N D) :=
  normalizerAut ⟨g, Level37.map_le_normalizer N D
    (Subgroup.map_mono (gammaDelta_le_gamma0 N E) g.property)⟩

theorem deck_over (h : D ≤ E) (g : Γ E) (x : X D) :
    forget h (deck D g x) = forget h x := by
  have hn := Level37.map_le_normalizer N D
    (Subgroup.map_mono (gammaDelta_le_gamma0 N E) g.property)
  have hD := Subgroup.conjAct_pointwise_smul_eq_self hn
  have hE := Subgroup.conjAct_pointwise_smul_eq_self ((Γ E).le_normalizer g.property)
  change Subgroup.compactifiedQuotientMap (projectiveGroup_mono h)
    (Subgroup.compactifiedQuotientConj hD x) = _
  rw [Subgroup.compactifiedQuotientMap_compactifiedQuotientConj hD hE
    (projectiveGroup_mono h) (projectiveGroup_mono h),
    Subgroup.compactifiedQuotientConj_of_mem g.property hE]
  rfl

theorem exists_pullback (h : D ≤ E) (f : K D)
    (hf : ∀ (g : Γ E) (x : X D), f (deck D g x) = f x) :
    ∃ a : K E, comapₐ (forget h) (forget h).holomorphic (forget h).nonconstant a = f := by
  let π := forget h
  let : Algebra (K E) (K D) := (comapₐ π π.holomorphic π.nonconstant).toRingHom.toAlgebra
  have hrank : Module.finrank (K E) (K D) = degree π :=
    finrank_meromorphicFunction_eq_degree π rfl
  let : FiniteDimensional (K E) (K D) :=
    Module.finite_of_finrank_pos (hrank.symm ▸ degree_pos π)
  let Q := Γ E ⧸ (Γ D).subgroupOf (Γ E)
  have hcard : Nat.card Q = degree π := by
    let := isFiniteRelIndex h
    change Nat.card (Γ E ⧸ (Γ D).subgroupOf (Γ E)) =
      degree (Subgroup.compactifiedQuotientMap (projectiveGroup_mono h))
    rw [Subgroup.degree_compactifiedQuotientMap, ← Subgroup.index_eq_card]
  let : Finite Q := Nat.finite_of_card_ne_zero (hcard.symm ▸ (degree_pos π).ne')
  let σ : Q → (K D ≃ₐ[K E] K D) := fun q =>
    AlgEquiv.ofRingEquiv (f := (MeromorphicComparison.comapEquiv
      (X := X D) (Y := X D) (deck D q.out)).toRingEquiv) (fun a =>
        MeromorphicFunction.ext (fun x => congrArg a (deck_over h q.out x)))
  have hi : Function.Injective σ := by
    intro a b hab
    have hc : MeromorphicComparison.comapEquiv (X := X D) (Y := X D) (deck D a.out) =
        MeromorphicComparison.comapEquiv (X := X D) (Y := X D) (deck D b.out) := by
      ext t : 1
      exact congrArg (fun e : K D ≃ₐ[K E] K D => e t) hab
    have he := (normalizerAut_eq_iff (gammaDelta N D)).mp
      ((MeromorphicComparison.comapEquiv (X := X D) (Y := X D)).injective hc)
    rw [QuotientGroup.eq] at he
    refine (Quotient.out_eq a).symm.trans (Eq.trans ?_ (Quotient.out_eq b))
    rw [QuotientGroup.eq]
    exact he
  have hc : Nat.card (K D ≃ₐ[K E] K D) = Module.finrank (K E) (K D) := by
    refine le_antisymm ?_ ?_
    · rw [Nat.card_eq_fintype_card]
      exact AlgEquiv.card_le
    · rw [hrank, ← hcard]
      exact Nat.card_le_card_of_injective σ hi
  have : IsGalois (K E) (K D) := by apply IsGalois.of_card_aut_eq_finrank; exact hc
  have hs := ((Nat.bijective_iff_injective_and_card σ).mpr
    ⟨hi, hcard.trans (hrank.symm.trans hc.symm)⟩).surjective
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K E) f).mpr
  intro u
  obtain ⟨q, rfl⟩ := hs u
  exact MeromorphicFunction.ext (hf q.out)

open TauCeti.AlgebraicGeometry WeilDivisor
open scoped OnePoint

/-- An automorphism preserving the divisor of a function preserves the function
itself if it fixes a point where the function is finite and nonzero. -/
theorem invariant_of_fixed (f : K D) (hf : f ≠ 0) (u : Analytic.Aut (gammaDelta N D))
    (hu : ∀ x, order (u x) f = order x f) (p : X D) (hp : u p = p)
    (hp' : order p f = 0) : ∀ x, f (u x) = f x := by
  let t := comapAlgEquiv u f
  have ht (x : X D) : order x t = order x f := by
    have H := meromorphicOrderAt_finitePart_comap u (u.mdifferentiable (by simp))
      (show ∃ x y, u x ≠ u y from by
        have := ChartedSpace.perfectSpace (H := ℂ) (X := X D)
        have := PerfectSpace.nontrivial (X D)
        obtain ⟨x, y, h⟩ := exists_pair_ne (X D)
        exact ⟨x, y, u.injective.ne h⟩) f x
    rw [aut_localMultiplicity, Nat.cast_one, mul_one] at H
    exact H.trans (hu x)
  have hc : ∀ x, (t / f) x ≠ ∞ := by
    intro x
    apply order_nonneg_iff.mp
    have hr := congrArg (order x) (div_mul_cancel₀ t hf)
    rw [AddValuation.map_mul, ht] at hr
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((order x).ne_top_iff.mpr hf)
    rw [← hn] at hr
    apply le_of_eq
    exact WithTop.add_right_cancel (show (n : WithTop ℤ) ≠ ⊤ from WithTop.coe_ne_top) ((zero_add _).trans hr.symm)
  obtain ⟨c, h⟩ := exists_algebraMap_eq_of_forall_ne_infty hc
  have hmul := (eq_div_iff hf).mp h
  obtain ⟨h0, hinf⟩ := order_eq_zero_iff.mp hp'
  obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp hinf
  have hb0 : b ≠ 0 := by rintro rfl; exact h0 hb.symm
  have he := mul_apply_of_eq_coe (congrFun (coe_algebraMap c) p) hb.symm
  rw [hmul] at he
  change f (u p) = _ at he
  rw [hp, ← hb] at he
  have hc1 : c = 1 := mul_right_cancel₀ hb0
    ((OnePoint.coe_injective he.symm).trans (one_mul b).symm)
  rw [hc1, map_one, one_mul] at hmul
  exact fun x => congrArg (fun a : K D => a x) hmul.symm

/-- A principal pullback of a divisor descends whenever the witnessing
meromorphic function is invariant under every diamond in the cover. -/
theorem class_zero_of_invariant (h : D ≤ E) (A : WeilDivisor (X E)) (f : K D) (hf : f ≠ 0)
    (hdiv : (orderSystem (X D)).principalDivisor (Additive.ofMul (Units.mk0 f hf)) =
      divisorPullback (forget h) A)
    (hinv : ∀ (g : Γ E) (x : X D), f (deck D g x) = f x) :
    (orderSystem (X E)).divisorClass A = 0 := by
  obtain ⟨a, ha⟩ := exists_pullback h f hinv
  have ha0 : a ≠ 0 := fun h0 => hf (ha.symm.trans (by rw [h0, map_zero]))
  let v := Units.mk0 a ha0
  apply (orderSystem (X E)).divisorClass_eq_zero_iff.mpr
  refine ⟨Additive.ofMul v, ?_⟩
  have hm : Units.map (comapₐ (forget h) (forget h).holomorphic
      (forget h).nonconstant).toMonoidHom v = Units.mk0 f hf := Units.ext ha
  have he := principalDivisor_comap (forget h) v
  rw [hm, hdiv] at he
  apply WeilDivisor.ext
  intro y
  obtain ⟨x, rfl⟩ := forget_surjective h y
  have hx := congrArg (fun B => coeff B x) he.symm
  simp only [coeff_divisorPullback] at hx
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (localMultiplicity_pos (forget h) x).ne') hx

end Paper60.Yang37.Descent
