import CorollaryX1Genus
import CorollaryFourierDescent
import CheckCyclotomicDiamondTwist

/-! # Corollary 1.2 on the Fourier field over the algebraic closure of ℚ

The subgroup in the conclusion is the image of the existing arithmetic
diamond action. The Atkin–Lehner representatives act by inverse pullback.
No genus hypothesis on the base of the forgetful map is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open ClaudeWork.CorollaryX1 NormalizerLean ModularCurve
open scoped MatrixGroups

noncomputable section
local notation "Qb" => AlgebraicClosure ℚ
local notation "Fa" n:max d:max => xHFunctionFieldBar n d
local notation "Ga" n:max d:max => (Fa n d ≃ₐ[Qb] Fa n d)

variable (N : ℕ) [NeZero N] (ι : Qb →ₐ[ℚ] ℂ)

private theorem analytic_diamonds_iff (u : X1Aut N) :
    u ∈ x1Diamonds N ↔ ∃ γ : CongruenceSubgroup.Gamma0 N,
      analyticDiamond N (pmOne N) γ = u := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    change g.val ∈ Gamma0R N at hg
    obtain ⟨γ,hγ,he⟩ := hg
    refine ⟨⟨γ,hγ⟩, ?_⟩
    rcases g with ⟨g,hg⟩
    change _ = g at he
    subst g
    rfl
  · rintro ⟨γ,rfl⟩
    let x := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ.val
    have hx : x ∈ Gamma0R N := ⟨γ.val, γ.property, rfl⟩
    exact ⟨⟨x, Gamma0R_le_normG_pmGamma1R' N hx⟩, hx, rfl⟩

/-- Identify the diamond subgroup with the native arithmetic operators,
using the lower-right residue of each integral matrix. -/
theorem x1_fourier_diamonds (hg : 2 ≤ Analytic.genus (gammaDelta N (pmOne N))) :
    (x1Diamonds N).map (fourierAutEquiv N (pmOne N) ι hg).symm.toMonoidHom =
      (arithmeticDiamond N (pmOne N)).range := by
  let e := fourierAutEquiv N (pmOne N) ι hg
  ext a
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨γ,rfl⟩ := (analytic_diamonds_iff N u).mp hu
    exact ⟨gamma0UnitMap N γ, e.eq_symm_apply.mpr (fourierAutEquiv_diamond N _ ι hg γ)⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨γ,rfl⟩ := IndependentWork.GenusEnumeration.gamma0UnitMap_surjective N d
    refine ⟨analyticDiamond N (pmOne N) γ, (analytic_diamonds_iff N _).mpr ⟨γ,rfl⟩, ?_⟩
    exact e.symm_apply_eq.mpr (fourierAutEquiv_diamond N _ ι hg γ).symm

/-- The arithmetic automorphism corresponding to each representative. -/
def fourierAtkinLehner (hn : N = 13 ∨ 16 ≤ N) (w : X1AtkinLehnerSystem N) :
    X1ExactDivisor N → Ga N (pmOne N) :=
  (fourierAutEquiv N _ ι ((genus_x1_iff N).mpr hn)).symm ∘ (x1RealAction N) ∘ w.val

structure FourierX1Conclusion (hn : N = 13 ∨ 16 ≤ N) : Prop where
  card_aut : Nat.card (Ga N (pmOne N)) = 2 ^ N.primeFactors.card * (N.totient / 2)
  diamonds_normal : (arithmeticDiamond N (pmOne N)).range.Normal
  atkinLehner_exists : Nonempty (X1AtkinLehnerSystem N)
  generated : ∀ w : X1AtkinLehnerSystem N,
    Subgroup.closure (Set.range (arithmeticDiamond N (pmOne N)) ∪
      Set.range (fourierAtkinLehner N ι hn w)) = ⊤
  modular_descends : ∀ a : Ga N (pmOne N), IsFourierModular N (pmOne N) ι a ∧
    ∃! b : Ga N ⊤, IsFourierModular N ⊤ ι b ∧
      ∀ f : Fa N ⊤, a (fourierForget N le_top f) = fourierForget N le_top (b f)

/-- All four assertions of Corollary 1.2, including the arithmetic
forgetful map even when X₀(N) has genus zero or one. -/
theorem fourierX1_of_analytic (hc : X1AutomorphismConclusion N)
    (hn : N = 13 ∨ 16 ≤ N) : FourierX1Conclusion N ι hn := by
  have hg := (genus_x1_iff N).mpr hn
  let e := fourierAutEquiv N (pmOne N) ι hg
  refine ⟨(card_fourierAut_eq_analytic N _ hg).trans hc.card_aut, ?_, hc.atkinLehner_exists, ?_, ?_⟩
  · rw [← x1_fourier_diamonds N ι hg]
    exact hc.diamonds_normal.map e.symm.toMonoidHom e.symm.surjective
  · intro w
    have ht := congrArg (Subgroup.map e.symm.toMonoidHom) (hc.generated w)
    rw [MonoidHom.map_closure, Set.image_union, ← Set.range_comp,
      Subgroup.map_top_of_surjective _ e.symm.surjective] at ht
    have hd := congrArg SetLike.coe (x1_fourier_diamonds N ι hg)
    change e.symm '' (x1Diamonds N : Set (X1Aut N)) =
      Set.range (arithmeticDiamond N (pmOne N)) at hd
    rw [← hd]
    exact ht
  · intro a
    obtain ⟨ha,v,hv,hl⟩ := hc.modular_descends (e a)
    exact ⟨(isFourierModular_iff N _ ι hg a).mpr ha, fourier_descent_of_lift ι le_top hg a v hv hl⟩

theorem corollary12_fourier (classification : AnalyticClassification)
    (hn : N = 13 ∨ 16 ≤ N) : FourierX1Conclusion N ι hn :=
  fourierX1_of_analytic N ι (corollary12_analytic classification N hn) hn

#print axioms x1_fourier_diamonds
#print axioms fourierX1_of_analytic
#print axioms corollary12_fourier
end
end Paper60.OggPort
