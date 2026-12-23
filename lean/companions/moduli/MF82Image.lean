import MF82Deck
import MarkedAgreement
import Theorems.Thm_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq
import Theorems.Thm_AlgebraicCurve_Place_restrictAlong_surjective
import Theorems.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField

/-! The deck norm and the geometric image of pullback for Fourier fields. -/

set_option autoImplicit false

namespace Paper60.Forget.Images

open AlgebraicCurve ModularCurve Paper60.OggPort
open P2MW.S_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq.K1Transfer
  (sum_subgroup_smul_eq_pullbackAlong_pushforwardAlong
    sum_ofAlgAut_smul_eq_pullbackAlongHom_pushforwardAlongHom)

noncomputable section

/-- The deck norm on geometric divisor classes, using the pullback convention
for the action of field automorphisms. -/
def norm (N : ℕ) [NeZero N] (Δ Δ' : Subgroup (ZMod N)ˣ) :
    AddMonoid.End (JH N Δ) :=
  let := Fintype.ofFinite (Deck.group N Δ Δ')
  ∑ a : Deck.group N Δ Δ',
    Paper60.SectionThree.move (a : xHFunctionFieldBar N Δ ≃ₐ[AlgebraicClosure ℚ]
      xHFunctionFieldBar N Δ)⁻¹

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}

local instance principalDivisors (D : Subgroup (ZMod N)ˣ) :
    HasPrincipalDivisors Qbar (xHFunctionFieldBar N D) :=
  hasPrincipalDivisors_xHFunctionFieldBar N D

private theorem separable_bar (h : Δ ≤ Δ') : SeparableAlong Qbar (fourierForget N h) :=
  separableAlong_of_charZero (fourierForget N h) (integral_bar h)

private theorem fundamentalIdentity_bar (h : Δ ≤ Δ') :
    FundamentalIdentityAlong Qbar (fourierForget N h) (integral_bar h) :=
  fundamentalIdentityAlong _ _ (finite_bar h) (separable_bar h)

private theorem normFormula_bar (h : Δ ≤ Δ') :
    NormFormulaAlong Qbar (fourierForget N h) (finite_bar h) :=
  normFormulaAlong _ (finite_bar h) (separable_bar h)

/-- Pullback on geometric degree-zero divisor classes along the Fourier inclusion. -/
def pullback (h : Δ ≤ Δ') : JH N Δ' →+ JH N Δ :=
  Pic0.pullbackAlongHom (fourierForget N h) (integral_bar h) (fundamentalIdentity_bar h)

/-- Pushforward on geometric degree-zero divisor classes along the Fourier inclusion. -/
def pushforward (h : Δ ≤ Δ') : JH N Δ →+ JH N Δ' :=
  Pic0.pushforwardAlongHom (fourierForget N h) (integral_bar h) (finite_bar h) (normFormula_bar h)

private theorem inertiaDegAlong_eq_one (h : Δ ≤ Δ')
    (P : Place Qbar (xHFunctionFieldBar N Δ)) :
    P.inertiaDegAlong (fourierForget N h) (integral_bar h) = 1 := by
  have : IsCurveOver Qbar (xHFunctionFieldBar N Δ) :=
    (isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField Qbar N Δ).1
  have : IsCurveOver Qbar (xHFunctionFieldBar N Δ') :=
    (isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField Qbar N Δ').1
  have hdeg := P.deg_restrictAlong_mul_inertiaDegAlong (fourierForget N h) (integral_bar h)
  rwa [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed,
    one_mul] at hdeg

private theorem divisor_pushforward_surjective (h : Δ ≤ Δ') :
    Function.Surjective (Divisor.pushforwardAlong (fourierForget N h) (integral_bar h)) := by
  intro D
  induction D using Finsupp.induction with
  | zero => exact ⟨0, map_zero _⟩
  | single_add Q n D _ _ ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨P, hP⟩ := Place.restrictAlong_surjective (fourierForget N h)
      (integral_bar h) (finite_bar h) (separable_bar h) Q
    change P.restrictAlong (fourierForget N h) (integral_bar h) = Q at hP
    refine ⟨Finsupp.single P n + E, ?_⟩
    rw [map_add, Divisor.pushforwardAlong_single, inertiaDegAlong_eq_one h P,
      Nat.cast_one, mul_one, hP, hE]

/-- Every degree-zero class lifts through geometric pushforward. -/
theorem pushforward_surjective (h : Δ ≤ Δ') : Function.Surjective (pushforward h) := by
  intro y
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective y
  obtain ⟨E, hE⟩ := divisor_pushforward_surjective h (D : Divisor Qbar (xHFunctionFieldBar N Δ'))
  have hE0 : E ∈ Divisor.degZero := by
    rw [Divisor.mem_degZero, ← Divisor.degree_pushforwardAlong (fourierForget N h) (integral_bar h)]
    rw [hE]
    exact Divisor.mem_degZero.mp D.property
  refine ⟨Pic0.mk ⟨E, hE0⟩, ?_⟩
  rw [pushforward, Pic0.pushforwardAlongHom_mk]
  exact congrArg Pic0.mk (Subtype.ext hE)

/-- The deck norm is geometric pushforward followed by pullback. -/
theorem norm_eq_pullback_comp_pushforward (h : Δ ≤ Δ') :
    norm N Δ Δ' = (pullback h).comp (pushforward h) := by
  let : Fintype (Deck.group N Δ Δ') := Fintype.ofFinite _
  ext x
  have hsum := sum_ofAlgAut_smul_eq_pullbackAlongHom_pushforwardAlongHom
    (fourierForget N h) (integral_bar h) (fundamentalIdentity_bar h)
    (finite_bar h) (normFormula_bar h) Finset.univ Subtype.val
    (sum_subgroup_smul_eq_pullbackAlong_pushforwardAlong _ _ (Deck.fixedField_eq h).symm
      (finite_bar h) (integral_bar h)) x
  let m (a : Deck.group N Δ Δ') : JH N Δ →+ JH N Δ :=
    Paper60.SectionThree.move (a : xHFunctionFieldBar N Δ ≃ₐ[Qbar]
      xHFunctionFieldBar N Δ)⁻¹
  change AddMonoidHom.eval x (∑ a, m a) = _
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hsum
  change SemilinearAut.ofAlgAut ((a : xHFunctionFieldBar N Δ ≃ₐ[Qbar]
    xHFunctionFieldBar N Δ)⁻¹)⁻¹ • x = SemilinearAut.ofAlgAut a.val • x
  rw [inv_inv]

/-- The pullback image on geometric Picard groups is precisely the range of the deck norm. -/
theorem pullback_range_eq_norm_range (h : Δ ≤ Δ') :
    (pullback h).range = (norm N Δ Δ').range := by
  rw [norm_eq_pullback_comp_pushforward h]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := pushforward_surjective h y
    exact ⟨z, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨pushforward h y, rfl⟩

#print axioms norm_eq_pullback_comp_pushforward
#print axioms pullback_range_eq_norm_range

end

end Paper60.Forget.Images
