import CheckHecke127Arithmetic
import CheckCyclotomicDiamondTwist
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure

/-! # The characteristic-zero Fourier fields at level 63

Use the action of function-field automorphisms on the rational Tate module.
A field automorphism acts covariantly on divisors, hence its action is the
one previously attached to the inverse pullback. This makes the action a
homomorphism and matches the FLT diamond directly. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve AlgebraicCurve Paper60.OggHecke Paper60.Specialization
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "F" => xHFunctionFieldBar N Δ
local notation "G" => (F ≃ₐ[ℚbar] F)

/-- Geometric automorphisms of the arithmetic Fourier field form a finite
group as soon as the analytic genus is at least two. -/
theorem finite_fourierAut (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) : Finite G := by
  have hF : TauCeti.IsFunctionField ℚbar F := (intermediateFourierFieldGenerators N Δ).1
  rw [← genusFF_eq_analyticGenus, genusFF_eq_genus hF] at hg
  exact TauCeti.finite_algEquiv_of_two_le_genus hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) hg

/-- Coefficient conjugation as an automorphism of the full geometric group. -/
def arithmeticAutGaloisConjEquiv (s : ℚbar ≃ₐ[ℚ] ℚbar) : G ≃* G where
  toFun := arithmeticAutGaloisConj N Δ s
  invFun := arithmeticAutGaloisConj N Δ s⁻¹
  left_inv := arithmeticAutGaloisConj_inv_cancel N Δ s
  right_inv a := by
    simpa only [inv_inv] using arithmeticAutGaloisConj_inv_cancel N Δ s⁻¹ a
  map_mul' a b := by
    have hi : Function.Injective (SemilinearAut.ofAlgAut : G →* SemilinearAut ℚbar F) := by
      intro c d h
      apply AlgEquiv.ext
      intro x
      exact congrArg (fun t ↦ SemilinearAut.toRingAut t x) h
    apply hi
    simp only [arithmeticAutGaloisConj_semilinear, map_mul]
    group

variable (p : ℕ) [Fact p.Prime]

/-- Covariant field action on the rational Tate module of the arithmetic Jacobian. -/
def fourierAutTate : G →* Module.End ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] TateModule p (JH N Δ)) :=
  (Module.End.baseChangeHom ℤ_[p] ℚ_[p] (TateModule p (JH N Δ))).toMonoidHom.comp
    ((TateModule.rep p (JH N Δ) (SemilinearAut ℚbar F)).comp SemilinearAut.ofAlgAut)

omit [NeZero N] in
theorem fourierAutTate_inv (a : G) :
    fourierAutTate N Δ p a⁻¹ = intermediateJacobianAutTate N Δ p ℚ_[p] a := rfl

/-- The arithmetic Tate module detects every geometric automorphism in genus at least two. -/
theorem fourierAutTate_injective (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) :
    Function.Injective (fourierAutTate N Δ p) := by
  refine (injective_iff_map_eq_one _).mpr fun a ha ↦ ?_
  apply inv_eq_one.mp
  apply arithmeticAut_eq_one_of_fixed_tate_rank N Δ p ℚ_[p] IsAlgClosed.lift _ ⊤ _ a⁻¹
  · intro x _
    rw [← fourierAutTate_inv, inv_inv, ha, one_apply_eq_self]
  · rwa [genus_complexFourierField_eq_analyticGenus]
  · rw [finrank_top, finrank_arithmeticJacobianTate_eq_twice_analyticGenus,
      genus_complexFourierField_eq_analyticGenus]
    omega

omit [NeZero N] in
theorem fourierAutTate_galois (s : ℚbar ≃ₐ[ℚ] ℚbar) (a : G) :
    (JH.tateGaloisRep N Δ p s).baseChange ℚ_[p] * fourierAutTate N Δ p a =
      fourierAutTate N Δ p (arithmeticAutGaloisConjEquiv N Δ s a) *
        (JH.tateGaloisRep N Δ p s).baseChange ℚ_[p] := by
  have h := intermediateJacobianAutTate_galois_covariance N Δ p ℚ_[p] s a⁻¹
  rw [← fourierAutTate_inv, ← fourierAutTate_inv, inv_inv,
    show arithmeticAutGaloisConj N Δ s a⁻¹ = (arithmeticAutGaloisConjEquiv N Δ s a)⁻¹ from
      map_inv (arithmeticAutGaloisConjEquiv N Δ s) a, inv_inv] at h
  exact h

omit [NeZero N] in
theorem fourierAutTate_diamond (d : (ZMod N)ˣ) :
    fourierAutTate N Δ p (diamondAutHBar N Δ d) =
      (tateGenOpH N Δ ∅ p (.dia d)).baseChange ℚ_[p] := rfl

end
end Paper60.OggPort

namespace Paper60.Level63.HeckeTate

open ModularCurve Paper60.OggPort

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Aut63" Δ:max => (xHFunctionFieldBar 63 Δ ≃ₐ[ℚbar] xHFunctionFieldBar 63 Δ)

/-- For either level-63 field, the square of any arithmetic Frobenius at 127
fixes every geometric automorphism under coefficient conjugation. -/
theorem square_fourierAut (Δ : Subgroup (ZMod 63)ˣ) (hΔ : Δ = delta63 ∨ Δ = ⊤)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime 127)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ 127) (a : Aut63 Δ) :
    arithmeticAutGaloisConj 63 Δ (σ ^ 2) a = a := by
  have hg := (genera Δ hΔ).1
  have : Finite (Aut63 Δ) := finite_fourierAut 63 Δ hg
  rw [pow_two, ← arithmeticAutGaloisConj_comp]
  exact square_arithmetic Δ hΔ 2 (by decide) A hA σ hσ
    (fourierAutTate 63 Δ 2) (arithmeticAutGaloisConjEquiv 63 Δ σ)
    (fourierAutTate_injective 63 Δ 2 hg) (fourierAutTate_galois 63 Δ 2 σ) a

/-- On the genus-nine arithmetic Fourier field every diamond outside the
index-two subgroup commutes with every geometric automorphism. -/
theorem central_diamond_of_not_mem (d : (ZMod 63)ˣ) (hd : d ∉ delta63) (a : Aut63 delta63) :
    Commute a (diamondAutHBar 63 delta63 d) := by
  have hg := (genera delta63 (.inl rfl)).1
  have : Finite (Aut63 delta63) := finite_fourierAut 63 delta63 hg
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨127, by decide⟩
  apply central_arithmetic 2 (by decide) A hA σ hσ
    (fourierAutTate 63 delta63 2) (arithmeticAutGaloisConjEquiv 63 delta63 σ)
    (fourierAutTate_injective 63 delta63 2 hg) (fourierAutTate_galois 63 delta63 2 σ)
    (diamondAutHBar 63 delta63 d) _ a
  rw [fourierAutTate_diamond, diamond_of_not_mem 2 d hd]

open OggHecke OggHecke.TateComparison DeckCentral UpperHalfPlane MvPolynomial
open scoped UpperHalfPlane ModularForm

/-- The nonzero eta quotient of sign −1 detects the diamond on every Tate
module, by the reverse implication in the Hecke comparison. -/
theorem diamond_ne_one (p : ℕ) [Fact p.Prime] : diamond p ≠ 1 := by
  intro hd
  obtain ⟨F, hF, hker⟩ :=
    exists_tateHeckeEval 63 delta63 ∅ p (heckeDiamondInputsHAll 63 delta63)
  have he := (hker (X (.inr diamondUnit) - 1)).mp (by
    rw [map_sub, map_one, sub_eq_zero, hF]
    exact Subtype.ext hd)
  rw [map_sub, map_one, sub_eq_zero, cuspHeckeEval_X] at he
  let f : CuspForm (CohCarrier.GammaH 63 delta63) 2 :=
    CuspForm.restrict (Subgroup.map_mono (gammaH_eq_gammaDelta 63 delta63).le) (etaCuspForm 3)
  have he' : CuspForm.diamondLinH 2 diamondUnit f = f := LinearMap.congr_fun he f
  have hs := CuspForm.coe_diamondLinH_eq_slash 2 (CuspForm.stableD 63 delta63 2) diamondUnit
    ⟨diamondSL, diamondSL_mem⟩ gamma0Units_diamondSL f
  rw [he'] at hs
  change (etaCuspForm 3 : ℍ → ℂ) = (etaCuspForm 3 : ℍ → ℂ) ∣[(2 : ℤ)] diamondSL at hs
  rw [eta_slash_diamond] at hs
  have hI := congrFun hs UpperHalfPlane.I
  have h3 : ((etaSign 3 : ℤ) : ℂ) = -1 := by norm_num [etaSign]
  rw [Pi.smul_apply, h3, smul_eq_mul] at hI
  exact etaCuspForm_ne_zero 3 UpperHalfPlane.I (by linear_combination (1 / 2 : ℂ) * hI)

/-- The kernel of the actual arithmetic diamond action is exactly Δ₆₃. -/
theorem diamondAutHBar_eq_one_iff (d : (ZMod 63)ˣ) :
    diamondAutHBar 63 delta63 d = 1 ↔ d ∈ delta63 := by
  constructor
  · intro hd
    by_contra hn
    apply diamond_ne_one 2
    rw [← diamond_of_not_mem 2 d hn, ← fourierAutTate_diamond, hd, map_one]
  · intro hd
    have hx : d * diamondUnit ∉ delta63 := by
      rw [Subgroup.mul_mem_iff_of_index_two delta63_index]
      exact fun he ↦ diamondUnit_not_mem (he.mp hd)
    apply mul_right_cancel (b := diamondAutHBar 63 delta63 diamondUnit)
    rw [one_mul, ← (diamondAutHBar_mul_and_diamondAutHBar_one 63 delta63).1]
    apply fourierAutTate_injective 63 delta63 2 (genera _ (.inl rfl)).1
    rw [fourierAutTate_diamond, fourierAutTate_diamond, diamond_of_not_mem 2 _ hx]
    rfl

/-- Every label outside Δ₆₃ gives an involution on the characteristic-zero field. -/
theorem orderOf_diamondAutHBar (d : (ZMod 63)ˣ) (hd : d ∉ delta63) :
    orderOf (diamondAutHBar 63 delta63 d) = 2 := by
  apply orderOf_eq_prime _ (mt (diamondAutHBar_eq_one_iff d).mp hd)
  rw [pow_two, ← (diamondAutHBar_mul_and_diamondAutHBar_one 63 delta63).1,
    diamondAutHBar_eq_one_iff, Subgroup.mul_mem_iff_of_index_two delta63_index]

/-- Proposition 9.1, centrality of the diamonds on the geometric function
field in characteristic zero. In particular this covers the representative
with lower-right entry 2 and its inverse. -/
theorem central_diamondAutHBar (d : (ZMod 63)ˣ) (a : Aut63 delta63) :
    Commute a (diamondAutHBar 63 delta63 d) := by
  by_cases hd : d ∈ delta63
  · rw [(diamondAutHBar_eq_one_iff d).mpr hd]
    exact Commute.one_right _
  · exact central_diamond_of_not_mem d hd a

#print axioms Paper60.OggPort.finite_fourierAut
#print axioms Paper60.OggPort.arithmeticAutGaloisConjEquiv
#print axioms Paper60.OggPort.fourierAutTate_inv
#print axioms Paper60.OggPort.fourierAutTate_injective
#print axioms Paper60.OggPort.fourierAutTate_galois
#print axioms Paper60.OggPort.fourierAutTate_diamond
#print axioms square_fourierAut
#print axioms central_diamond_of_not_mem
#print axioms diamond_ne_one
#print axioms diamondAutHBar_eq_one_iff
#print axioms orderOf_diamondAutHBar
#print axioms central_diamondAutHBar

end Paper60.Level63.HeckeTate
