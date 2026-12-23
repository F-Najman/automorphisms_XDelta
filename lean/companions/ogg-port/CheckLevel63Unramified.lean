import CheckFourierForget
import CheckSpecialFinite
import Theorems.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-!
# The unramified double cover in Proposition 9.1

The inclusion of the two arithmetic Fourier fields has degree two by
Riemann–Hurwitz and the unequal genera. Equality in the genus bound forces
the different to vanish. A parameter on the lower curve then witnesses
ramification index one in FLT's normalization of every upper place.
-/

set_option autoImplicit false

namespace Paper60.OggPort

open TauCeti Paper60.Specialization

/-- An inclusion of geometric function fields with genera g and 2g−1,
where g ≥ 2, is an unramified double cover. -/
theorem unramified_double_of_genus
    {K E F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field E] [Field F] [Algebra K E] [Algebra K F]
    (φ : E →ₐ[K] F) (hE : IsFunctionField K E) (hF : IsFunctionField K F)
    (hg : 2 ≤ AlgebraicCurve.genusFF K E)
    (he : AlgebraicCurve.genusFF K F + 1 = 2 * AlgebraicCurve.genusFF K E) :
    AlgebraicCurve.finrankAlong K φ = 2 ∧
      ∀ P : AlgebraicCurve.Place K F, P.ramificationIndexAlong φ = 1 := by
  let := AlgebraicCurve.algebraAlong φ
  have := AlgebraicCurve.isScalarTower_along φ
  have : Algebra.IsAlgebraic E F := hE.isAlgebraic_of_isFunctionField hF
  have : Algebra.EssFiniteType K F := hF.essFiniteType
  have : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp K E F
  have : Module.Finite E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero E := (RingHom.charZero_iff (algebraMap K E).injective).mp inferInstance
  have hdeg : 2 ≤ Module.finrank E F := by
    have hpos := Module.finrank_pos (R := E) (M := F)
    by_contra! h
    have hb : Function.Bijective φ :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (by omega : Module.finrank E F = 1)
    have := AlgebraicCurve.genusFF_eq_of_algEquiv (AlgEquiv.ofBijective φ hb)
    omega
  rw [genusFF_eq_genus hE] at hg
  rw [genusFF_eq_genus hE, genusFF_eq_genus hF] at he
  have hhur := hurwitz_genus_formula hE hF isIntegrallyClosedIn_of_isAlgClosed
    isIntegrallyClosedIn_of_isAlgClosed
  rw [Module.finrank_self, Nat.cast_one, one_mul, one_mul] at hhur
  have hdiff := Divisor.degree_different_nonneg K F hE
  have hdeg' : (2 : ℤ) ≤ Module.finrank E F := by exact_mod_cast hdeg
  have he' : (genus K F : ℤ) + 1 = 2 * genus K E := by exact_mod_cast he
  have hg' : (2 : ℤ) ≤ genus K E := by exact_mod_cast hg
  have hd : Module.finrank E F = 2 := by
    by_contra h
    have hpos := mul_pos (by omega : 0 < (Module.finrank E F : ℤ) - 2)
      (by omega : 0 < 2 * (genus K E : ℤ) - 2)
    linarith
  rw [hd] at hhur
  have hzero : Divisor.different K F hE = 0 :=
    (Divisor.degree_eq_zero_iff hF (Divisor.different_nonneg K F hE)).mp (by norm_num at hhur; omega)
  refine ⟨hd, fun w => ?_⟩
  obtain ⟨P, rfl⟩ := normalizedNativePlaceEquiv.surjective w
  have hr := Divisor.ramificationIdx_le_coeff_different_add_one K F hE P
  rw [hzero, AlgebraicGeometry.WeilDivisor.coeff_zero] at hr
  have hr1 : Place.ramificationIdx E P = 1 := by
    have := Place.ramificationIdx_pos E P
    omega
  obtain ⟨t, ht⟩ := (P.restrict K E).ord_surjective 1
  have ht' : P.ord (φ t) = 1 := by
    change P.ord (algebraMap E F t) = 1
    rw [Place.ord_algebraMap_restrict K E, ht, hr1, Nat.cast_one, one_mul]
  have hint : φ.toRingHom.IsIntegral := fun x => Algebra.IsIntegral.isIntegral (R := E) x
  have hw := AlgebraicCurve.Place.ord_restrictAlong φ hint (normalizedNativePlaceEquiv P) t
  rw [normalizedNativePlaceEquiv_ord, ht'] at hw
  exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) ⟨_, hw⟩

#print axioms unramified_double_of_genus

end Paper60.OggPort

namespace Paper60.Level63

open ModularCurve AlgebraicCurve Paper60.OggPort Paper60.OggHecke Paper60.Specialization

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "X" => xHFunctionFieldBar 63 delta63
local notation "Y" => xHFunctionFieldBar 63 ⊤
local notation "π" => fourierForget 63 (Δ := delta63) le_top

/-- The arithmetic forgetful map to X₀(63) has degree two and is
unramified at every geometric place, including the cusps. -/
theorem fourierForget_unramified_double :
    finrankAlong ℚbar π = 2 ∧
      ∀ P : Place ℚbar X, P.ramificationIndexAlong π = 1 := by
  have hY : genusFF ℚbar Y = 5 := by
    have hh : gammaDelta 63 ⊤ = CongruenceSubgroup.Gamma0 63 := by
      rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    simp only [genusFF_eq_analyticGenus, hh, gamma0_63_genus]
  have hX : genusFF ℚbar X = 9 := by
    rw [genusFF_eq_analyticGenus, gammaDelta63_genus]
  exact unramified_double_of_genus π (intermediateFourierFieldGenerators 63 ⊤).1
    (intermediateFourierFieldGenerators 63 delta63).1 (by omega) (by omega)

#print axioms fourierForget_unramified_double

end Paper60.Level63
