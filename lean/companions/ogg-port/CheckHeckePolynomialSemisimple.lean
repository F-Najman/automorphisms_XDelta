import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Radical.Basic
/-!
# Transfer of semisimplicity through integral Hecke relations

A semisimple operator with a nonzero integral annihilator has an integral
relation obtained by clearing denominators in the squarefree radical of its
annihilator over `ℚ`. This relation detects semisimplicity for the matching
operator in any characteristic-zero field.
-/

namespace Paper60.OggPort

open Polynomial
open scoped nonZeroDivisors

private theorem toMv_eval {J B : Type*} [Ring B]
    (F : MvPolynomial J ℤ →+* B) (j : J) (p : ℤ[X]) :
    F (p.toMvPolynomial j) = aeval (F (MvPolynomial.X j)) p := by
  let G := F.comp (Polynomial.toMvPolynomial (R := ℤ) j).toRingHom
  have heq : G = (aeval (F (MvPolynomial.X j))).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [G, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.toMvPolynomial_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast, zsmul_one]
    · simp [G]
  exact RingHom.congr_fun heq p

private theorem aeval_int_normalization_iff {K B : Type*} [Field K] [CharZero K]
    [Ring B] [Algebra K B] (x : B) (r : ℚ[X]) :
    aeval x (IsLocalization.integerNormalization ℤ⁰ r) = 0 ↔
      aeval x (r.map (algebraMap ℚ K)) = 0 := by
  obtain ⟨b, hb, hmap⟩ := IsLocalization.integerNormalization_spec ℤ⁰ r
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have hsmul : b • r = (b : ℚ) • r := (Int.cast_smul_eq_zsmul ℚ b r).symm
  have hcomp : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K :=
    IsScalarTower.algebraMap_eq ℤ ℚ K |>.symm
  rw [← Polynomial.aeval_map_algebraMap K, ← hcomp, ← Polynomial.map_map, hmap, hsmul,
    Polynomial.map_smul, map_smul]
  exact smul_eq_zero_iff_right ((_root_.map_ne_zero (algebraMap ℚ K)).mpr hbq)

/-- A characteristic-zero operator respecting the integral polynomial relations of a
semisimple operator is semisimple when the source has a nonzero integral annihilator. -/
theorem isSemisimple_of_integral_kernel {C K V W : Type*}
    [Field C] [CharZero C] [Field K] [CharZero K] [AddCommGroup V] [Module C V]
    [FiniteDimensional C V] [AddCommGroup W] [Module K W]
    (s : Module.End C V) (t : Module.End K W) (hs : s.IsSemisimple)
    (hrel : ∀ p : ℤ[X], aeval s p = 0 → aeval t p = 0)
    (q : ℤ[X]) (hq : q ≠ 0) (hqs : aeval s q = 0) :
    t.IsSemisimple := by
  let qQ := q.map (algebraMap ℤ ℚ)
  let r := UniqueFactorizationMonoid.radical qQ
  have hqQ : qQ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective : Function.Injective (algebraMap ℤ ℚ))).mpr hq
  let ev : ℚ[X] →+* Module.End C V :=
    (aeval s).toRingHom.comp (Polynomial.mapRingHom (algebraMap ℚ C))
  have hq₀ : ev qQ = 0 := by
    change aeval s (qQ.map (algebraMap ℚ C)) = 0
    rw [show qQ.map (algebraMap ℚ C) = q.map (algebraMap ℤ C) by
      dsimp only [qQ]
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ C]]
    exact (Polynomial.aeval_map_algebraMap C s q).trans hqs
  obtain ⟨n, w, hw⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hqQ
  have hnil : IsNilpotent (ev r) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, hw, map_mul, hq₀, zero_mul]
  have hrs : aeval s (r.map (algebraMap ℚ C)) = 0 :=
    Module.End.eq_zero_of_isNilpotent_isSemisimple hnil
      (hs.aeval (r.map (algebraMap ℚ C)))
  have hrt : aeval t (r.map (algebraMap ℚ K)) = 0 :=
    (aeval_int_normalization_iff t r).mp
      (hrel _ ((aeval_int_normalization_iff s r).mpr hrs))
  have hrsep : r.Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  have hrsepK : (r.map (algebraMap ℚ K)).Separable := hrsep.map
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hrsepK.squarefree hrt


/-- Apply the transfer to one generator of two multivariate evaluation maps. -/
theorem isSemisimple_of_integral_mvPolynomial_kernel {J C K V W : Type*}
    [Field C] [CharZero C] [Field K] [CharZero K] [AddCommGroup V] [Module C V]
    [FiniteDimensional C V] [AddCommGroup W] [Module K W]
    (F : MvPolynomial J ℤ →+* Module.End C V)
    (G : MvPolynomial J ℤ →+* Module.End K W) (j : J)
    (hs : (F (MvPolynomial.X j)).IsSemisimple)
    (hrel : ∀ p, F p = 0 → G p = 0)
    (q : ℤ[X]) (hq : q ≠ 0) (hqs : F (q.toMvPolynomial j) = 0) :
    (G (MvPolynomial.X j)).IsSemisimple := by
  refine isSemisimple_of_integral_kernel _ _ hs (fun p hp ↦ ?_) q hq ?_
  · rw [← toMv_eval G]
    exact hrel _ (by rwa [toMv_eval F])
  · rwa [← toMv_eval F]


#print axioms isSemisimple_of_integral_kernel
#print axioms isSemisimple_of_integral_mvPolynomial_kernel

end Paper60.OggPort
