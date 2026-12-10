import Paper60.X13ModelWork.ModularAutomorphisms.Result
import Paper60.IndependentWork.X16Hyperelliptic.Result
open CongruenceSubgroup Paper60 Paper60.Analytic NormalizerLean TauCeti
open scoped MatrixGroups Polynomial
noncomputable section
namespace Paper60.OpenAILevel16Work.Quintic
theorem result : ((Polynomial.X * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 2 * Polynomial.X - 1) : Polynomial ℂ).Separable) ∧ ¬ IsSquare (Paper60.IndependentWork.X16Hyperelliptic.f16 (RatFunc.X : RatFunc ℂ)) := by
  classical
    let P : Polynomial ℂ := Polynomial.X * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 2 * Polynomial.X - 1)
    change P.Separable ∧ _
    have hP : P = Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 - Polynomial.X := by
      dsimp [P]
      ring
    have h2 : (2 : Polynomial ℂ) = Polynomial.C (2 : ℂ) := (map_natCast (Polynomial.C : ℂ →+* Polynomial ℂ) 2).symm
    have hD : P.derivative = 5 * Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 + 4 * Polynomial.X - 1 := by
      rw [hP]
      simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul, h2]
      simp only [map_ofNat, map_natCast] <;> ring
    have hs : P.Separable := by
      change IsCoprime P P.derivative
      refine ⟨Polynomial.C ((1 : ℂ) / 32) * (-245 * Polynomial.X ^ 3 - 417 * Polynomial.X ^ 2 - 55 * Polynomial.X - 235), Polynomial.C ((1 : ℂ) / 32) * (49 * Polynomial.X ^ 4 + 103 * Polynomial.X ^ 3 + 13 * Polynomial.X ^ 2 + 107 * Polynomial.X - 32), ?_⟩
      rw [hD, hP]
      calc
        _ = (32 : Polynomial ℂ) * Polynomial.C ((1 : ℂ) / 32) := by ring
        _ = 1 := by
          rw [show (32 : Polynomial ℂ) = Polynomial.C (32 : ℂ) from (map_natCast (Polynomial.C : ℂ →+* Polynomial ℂ) 32).symm, ← map_mul]
          norm_num
    refine ⟨hs, ?_⟩
    have himage : algebraMap (Polynomial ℂ) (RatFunc ℂ) P = Paper60.IndependentWork.X16Hyperelliptic.f16 (RatFunc.X : RatFunc ℂ) := by
      simp only [P, Paper60.IndependentWork.X16Hyperelliptic.f16, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X]
    rw [← himage]
    rintro ⟨r, hr⟩
    have hd := r.denom_ne_zero
    have hinj := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    have hd' : algebraMap (Polynomial ℂ) (RatFunc ℂ) r.denom ≠ 0 := (map_ne_zero_iff _ hinj).2 hd
    have hmul : r * algebraMap (Polynomial ℂ) (RatFunc ℂ) r.denom = algebraMap (Polynomial ℂ) (RatFunc ℂ) r.num := by
      have hdiv := r.num_div_denom
      nth_rewrite 1 [← hdiv]
      exact div_mul_cancel₀ _ hd'
    have he : P * r.denom ^ 2 = r.num ^ 2 := by
      apply hinj
      rw [map_mul, map_pow, map_pow, hr, ← hmul]
      ring
    have hdeg : P.natDegree = 5 := by
      rw [hP]
      compute_degree!
    have hn : r.num ≠ 0 := by
      intro hz
      have hh : P * r.denom ^ 2 = 0 := by simpa [hz] using he
      exact (mul_ne_zero hs.ne_zero (pow_ne_zero _ hd)) hh
    have hh := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_mul hs.ne_zero (pow_ne_zero _ hd), Polynomial.natDegree_pow, Polynomial.natDegree_pow, hdeg] at hh
    omega
end Paper60.OpenAILevel16Work.Quintic
