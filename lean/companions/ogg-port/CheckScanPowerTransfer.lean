import Paper60.SectionSeven.ResidualMatrix

/-! # A trace bound for a specified Hecke prime

Keep the prime and the numerical lower bound in the degeneracy argument
of `Residual.strictTrace_of_degeneracy`. The simultaneous CM vanishing at
this prime will be needed separately.
-/

set_option autoImplicit false

namespace Paper60.SectionSeven.Residual

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.Hecke720 (V)

variable {N p : ℕ} [NeZero N] [NeZero p]

theorem traceBound_of_degeneracy {M s k t B : ℕ} [NeZero M]
    (hp : p.Prime) (hpN : ¬ p ∣ N)
    (forms : Fin s → SH (Gamma0 M)) (q : Fin s → ℕ → ℤ)
    (hq : ∀ i n, n ≤ B → coeffLin M n (forms i) = (q i n : ℂ))
    (A : Matrix (Fin s) (Fin s) ℤ)
    (hA : ∀ i, heckeGamma0 M p (forms i) = ∑ j : Fin s, (A j i : ℂ) • forms j)
    (ds : Fin k → ℕ) (hd : ∀ i, ds i ≠ 0) (hdiv : ∀ i, ds i * M ∣ N)
    (degrees : Fin t → ℕ) (hdegrees : ∀ i j, degrees j / ds i ≤ B)
    (W : Matrix (Fin k × Fin s) (Fin t) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ l : Fin t, W i l * degeneracyCoefficient ds degrees q j l) =
      if i = j then c else 0)
    {bound : ℤ} (ht : bound ≤ ((degeneracyMatrix (k := k) A) ^ 2).trace) :
    (bound : ℝ) ≤ (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re := by
  let raised (i : Fin k × Fin s) : SH (Gamma0 N) :=
    letI : NeZero (ds i.1) := ⟨hd i.1⟩
    V (ds i.1) (hdiv i.1) (forms i.2)
  have hc' (i : Fin k × Fin s) (j : Fin t) :
      coeffLin N (degrees j) (raised i) = (degeneracyCoefficient ds degrees q i j : ℂ) := by
    let : NeZero (ds i.1) := ⟨hd i.1⟩
    exact coeff_V_of (hdiv i.1) (forms i.2) (q i.2) (hq _ _ (hdegrees _ _))
  have hpN' : p.Coprime N := hp.coprime_iff_not_dvd.mpr hpN
  refine le_trans (Int.cast_le.mpr ht) (trace_ge_matrix hpN' raised
    (independent_of_coeff raised degrees (degeneracyCoefficient ds degrees q) hc' W hc hW)
    (degeneracyMatrix A) ?_)
  intro i
  let : NeZero (ds i.1) := ⟨hd i.1⟩
  simp only [Fintype.sum_prod_type, degeneracyMatrix]
  rw [Finset.sum_eq_single i.1]
  · simp only [ite_true, raised]
    rw [Paper60.CharacterHeckeWork.Hecke720.hecke_V _ _ hp hpN', hA, map_sum]
    simp
  · intro j _ hj
    simp [hj]
  · simp

#print axioms traceBound_of_degeneracy

end Paper60.SectionSeven.Residual
