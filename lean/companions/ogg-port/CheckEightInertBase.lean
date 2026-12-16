import Paper60.SectionSeven.Brandt.GramLevel
import Paper60.SectionSeven.Brandt.Family
import CheckScanPowerTransfer

/-! # A strict trace at a specified prime using an invariant family

The matrix argument of `Brandt.RationalTrace` also gives the inequality
with the prime fixed, as needed for simultaneous CM vanishing.
-/

namespace Paper60.SectionSeven.Residual

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.Hecke720 (V)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly

variable {N p : ℕ} [NeZero N] [NeZero p]

/-- A strict trace certificate from a rational invariant matrix. -/
theorem fixedTrace_of_matrix_rat {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : p.Prime)
    (hpN : ¬ p ∣ N) (forms : ι → SH (Gamma0 N)) (hli : LinearIndependent ℂ forms)
    (A : Matrix ι ι ℚ)
    (hA : ∀ i, heckeGamma0 N p (forms i) = ∑ j : ι, ((A j i : ℚ) : ℂ) • forms j)
    (h : ((p : ℚ) + 1) ^ 2 < (A ^ 2).trace) : StrictTraceDelta N p := by
  apply strictTraceDelta_of_X0 hp
  intro _ _
  have hb : ((p : ℝ) + 1) ^ 2 < ((A ^ 2).trace : ℝ) := by exact_mod_cast h
  exact hb.trans_le (trace_ge_matrix_rat ((hp.coprime_iff_not_dvd).mpr hpN) forms hli A hA)

/-- Degeneracy copies of an invariant family with a denominator. -/
theorem fixedTrace_of_degeneracy_scaled {M s k t B : ℕ} [NeZero M]
    (hp : p.Prime) (hpN : ¬ p ∣ N)
    (forms : Fin s → SH (Gamma0 M)) (q : Fin s → ℕ → ℤ)
    (hq : ∀ i n, n ≤ B → coeffLin M n (forms i) = (q i n : ℂ))
    (A : Matrix (Fin s) (Fin s) ℤ) {d : ℕ} (hd0 : d ≠ 0)
    (hA : ∀ i, heckeGamma0 M p (forms i) = ∑ j : Fin s, ((A j i : ℂ) / (d : ℂ)) • forms j)
    (ds : Fin k → ℕ) (hd : ∀ i, ds i ≠ 0) (hdiv : ∀ i, ds i * M ∣ N)
    (degrees : Fin t → ℕ) (hdegrees : ∀ i j, degrees j / ds i ≤ B)
    (W : Matrix (Fin k × Fin s) (Fin t) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ l : Fin t, W i l * degeneracyCoefficient ds degrees q j l) =
      if i = j then c else 0)
    (ht : (p + 1 : ℤ) ^ 2 * (d : ℤ) ^ 2 < ((degeneracyMatrix (k := k) A) ^ 2).trace) :
    StrictTraceDelta N p := by
  let raised (i : Fin k × Fin s) : SH (Gamma0 N) :=
    letI : NeZero (ds i.1) := ⟨hd i.1⟩
    V (ds i.1) (hdiv i.1) (forms i.2)
  have hc' (i : Fin k × Fin s) (j : Fin t) :
      coeffLin N (degrees j) (raised i) = (degeneracyCoefficient ds degrees q i j : ℂ) := by
    let : NeZero (ds i.1) := ⟨hd i.1⟩
    exact coeff_V_of (hdiv i.1) (forms i.2) (q i.2) (hq _ _ (hdegrees _ _))
  let Aq : Matrix (Fin k × Fin s) (Fin k × Fin s) ℚ :=
    fun i j ↦ ((degeneracyMatrix (k := k) A i j : ℚ) / d)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  apply fixedTrace_of_matrix_rat hp hpN raised
    (independent_of_coeff raised degrees (degeneracyCoefficient ds degrees q) hc' W hc hW) Aq
  · intro i
    let : NeZero (ds i.1) := ⟨hd i.1⟩
    have hpN' : p.Coprime N := (hp.coprime_iff_not_dvd).mpr hpN
    simp only [Fintype.sum_prod_type, Aq, degeneracyMatrix]
    rw [Finset.sum_eq_single i.1]
    · simp only [ite_true, raised]
      rw [Paper60.CharacterHeckeWork.Hecke720.hecke_V _ _ hp hpN', hA, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      push_cast
      rfl
    · intro j _ hj
      simp [hj]
    · simp
  · have hsq : (Aq ^ 2).trace = (((degeneracyMatrix (k := k) A) ^ 2).trace : ℚ) / (d : ℚ) ^ 2 := by
      rw [pow_two, pow_two]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Aq]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
    rw [hsq, lt_div_iff₀ (by positivity)]
    exact_mod_cast ht

#print axioms fixedTrace_of_degeneracy_scaled

end Paper60.SectionSeven.Residual

namespace Paper60.SectionSeven.Brandt

open scoped Matrix

/-- Supply the two Gram matrices, the positive triangular decomposition,
the box bounds and the shell counts. -/
def checkedGram {p T : ℕ} (G H : Matrix (Fin 4) (Fin 4) ℤ)
    (U : Matrix (Fin 4) (Fin 4) ℚ) (D : Fin 4 → ℚ) (B : Fin 4 → ℕ) (counts : List ℕ)
    (h : G.transpose = G ∧ (∀ i, Even (G i i)) ∧ G * H = (p : ℤ) • 1 ∧ (∀ i, Even (H i i)) ∧
      (∀ i, 0 < D i) ∧ G.map (Int.cast : ℤ → ℚ) = U.transpose * Matrix.diagonal D * U ∧
      (∀ i j : Fin 4, ¬ j < i ∨ U i j = 0) ∧ (∀ i, U i i = 1) ∧
      (∀ i, H i i * (2 * T) < (p : ℤ) * ((B i : ℤ) + 1) ^ 2))
    (hdet : G.det = (p : ℤ) ^ 2) (hc : boxCounts G B T = counts) : CountedLevelGram p T := by
  obtain ⟨hs, he, hm, heH, hp, hl, ht, hd, hb⟩ := h
  exact ⟨⟨G, hs, he, H, hm, heH, hdet, U, D, hp, hl, fun i j hji ↦ (ht i j).resolve_left (not_not.mpr hji), hd⟩, B, counts, hb, hc⟩

def checkedPrimeGram {p T : ℕ} (g : CountedLevelGram p T) : CountedGram p T :=
  ⟨g.toLevelGram.toPrimeShape, g.B, g.counts, g.hB, g.hcounts⟩

end Paper60.SectionSeven.Brandt
