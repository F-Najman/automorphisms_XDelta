import Paper60.SectionSeven.ResidualEta
import Paper60.SectionSeven.ResidualMatrix

/-! # A strict trace at level 216 using two level-54 eigenforms

The eta jets and the two linear combinations below use the checker from
`certificates/residual/generate.py`. The two eigenvalues at 5 are -3 and 3.
Lifting by the three degeneracy divisors of 4 gives a contribution of 54.
-/

namespace Paper60.SectionSeven.Residual.Source54T5

open CongruenceSubgroup TauCeti Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (L L_eq Jet chk mono coeffLin)
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def ds : List ℕ := [1, 2, 3, 6, 9, 18, 27, 54]
private def exponents (i : Fin 4) (d : ℕ) : ℤ :=
  match d with
  | 1 => ![0, 0, -1, 2] i
  | 2 => ![0, 0, 2, -1] i
  | 3 => ![2, 0, 0, 2] i
  | 6 => ![0, 2, 2, 0] i
  | 9 => ![2, 0, 1, 0] i
  | 18 => ![0, 2, 0, 1] i
  | 27 => ![0, 0, 0, 0] i
  | 54 => ![0, 0, 0, 0] i
  | _ => 0

private def orders : Fin 4 → ℕ := ![1, 2, 1, 1]

private theorem etaData (i : Fin 4) : EtaData 54 (exponents i) (orders i) where
  weight := (show ∀ j : Fin 4, (∑ d ∈ (54 : ℕ).divisors, exponents j d) = 2 * 2 by
    decide +kernel) i
  first := (show ∀ j : Fin 4, (∑ d ∈ (54 : ℕ).divisors, (d : ℤ) * exponents j d) =
    24 * (orders j : ℤ) by decide +kernel) i
  second := (show ∀ j : Fin 4, (24 : ℤ) ∣ ∑ d ∈ (54 : ℕ).divisors,
    ((54 / d : ℕ) : ℤ) * exponents j d by decide +kernel) i
  positive := fun d hd ↦ (show ∀ (j : Fin 4) (d : Fin (54 + 1)), d.val ∈ (54 : ℕ).divisors →
    0 < TauCeti.ModularForm.etaQuotientOrder 54 (exponents j) d.val by
      decide +kernel) i ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 54)
        (Nat.dvd_of_mem_divisors hd))⟩ hd
  character := (show ∀ (j : Fin 4) (d : Fin 54), Nat.Coprime d 54 →
    (∏ δ ∈ (54 : ℕ).divisors, kroneckerSym (δ : ℤ) (d.val : ℤ) ^
      (exponents j δ % 2).toNat) = 1 by decide +kernel) i

private def etaJets : Fin 4 → Jet :=
  ![[0, 1, 0, 0, -2, 0, 0, -1, 0, 0, 0, 0, 0, 5, 0, 0, 4, 0, 0, -7, 0, 0, 0, 0, 0, -5, 0, 0, 2, 0, 0, -4, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, -6, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -8, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 14, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, -19, 0, 0, 10, 0, 0, -13, 0, 0, 0, 0, 0, 2, 0, 0, -4, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 1, 0, 0, -1, -2, 0, -3, 0, 0, -4, -1, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 5, 0, -1, 0, 0, 5, 4, 0, 0, 0, 0, 2, -7, 0, -3, 0, 0, -10, 0, 0, 6, 0, 0, -6, -5, 0, -4, 0, 0, -9, 2, 0, -6, 0, 0, 8, -4, 0, 1, 0, 0, 14, 0, 0, 3, 0, 0, -7, 11, 0, 2, 0, 0, 8, 0, 0, 6, 0, 0, 0, 8, 0, 3, 0, 0, 4, 0, 0, -6, 0, 0, -1, -6, 0, 4, 0, 0, -4, -10, 0, -9, 0, 0, 2, 0, 0, -1, 0, 0, -18, 0], [0, 1, -2, 0, -2, 6, 0, -1, -2, 0, 0, -6, 0, 5, 2, 0, 4, 0, 0, -7, 6, 0, 0, -12, 0, -5, 8, 0, 2, 12, 0, -4, -2, 0, 0, -6, 0, 11, -4, 0, 0, -12, 0, 8, -6, 0, 0, 12, 0, -6, -8, 0, -10, 18, 0, 0, 2, 0, 0, 24, 0, -1, -10, 0, -8, -24, 0, 5, 0, 0, 0, 0, 0, -7, -4, 0, 14, 6, 0, 17, 6, 0, 0, -6, 0, 0, 20, 0, 0, -36, 0, -5, -12, 0, 0, 12, 0, -19, 12, 0, 10, -6, 0, -13, 8, 0, 0, 18, 0, 2, 18, 0, -4, -12, 0, 0, 12]]

private def etaQ (i : Fin 4) (n : ℕ) : ℤ :=
  (etaJets i).getD n 0

private theorem checkedJets : ∀ i,
    chk (stepsFor ds (exponents i)) (mono (orders i)) = true ∧
    etaJet ds (exponents i) (orders i) = etaJets i := by
  decide +kernel

private theorem etaCoeff (i : Fin 4) (n : ℕ) (hn : n ≤ 116) :
    coeffLin 54 n (etaForm (etaData i)) = (etaQ i n : ℂ) := by
  have hh := represents_etaJet (N := 54) ds (exponents i) (orders i) (by decide) (by decide)
    (checkedJets i).1 n (by rw [L_eq]; omega)
  rw [(checkedJets i).2] at hh
  rw [coeff_etaForm, ← hh]
  rfl

private def weights : Fin 2 → Fin 4 → ℤ :=
  ![![-1, 2, -2, 1], ![-1, -2, 2, 1]]

private noncomputable def family (i : Fin 2) : SH (Gamma0 54) :=
  ∑ j : Fin 4, (weights i j : ℂ) • etaForm (etaData j)

private def q (i : Fin 2) (n : ℕ) : ℤ :=
  ∑ j : Fin 4, weights i j * etaQ j n

private theorem coeff_family (i : Fin 2) (n : ℕ) (hn : n ≤ 116) :
    coeffLin 54 n (family i) = (q i n : ℂ) := by
  simp [family, q, map_smul, smul_eq_mul, etaCoeff _ _ hn]

private def A : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![-3, 0], ![0, 3]]

private theorem sturm : (Gamma0 54).index ≤ 6 * 18 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 2, ∀ n : Fin (18 + 1),
    heckeCoefficient 5 (q i) n = ∑ j : Fin 2, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 54 5 (family i) = ∑ j : Fin 2, (A j i : ℂ) • family j :=
  hecke_eq_of_jet sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A check

private theorem nonzero (i : Fin 2) : family i ≠ 0 := by
  intro hz
  have hc := coeff_family i 1 (by decide)
  rw [hz, map_zero] at hc
  exact (show ∀ j : Fin 2, q j 1 ≠ 0 by decide +kernel) i (by exact_mod_cast hc.symm)

open Paper60.CharacterHeckeWork.ResidualTraceAssembly

theorem strictTrace (N : ℕ) [NeZero N] (hd : 54 ∣ N) (hg : Nat.Coprime 5 N)
    (hc : 3 ≤ (N / 54).divisors.card) : StrictTraceDelta N 5 := by
  have hm : heckeGamma0 54 5 (family 0) = ((-3 : ℝ) : ℂ) • family 0 := by
    simpa [A, Fin.sum_univ_two] using action 0
  have hp : heckeGamma0 54 5 (family 1) = ((3 : ℝ) : ℂ) • family 1 := by
    simpa [A, Fin.sum_univ_two] using action 1
  have hb := (Paper60.CharacterHeckeWork.Hecke1440.trace_sq_ge_of_two_eigen (N := N)
    hd hd (p := 5) (by decide) hg
    (nonzero 0) (nonzero 1) hm hp (by norm_num)).1
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  have hc' : (3 : ℝ) ≤ ((N / 54).divisors.card : ℝ) := by exact_mod_cast hc
  norm_num at hb ⊢
  linarith

end Paper60.SectionSeven.Residual.Source54T5

namespace Paper60.OggPort.Scan
open CharacterHeckeWork.ResidualTraceAssembly

theorem strictTrace216T5 : StrictTraceDelta 216 5 :=
  SectionSeven.Residual.Source54T5.strictTrace 216 (by decide) (by decide) (by decide)

theorem strictTrace486T5 : StrictTraceDelta 486 5 :=
  SectionSeven.Residual.Source54T5.strictTrace 486 (by decide) (by decide) (by decide)

#print axioms strictTrace486T5

#print axioms strictTrace216T5

end Paper60.OggPort.Scan
