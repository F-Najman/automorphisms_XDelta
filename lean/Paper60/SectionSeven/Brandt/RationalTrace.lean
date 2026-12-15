import Paper60.SectionSeven.ResidualMatrix

/-! # Trace certificates with a denominator

The theta differences of a Brandt module span the cusp space, but the matrix of `T_p` on a
chosen basis of differences need not be integral. This file repeats the trace certificate of
`ResidualMatrix` for a matrix `A / d` with `A` integral and `d` a positive integer: the Hecke
relation is checked as `d · T_p f_i = ∑ A_ji f_j` on coefficients through the Sturm bound, and the
strict inequality becomes `(p + 1)² d² < tr (A²)`.
-/

namespace Paper60.SectionSeven.Residual

open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply coeff_hecke)
open Paper60.CharacterHeckeWork.Hecke720 (heckeGamma0_adj V)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly

open scoped MatrixGroups ModularForm

variable {N p : ℕ} [NeZero N] [NeZero p]

/-- The Hecke relation with a denominator, from the Fourier coefficients through the Sturm bound. -/
theorem hecke_eq_of_jet_scaled {bound : ℕ}
    (hbound : (Gamma0 N).index ≤ 6 * bound)
    (hp : p.Prime) (hpN : p.Coprime N) {s : ℕ}
    (forms : Fin s → SH (Gamma0 N)) (q : Fin s → ℕ → ℤ)
    (coeffs : ∀ i n, n ≤ p * bound → coeffLin N n (forms i) = (q i n : ℂ))
    (A : Matrix (Fin s) (Fin s) ℤ) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ i : Fin s, ∀ n : Fin (bound + 1),
      (d : ℤ) * heckeCoefficient p (q i) n = ∑ j : Fin s, A j i * q j n) (i : Fin s) :
    heckeGamma0 N p (forms i) = ∑ j : Fin s, ((A j i : ℂ) / (d : ℂ)) • forms j := by
  apply eq_of_coeff hbound
  intro n hn
  have hx : n ≤ p * bound := hn.trans (Nat.le_mul_of_pos_left _ hp.pos)
  rw [coeff_hecke_of hp hpN (coeffs i _ (Nat.mul_le_mul_left _ hn))
    (coeffs i _ ((Nat.div_le_self _ _).trans hx)), map_sum]
  simp only [map_smul, smul_eq_mul, coeffs _ n hx]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have e := h i ⟨n, by omega⟩
  have e' : (d : ℂ) * (heckeCoefficient p (q i) n : ℂ) = ∑ j : Fin s, (A j i : ℂ) * (q j n : ℂ) := by
    exact_mod_cast e
  rw [eq_comm, ← sub_eq_zero]
  have : ∑ j : Fin s, (A j i : ℂ) / (d : ℂ) * (q j n : ℂ) - (heckeCoefficient p (q i) n : ℂ) =
      (∑ j : Fin s, (A j i : ℂ) * (q j n : ℂ) - (d : ℂ) * heckeCoefficient p (q i) n) / d := by
    rw [sub_div, mul_div_cancel_left₀ _ hd', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [this, e', sub_self, zero_div]

/-- The trace of the square on an explicit invariant span with a rational matrix. -/
theorem trace_ge_matrix_rat {ι : Type*} [Fintype ι] [DecidableEq ι] (hpN : p.Coprime N)
    (forms : ι → SH (Gamma0 N)) (hli : LinearIndependent ℂ forms)
    (A : Matrix ι ι ℚ)
    (hA : ∀ i, heckeGamma0 N p (forms i) = ∑ j : ι, ((A j i : ℚ) : ℂ) • forms j) :
    ((A ^ 2).trace : ℝ) ≤
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re := by
  classical
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  let T := heckeGamma0 N p
  let W := Submodule.span ℂ (Set.range forms)
  let b : Module.Basis ι ℂ W := Module.Basis.span hli
  have hA' (i : ι) : T (forms i) = ∑ j : ι, (A j i : ℂ) • forms j := hA i
  have hstable : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [show T (forms i) = _ from hA' i]
        exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self j)))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  let C : Matrix ι ι ℂ := fun i j ↦ (A i j : ℂ)
  have hmat : T.restrict hstable = C.toLin b b := by
    apply b.ext
    intro i
    apply Subtype.ext
    rw [Matrix.toLin_self]
    have hb (j : ι) : (b j : SH (Gamma0 N)) = forms j := Module.Basis.coe_span_apply hli j
    rw [LinearMap.coe_restrict_apply, hb]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb, C, T]
    exact hA' i
  have hsq :
      (T * T).restrict (fun w hw ↦ hstable _ (hstable w hw)) =
        (T.restrict hstable) * (T.restrict hstable) := by
    ext x
    rfl
  have htrace := (trace_restrict_le (peterssonCoreH (Gamma1_le_Gamma0 N)) T T
    (heckeGamma0_adj hpN) W hstable hstable).1
  rw [hsq, hmat, Module.End.mul_eq_comp, ← Matrix.toLin_mul, Matrix.trace_toLin_eq] at htrace
  have hcast : (C * C).trace = (((A ^ 2).trace : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, C]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re, ← pow_two] at htrace
  exact htrace

/-- A strict trace certificate from a rational invariant matrix. -/
theorem strictTrace_of_matrix_rat {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : p.Prime)
    (hpN : ¬ p ∣ N) (forms : ι → SH (Gamma0 N)) (hli : LinearIndependent ℂ forms)
    (A : Matrix ι ι ℚ)
    (hA : ∀ i, heckeGamma0 N p (forms i) = ∑ j : ι, ((A j i : ℚ) : ℂ) • forms j)
    (h : ((p : ℚ) + 1) ^ 2 < (A ^ 2).trace) : HasStrictTrace N := by
  refine ⟨p, hp, hpN, strictTraceDelta_of_X0 hp ?_⟩
  intro _ _
  have hb : ((p : ℝ) + 1) ^ 2 < ((A ^ 2).trace : ℝ) := by exact_mod_cast h
  exact hb.trans_le (trace_ge_matrix_rat ((hp.coprime_iff_not_dvd).mpr hpN) forms hli A hA)

/-- Degeneracy copies of an invariant family with a denominator. -/
theorem strictTrace_of_degeneracy_scaled {M s k t B : ℕ} [NeZero M]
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
    HasStrictTrace N := by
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
  apply strictTrace_of_matrix_rat hp hpN raised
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

end Paper60.SectionSeven.Residual
