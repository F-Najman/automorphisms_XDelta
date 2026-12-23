import Paper60.SectionSeven.TraceTransfer
import Paper60.IndependentWork.GenusEnumeration.Result

/-! A trace certificate from a finite invariant family of weight-two cusp forms. -/

namespace Paper60.SectionSeven.Residual

open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply coeff_hecke)
open Paper60.CharacterHeckeWork.Hecke720 (heckeGamma0_adj V)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly

open scoped MatrixGroups ModularForm

variable {N p : ℕ} [NeZero N] [NeZero p]

theorem eq_of_coeff {bound : ℕ}
    (hbound : (Gamma0 N).index ≤ 6 * bound) (f g : SH (Gamma0 N))
    (h : ∀ n ≤ bound, coeffLin N n f = coeffLin N n g) : f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [Subgroup.card_quotient_mapGL_eq_index] at hi
  have hb : i ≤ bound := by omega
  rw [strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  simpa only [coeffLin_apply] using h i hb

/-- The good-prime Hecke action on integral Fourier coefficients. -/
def heckeCoefficient (p : ℕ) (q : ℕ → ℤ) (n : ℕ) : ℤ :=
  q (p * n) + if p ∣ n then (p : ℤ) * q (n / p) else 0

theorem coeff_hecke_of {f : SH (Gamma0 N)} {q : ℕ → ℤ} {n : ℕ}
    (hp : p.Prime) (hpN : p.Coprime N)
    (ha : coeffLin N (p * n) f = (q (p * n) : ℂ))
    (hb : coeffLin N (n / p) f = (q (n / p) : ℂ)) :
    coeffLin N n (heckeGamma0 N p f) = (heckeCoefficient p q n : ℂ) := by
  rw [coeffLin_apply, coeff_hecke hp hpN, ← coeffLin_apply, ← coeffLin_apply, ha, hb]
  by_cases hn : p ∣ n <;> simp [heckeCoefficient, hn]


/-- Fourier coefficients after applying a list of good-prime Hecke operators. -/
def heckeWordCoefficient : List ℕ → (ℕ → ℤ) → ℕ → ℤ
  | [], q => q
  | p :: ps, q => heckeCoefficient p (heckeWordCoefficient ps q)

noncomputable def heckeWord : List ℕ → SH (Gamma0 N) → SH (Gamma0 N)
  | [], f => f
  | p :: ps, f =>
    if h : p = 0 then heckeWord ps f
    else
      letI : NeZero p := ⟨h⟩
      heckeGamma0 N p (heckeWord ps f)

theorem coeff_heckeWord {bound : ℕ} (word : List ℕ) (f : SH (Gamma0 N)) (q : ℕ → ℤ)
    (hq : ∀ n ≤ bound, coeffLin N n f = (q n : ℂ))
    (hword : ∀ l ∈ word, l.Prime ∧ l.Coprime N)
    (n : ℕ) (hn : n * word.prod ≤ bound) :
    coeffLin N n (heckeWord word f) = (heckeWordCoefficient word q n : ℂ) := by
  induction word generalizing n with
  | nil => exact hq n (by simpa using hn)
  | cons l word ih =>
    obtain ⟨hprime, hcoprime⟩ := hword l (by simp)
    let : NeZero l := ⟨hprime.ne_zero⟩
    have hg : ∀ k ∈ word, k.Prime ∧ k.Coprime N := fun k hk ↦ hword k (by simp [hk])
    have hn' : (l * n) * word.prod ≤ bound := by
      simpa [List.prod_cons, mul_left_comm, mul_assoc] using hn
    have hd : (n / l) * word.prod ≤ bound := by
      apply le_trans _ hn'
      exact Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans
        (Nat.le_mul_of_pos_left _ hprime.pos))
    simp only [heckeWord, dite_eq_right hprime.ne_zero, heckeWordCoefficient]
    exact coeff_hecke_of hprime hcoprime (ih hg _ hn') (ih hg _ hd)

theorem hecke_eq_of_jet {bound : ℕ}
    (hbound : (Gamma0 N).index ≤ 6 * bound)
    (hp : p.Prime) (hpN : p.Coprime N) {s : ℕ}
    (forms : Fin s → SH (Gamma0 N)) (q : Fin s → ℕ → ℤ)
    (coeffs : ∀ i n, n ≤ p * bound → coeffLin N n (forms i) = (q i n : ℂ))
    (A : Matrix (Fin s) (Fin s) ℤ)
    (h : ∀ i : Fin s, ∀ n : Fin (bound + 1),
      heckeCoefficient p (q i) n = ∑ j : Fin s, A j i * q j n) (i : Fin s) :
    heckeGamma0 N p (forms i) = ∑ j : Fin s, (A j i : ℂ) • forms j := by
  apply eq_of_coeff hbound
  intro n hn
  have hx : n ≤ p * bound := hn.trans (Nat.le_mul_of_pos_left _ hp.pos)
  rw [coeff_hecke_of hp hpN (coeffs i _ (Nat.mul_le_mul_left _ hn))
    (coeffs i _ ((Nat.div_le_self _ _).trans hx)), map_sum]
  simp only [map_smul, smul_eq_mul, coeffs _ n hx]
  exact_mod_cast h i ⟨n, by omega⟩

omit [NeZero N] in
theorem coeff_V_of {M d n : ℕ} [NeZero M] [NeZero d] (h : d * M ∣ N)
    (f : SH (Gamma0 M)) (q : ℕ → ℤ)
    (hq : coeffLin M (n / d) f = (q (n / d) : ℂ)) :
    coeffLin N n (V d h f) = ((if d ∣ n then q (n / d) else 0 : ℤ) : ℂ) := by
  rw [coeffLin_apply]
  change (PowerSeries.coeff n) (qExpansion 1
    (TauCeti.CuspForm.levelRaise d (Gamma0_map_le_conjAct_scaleGL_of_dvd h) f : ℍ → ℂ)) = _
  rw [TauCeti.CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma0_map M),
    ← coeffLin_apply, hq]
  by_cases hd : d ∣ n <;> simp [hd]

omit [NeZero N] in
/-- A scaled left inverse of the finite coefficient matrix, over the integers,
certifies that the forms are linearly independent over ℂ. -/
theorem independent_of_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (forms : ι → SH (Gamma0 N)) (degrees : Fin t → ℕ) (q : ι → Fin t → ℤ)
    (hq : ∀ i k, coeffLin N (degrees k) (forms i) = (q i k : ℂ))
    (W : Matrix ι (Fin t) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ k : Fin t, W i k * q j k) = if i = j then c else 0) :
    LinearIndependent ℂ forms := by
  classical
  let L (i : ι) : SH (Gamma0 N) →ₗ[ℂ] ℂ :=
    ∑ k : Fin t, (W i k : ℂ) • coeffLin N (degrees k)
  have hL (i j : ι) : L i (forms j) = if i = j then (c : ℂ) else 0 := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hq]
    have hw := hW i j
    by_cases h : i = j <;> simp only [h, ite_true, ite_false] at hw ⊢ <;> exact_mod_cast hw
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hz := congrArg (L i) ha
  have hs : (∑ j : ι, a j * (if i = j then (c : ℂ) else 0)) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, hL, map_zero] using hz
  rw [Finset.sum_eq_single i] at hs
  · simpa [show (c : ℂ) ≠ 0 by exact_mod_cast hc] using hs
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The trace of the square on an explicit invariant span is a lower bound for
the trace of the square on the full cusp space. -/
theorem trace_ge_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (hpN : p.Coprime N)
    (forms : ι → SH (Gamma0 N)) (hli : LinearIndependent ℂ forms)
    (A : Matrix (ι) (ι) ℤ)
    (hA : ∀ i, heckeGamma0 N p (forms i) = ∑ j : ι, (A j i : ℂ) • forms j) :
    ((A ^ 2).trace : ℝ) ≤
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re := by
  classical
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  let T := heckeGamma0 N p
  let W := Submodule.span ℂ (Set.range forms)
  let b : Module.Basis (ι) ℂ W := Module.Basis.span hli
  have hstable : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [show T (forms i) = _ from hA i]
        exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self j)))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  let C : Matrix (ι) (ι) ℂ := fun i j ↦ (A i j : ℂ)
  have hmat : T.restrict hstable = C.toLin b b := by
    apply b.ext
    intro i
    apply Subtype.ext
    rw [Matrix.toLin_self]
    have hb (j : ι) : (b j : SH (Gamma0 N)) = forms j := Module.Basis.coe_span_apply hli j
    rw [LinearMap.coe_restrict_apply, hb]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb, C, T]
    exact hA i
  have hsq :
      (T * T).restrict (fun w hw ↦ hstable _ (hstable w hw)) =
        (T.restrict hstable) * (T.restrict hstable) := by
    ext x
    rfl
  have htrace := (trace_restrict_le (peterssonCoreH (Gamma1_le_Gamma0 N)) T T
    (heckeGamma0_adj hpN) W hstable hstable).1
  rw [hsq, hmat, Module.End.mul_eq_comp, ← Matrix.toLin_mul, Matrix.trace_toLin_eq] at htrace
  have hcast : (C * C).trace = ((A ^ 2).trace : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply]
    push_cast
    rfl
  rw [hcast, Complex.intCast_re, ← pow_two] at htrace
  exact htrace

theorem strictTrace_of_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (forms : ι → SH (Gamma0 N)) (hli : LinearIndependent ℂ forms)
    (A : Matrix (ι) (ι) ℤ)
    (hA : ∀ i, heckeGamma0 N p (forms i) = ∑ j : ι, (A j i : ℂ) • forms j)
    (h : (p + 1 : ℤ) ^ 2 < (A ^ 2).trace) : HasStrictTrace N := by
  refine ⟨p, hp, hpN, strictTraceDelta_of_X0 hp ?_⟩
  intro _ _
  have hb : ((p : ℝ) + 1) ^ 2 < ((A ^ 2).trace : ℝ) := by exact_mod_cast h
  exact hb.trans_le (trace_ge_matrix ((hp.coprime_iff_not_dvd).mpr hpN) forms hli A hA)


def degeneracyMatrix {s k : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) :
    Matrix (Fin k × Fin s) (Fin k × Fin s) ℤ :=
  fun i j ↦ if i.1 = j.1 then A i.2 j.2 else 0

def degeneracyCoefficient {s k t : ℕ} (ds : Fin k → ℕ) (degrees : Fin t → ℕ)
    (q : Fin s → ℕ → ℤ) (i : Fin k × Fin s) (j : Fin t) : ℤ :=
  if ds i.1 ∣ degrees j then q i.2 (degrees j / ds i.1) else 0

/-- An invariant family at a smaller level can supply several copies through
degeneracy maps. Independence is checked on coefficients at the target level. -/
theorem strictTrace_of_degeneracy {M s k t B : ℕ} [NeZero M]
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
    (ht : (p + 1 : ℤ) ^ 2 < ((degeneracyMatrix (k := k) A) ^ 2).trace) :
    HasStrictTrace N := by
  let raised (i : Fin k × Fin s) : SH (Gamma0 N) :=
    letI : NeZero (ds i.1) := ⟨hd i.1⟩
    V (ds i.1) (hdiv i.1) (forms i.2)
  have hc' (i : Fin k × Fin s) (j : Fin t) :
      coeffLin N (degrees j) (raised i) = (degeneracyCoefficient ds degrees q i j : ℂ) := by
    let : NeZero (ds i.1) := ⟨hd i.1⟩
    exact coeff_V_of (hdiv i.1) (forms i.2) (q i.2) (hq _ _ (hdegrees _ _))
  apply strictTrace_of_matrix hp hpN raised
    (independent_of_coeff raised degrees (degeneracyCoefficient ds degrees q) hc' W hc hW)
    (degeneracyMatrix A) _ ht
  intro i
  let : NeZero (ds i.1) := ⟨hd i.1⟩
  have hpN' : p.Coprime N := (hp.coprime_iff_not_dvd).mpr hpN
  simp only [Fintype.sum_prod_type, degeneracyMatrix]
  rw [Finset.sum_eq_single i.1]
  · simp only [ite_true, raised]
    rw [Paper60.CharacterHeckeWork.Hecke720.hecke_V _ _ hp hpN', hA, map_sum]
    simp
  · intro j _ hj
    simp [hj]
  · simp

end Paper60.SectionSeven.Residual
