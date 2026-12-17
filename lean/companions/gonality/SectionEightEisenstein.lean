import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm

/-! # Weight-one Eisenstein series with rational coefficients

A row weight supported on first coordinate i gives a Fourier expansion
by counting divisors congruent to ±i. This basis permits a non-scalar
diamond action in the weight-two trace computation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

namespace Paper60.OggPort.Scan.Eisen
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.EisensteinSeries Matrix Complex ModularForm ZMod
open scoped MatrixGroups ModularForm UpperHalfPlane Real

noncomputable section

variable {N : ℕ} [NeZero N]

def row (i : ZMod N) (a : Fin 2 → ZMod N) : ℂ := if a 0 = i then 1 else 0

theorem slash_row (i : ZMod N) (γ : SL(2, ℤ)) (hc : (γ 1 0 : ZMod N) = 0)
    (u : ZMod N) (hu : (γ 1 1 : ZMod N) * u = 1) :
    weightedE1 (row i) ∣[(1 : ℤ)] γ = weightedE1 (row (i * u)) := by
  rw [weightedE1_slash_apply]
  apply congrArg weightedE1
  funext a
  have he : a 0 * (γ 1 1 : ZMod N) = i ↔ a 0 = i * u := by
    constructor
    · intro h
      rw [← h, mul_assoc, hu, mul_one]
    · intro h
      rw [h, mul_assoc, mul_comm u, hu, mul_one]
  simp [row, vecMul, dotProduct, trace_fin_two, hc, he]

def raw (i : ZMod N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1 :=
  ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (weightedE1MF (row i)) (by
      rintro _ ⟨γ,hγ,rfl⟩
      obtain ⟨_,hd,hc⟩ := (Gamma1_mem N γ).mp hγ
      rw [coe_weightedE1MF]
      change weightedE1 (row i) ∣[(1 : ℤ)] γ = _
      rw [slash_row i γ hc 1 (by rw [hd, mul_one]), mul_one])

theorem coe_raw (i : ZMod N) : ⇑(raw i) = weightedE1 (row i) := by
  rw [raw, ModularForm.coe_ofSlashInvariant, coe_weightedE1MF]

def beta (i : ZMod N) : ℤ := if i = 0 then 0 else (N : ℤ) - 2 * i.val
def delta (i : ZMod N) (d : ℕ) : ℤ :=
  (if (d : ZMod N) = i then 1 else 0) - (if -(d : ZMod N) = i then 1 else 0)

def scalar (N : ℕ) : ℂ := -π * Complex.I / N

theorem scalar_ne_zero (N : ℕ) [NeZero N] : scalar N ≠ 0 := by
  unfold scalar
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr this) I_ne_zero) (NeZero.ne _)

theorem row_constant (i : ZMod N) :
    valueAtInfty (weightedE1 (row i)) = scalar N * (beta i : ℂ) := by
  rw [valueAtInfty_weightedE1, ← (piFinTwoEquiv fun _ ↦ ZMod N).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [piFinTwoEquiv_symm_apply, row, ite_mul, one_mul, zero_mul, ZMod.val_eq_zero]
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  by_cases h : i = 0
  · have hs := TauCeti.sum_pi_mul_cot_pi_mul_val_div_mul_stdAddChar N 0
    simp at hs
    simp [h, beta, hs]
  · simp [beta, h, scalar, ZMod.card]
    field_simp
    ring

private theorem fourier_row (i : ZMod N) (c k : ℕ) :
    (∑ j : ZMod N, (row i ![(c : ZMod N), j] - row i ![-(c : ZMod N), -j]) *
        stdAddChar ((k : ZMod N) * j)) =
      (delta i c : ℂ) * (if N ∣ k then (N : ℂ) else 0) := by
  have h := AddChar.sum_mulShift (k : ZMod N) (ZMod.isPrimitive_stdAddChar N)
  simp only [ZMod.card, ZMod.natCast_eq_zero_iff, Nat.cast_ite, Nat.cast_zero] at h
  change (∑ j : ZMod N, ((if (c : ZMod N) = i then 1 else 0) -
    (if -(c : ZMod N) = i then 1 else 0)) * stdAddChar ((k : ZMod N) * j)) = _
  simp only [← Finset.mul_sum, mul_comm (k : ZMod N), h]
  simp [delta]

/-- Only indices divisible by N in the second coordinate survive the finite Fourier sum. -/
private theorem hasSum_row (i : ZMod N) (z : ℍ) :
    HasSum (fun p : ℕ+ × ℕ+ ↦ (-2 * π * Complex.I) * (delta i p.1 : ℂ) *
      cexp (2 * π * Complex.I * z) ^ ((p.1 : ℕ) * p.2))
      (raw i z - valueAtInfty (weightedE1 (row i))) := by
  let t : ℕ+ := ⟨N, NeZero.pos N⟩
  have ht : (t : ℕ) = N := rfl
  have h := hasSum_weightedE1_sub_valueAtInfty (row i) z
  simp_rw [fourier_row] at h
  rw [coe_raw]
  have hg : Function.Injective fun p : ℕ+ × ℕ+ ↦ (p.1, t * p.2) :=
    Function.Injective.prodMap Function.injective_id (mul_right_injective t)
  refine ((hg.hasSum_iff fun x hx ↦ ?_).mpr h).congr_fun fun p ↦ ?_
  · have hn : ¬ N ∣ (x.2 : ℕ) := by
      rintro ⟨m,hm⟩
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ x.2.ne_zero (by rw [hm,h0,mul_zero])
      exact hx ⟨(x.1,⟨m,hm0⟩), Prod.ext rfl (PNat.eq hm.symm)⟩
    simp [hn]
  · have hpow : cexp (2 * π * Complex.I * z / N) ^ ((p.1 : ℕ) * (N * p.2)) =
        cexp (2 * π * Complex.I * z) ^ ((p.1 : ℕ) * p.2) := by
      rw [mul_left_comm, pow_mul, ← Complex.exp_natCast_mul]
      congr 2
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
    simp only [Function.comp_apply, PNat.mul_coe, ht, dvd_mul_right, ite_true, hpow]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

def fourier (i : ZMod N) (n : ℕ) : ℤ :=
  if n = 0 then beta i else 2 * N * ∑ d ∈ n.divisors, delta i d

theorem raw_coeff (i : ZMod N) (n : ℕ) :
    (qExpansion 1 (raw i)).coeff n = scalar N * (fourier i n : ℂ) := by
  symm
  apply ModularFormClass.qExpansion_coeff_unique one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) (c := fun m => scalar N * (fourier i m : ℂ))
  intro z
  let q := cexp (2 * π * Complex.I * z)
  have hq : Function.Periodic.qParam 1 z = q := by simp [Function.Periodic.qParam, q]
  let a := fun n : ℕ => ∑ d ∈ n.divisors, (delta i d : ℂ)
  let K := (-2 * π * Complex.I : ℂ)
  have hgroup (m : ℕ+) : ∑ x ∈ (m : ℕ).divisorsAntidiagonal,
      K * (delta i x.1 : ℂ) * q ^ (x.1 * x.2) = K * a m * q ^ (m : ℕ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun x y => K * (delta i x : ℂ) * q ^ (x * y))]
    simp only [a, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have H := (hasSum_row i z).sum_divisorsAntidiagonal
    (f := fun c m ↦ K * (delta i c : ℂ) * q ^ (c * m))
  simp_rw [hgroup] at H
  have H' := (hasSum_pnat_iff (f := fun n : ℕ ↦ K * a n * q ^ n)).mp H
  convert! H'.add (hasSum_ite_eq 0 (valueAtInfty (weightedE1 (row i)))) using 1
  · ext m
    by_cases hm : m = 0
    · simp [hm, fourier, row_constant, a]
    · simp [fourier, hm, scalar, a, K, hq]
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  · simp [a]

def series (i : ZMod N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1 :=
  (scalar N)⁻¹ • raw i

theorem series_coeff (i : ZMod N) (n : ℕ) :
    (qExpansion 1 (series i)).coeff n = (fourier i n : ℂ) := by
  rw [series, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N), _root_.map_smul, raw_coeff,
    smul_eq_mul, inv_mul_cancel_left₀ (scalar_ne_zero N)]

#print axioms series_coeff

end
end Paper60.OggPort.Scan.Eisen
