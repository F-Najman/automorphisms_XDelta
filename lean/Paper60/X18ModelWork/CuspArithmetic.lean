import Paper60.X18ModelWork.Coordinates
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1

/-! Bernoulli sums for the possible cusp residues of Yang's level-18 eta coordinates. -/

namespace Paper60.X18ModelWork.CuspArithmetic

open Coordinates Asymptotics UpperHalfPlane CongruenceSubgroup TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient X13ModelWork.CompactDescent
open scoped MatrixGroups

/-- The numerator of the Bernoulli sum with denominator `6 · 18²`. -/
def bernoulliNumerator (e : Fin 9 → ℤ) (a : ℤ) : ℤ :=
  ∑ i : Fin 9, e i *
    (6 * (etaIndex i * a % 18) ^ 2 - 108 * (etaIndex i * a % 18) + 324)

theorem bernoulli_sum (e : Fin 9 → ℤ) (a : ℤ) :
    (∑ i : Fin 9, (e i : ℝ) * bernoulliFun 2 (Int.fract ((etaIndex i * a : ℤ) / (18 : ℝ)))) =
      (bernoulliNumerator e a : ℝ) / 1944 := by
  have hf (z : ℤ) : Int.fract ((z : ℝ) / 18) = ((z % 18 : ℤ) : ℝ) / 18 := by
    rw [Int.fract_eq_iff]
    have h0 : 0 ≤ z % 18 := Int.emod_nonneg _ (by decide)
    have h1 : z % 18 < 18 := Int.emod_lt_of_pos _ (by decide)
    refine ⟨by positivity, ?_, z / 18, ?_⟩
    · rw [div_lt_one (by norm_num)]
      exact_mod_cast h1
    · have h' : (z : ℝ) = ((z % 18 : ℤ) : ℝ) + 18 * ((z / 18 : ℤ) : ℝ) := by
        rw [Int.emod_def]
        push_cast
        ring
      rw [h']
      ring
  unfold bernoulliNumerator
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_mul, hf, bernoulliFun_two]
  ring

/-- For the scale ratio at a cusp, `n = 18 / gcd(18,c)` and the numerator `a` is coprime
to `18/n`. The two Bernoulli sums are negative only when `n = 1` and `a = ±1`. -/
theorem cusp_residue_certificate : ∀ (n : Fin 19) (a : Fin 18),
    n.val ∣ 18 → Nat.Coprime a.val (18 / n.val) →
    if n.val = 1 ∧ (a.val = 1 ∨ a.val = 17) then
      bernoulliNumerator xExponents ((n.val : ℤ) * a.val) = -648 ∧
        bernoulliNumerator wExponents ((n.val : ℤ) * a.val) = -864
    else
      0 ≤ bernoulliNumerator xExponents ((n.val : ℤ) * a.val) ∧
        0 ≤ bernoulliNumerator wExponents ((n.val : ℤ) * a.val) := by
  decide +kernel

private theorem numerators_nonnegative (γ : SL(2, ℤ)) {n k : ℤ} (hn : 0 < n) (hk : 0 < k)
    (hnk : n * k = 18) (hdiv : k ∣ γ 1 0) (hcop : IsCoprime (γ 0 0) k)
    (hγ : ¬ ((18 : ℤ) ∣ γ 1 0 ∧ (γ 0 0 % 18 = 1 ∨ γ 0 0 % 18 = 17))) :
    0 ≤ bernoulliNumerator xExponents (n * γ 0 0) ∧
      0 ≤ bernoulliNumerator wExponents (n * γ 0 0) := by
  have hle : n ≤ 18 := Int.le_of_dvd (by decide) ⟨k, hnk.symm⟩
  let j : Fin 19 := ⟨n.toNat, by omega⟩
  let a : Fin 18 := ⟨(γ 0 0 % 18).toNat, by omega⟩
  have hj : (j.val : ℤ) = n := Int.toNat_of_nonneg hn.le
  have ha : (a.val : ℤ) = γ 0 0 % 18 := Int.toNat_of_nonneg (by omega)
  have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
  have hmul : j.val * k.toNat = 18 := by exact_mod_cast (show (j.val : ℤ) * k.toNat = 18 by
    rw [hj, hk', hnk])
  have hdiv' : 18 / j.val = k.toNat := by
    rw [← hmul, Nat.mul_div_cancel_left _ (by change 0 < n.toNat; omega)]
  have he : γ 0 0 % 18 + 18 * (γ 0 0 / 18) = γ 0 0 := by
    rw [Int.emod_def]
    ring
  have hcop' : Nat.Coprime a.val k.toNat := by
    apply IsCoprime.natCoprime
    rw [ha, hk']
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u, v + u * n * (γ 0 0 / 18), ?_⟩
    linear_combination huv + u * he + u * (γ 0 0 / 18) * hnk
  have hnot : ¬ (j.val = 1 ∧ (a.val = 1 ∨ a.val = 17)) := by
    rintro ⟨h1, h2⟩
    have hn1 : n = 1 := by omega
    have hk18 : k = 18 := by rwa [hn1, one_mul] at hnk
    exact hγ ⟨hk18 ▸ hdiv, by omega⟩
  have h := cusp_residue_certificate j a ⟨k.toNat, hmul.symm⟩ (hdiv'.symm ▸ hcop')
  rw [ite_eq_right hnot, hj, ha] at h
  have hmod (i : Fin 9) :
      etaIndex i * (n * γ 0 0) % 18 = etaIndex i * (n * (γ 0 0 % 18)) % 18 := by
    simp only [← mul_assoc]
    exact (Int.ModEq.refl (etaIndex i * n)).mul (Int.mod_modEq (γ 0 0) 18).symm
  simpa only [bernoulliNumerator, hmod] using h

/-- Yang's coordinates stay bounded at cusps whose representative does not satisfy the
congruences of the cusp at infinity. -/
theorem coordinates_bounded_at_cusp (γ : SL(2, ℤ))
    (hγ : ¬ ((18 : ℤ) ∣ γ 1 0 ∧ (γ 0 0 % 18 = 1 ∨ γ 0 0 % 18 = 17))) :
    ((fun τ : ℍ ↦ xCoord (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ)) ∧
      ((fun τ : ℍ ↦ yCoord (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ)) := by
  have hprod (m : Fin 9 → ℤ)
      (hm : ∀ a : ℤ, 0 ≤ bernoulliNumerator xExponents a ∧ 0 ≤ bernoulliNumerator wExponents a →
        0 ≤ bernoulliNumerator m a) :
      (fun τ : ℍ ↦ IndependentWork.X13Hyperelliptic.etaProd 18 Finset.univ etaIndex m (γ • τ))
        =O[atImInfty] fun _ ↦ (1 : ℝ) := by
    obtain ⟨n, k, hn, hk, hnk, hdiv, hcop, h⟩ := etaProd_growth_at_cusp m γ
    have hs : 0 ≤ cuspBernoulliSum m (n * γ 0 0) := by
      unfold cuspBernoulliSum
      rw [bernoulli_sum]
      exact div_nonneg (by exact_mod_cast hm _ (numerators_nonnegative γ hn hk hnk hdiv hcop hγ))
        (by norm_num)
    have hc : -(Real.pi * cuspBernoulliSum m (n * γ 0 0)) * ((k : ℝ) / n) ≤ 0 := by
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hs))
        (div_pos hk' hn').le
    simpa only [zero_mul, Real.exp_zero] using
      X13ModelWork.CompactDescent.isBigO_exp_mono hc h
  refine ⟨hprod _ (fun _ h ↦ h.1), ?_⟩
  exact (hprod _ (fun _ h ↦ h.2)).sub (isBigO_const_one ℝ (1 : ℂ) atImInfty)

noncomputable def infinityCusp : X18 := ofCusp ((Gamma1 18).cuspOrbitOfSL2Z 1)

private theorem cusp_eq_infinity (γ : SL(2, ℤ)) (hc : (18 : ℤ) ∣ γ 1 0)
    (ha : γ 0 0 % 18 = 1 ∨ γ 0 0 % 18 = 17) :
    (Gamma1 18).cuspOrbitOfSL2Z γ = (Gamma1 18).cuspOrbitOfSL2Z 1 := by
  have hc' : ((γ 1 0 : ℤ) : ZMod 18) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 18).mpr hc
  have hd := congrArg (Int.cast : ℤ → ZMod 18) (X13ModelWork.CuspDivisor.det_eq_one γ)
  push_cast at hd
  rw [hc', mul_zero, sub_zero] at hd
  have hk : ∀ a d : ZMod 18, a * d = 1 → (a = 1 ∨ a = 17) → (d = 1 ∨ d = -1) := by
    decide +kernel
  have hcast : ((γ 0 0 % 18 : ℤ) : ZMod 18) = (γ 0 0 : ZMod 18) := by
    simpa using ZMod.intCast_mod (γ 0 0) 18
  have ha' : ((γ 0 0 : ℤ) : ZMod 18) = 1 ∨ ((γ 0 0 : ℤ) : ZMod 18) = 17 := by
    rw [← hcast]
    rcases ha with ha | ha <;> simp [ha]
  refine ((TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff 1 γ).mpr ⟨0, ?_⟩).symm
  rcases hk _ _ hd ha' with he | he
  · left
    simp [hc', he]
  · right
    simp [hc', he]

private theorem order_nonnegative_at_bounded_cusp {f : MeromorphicFunction X18} {u : ℍ → ℂ}
    (hf : ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (u τ : OnePoint ℂ))
    (hi : ∀ γ ∈ Gamma1 18, ∀ τ : ℍ, u (γ • τ) = u τ)
    (γ : SL(2, ℤ)) (hb : (fun τ : ℍ ↦ u (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ)) :
    0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 18).cuspOrbitOfSL2Z γ)) f := by
  obtain ⟨D, hDc, hDs⟩ := ((Gamma1 18).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
    (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  have he : D.cuspOrbit = (Gamma1 18).cuspOrbitOfSL2Z γ := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hDc]
  have hF (τ : ℍ) : f.finitePart (ofQuotient (Quotient.mk _ τ)) = u τ :=
    MeromorphicFunction.finitePart_of_eq_coe (hf τ)
  have hm := (meromorphicAt_ofCusp_iff D hF).mp (f.meromorphicAt_finitePart (ofCusp D.cuspOrbit))
  have hs (g : MulAction.stabilizer ((Gamma1 18).map sl2zToPSL2R) D.cusp) (τ : ℍ) :
      u (g • τ) = u τ := apply_smul_of_mem_map (Gamma1 18) hi
        (g : (Gamma1 18).map sl2zToPSL2R).2 τ
  rw [← he, MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D hF]
  have h := (TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension
    D 0 u hs hm).mp (by
      rw [hDs, inv_inv]
      simpa [UpperHalfPlane.sl2zToPSL2R_smul] using hb)
  simpa using h

/-- The two descended coordinates have no poles away from the single cusp at infinity. -/
theorem orders_nonnegative_away_from_infinity
    {x y : MeromorphicFunction X18}
    (hxy : ∀ τ : ℍ, x (ofQuotient (Quotient.mk _ τ)) = (xCoord τ : OnePoint ℂ) ∧
      y (ofQuotient (Quotient.mk _ τ)) = (yCoord τ : OnePoint ℂ)) {P : X18}
    (hP : P ≠ infinityCusp) :
    0 ≤ MeromorphicFunction.order P x ∧ 0 ≤ MeromorphicFunction.order P y := by
  cases P with
  | ofQuotient p =>
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep p
    rw [MeromorphicFunction.order_nonneg_iff, MeromorphicFunction.order_nonneg_iff,
      (hxy τ).1, (hxy τ).2]
    exact ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
  | ofCusp p =>
    obtain ⟨γ, rfl⟩ := (Gamma1 18).cuspOrbitOfSL2Z_surjective p
    have hb := coordinates_bounded_at_cusp γ fun ⟨hc, ha⟩ ↦
      hP (congrArg ofCusp (cusp_eq_infinity γ hc ha))
    exact ⟨order_nonnegative_at_bounded_cusp (fun τ ↦ (hxy τ).1) x_invariant γ hb.1,
      order_nonnegative_at_bounded_cusp (fun τ ↦ (hxy τ).2) y_invariant γ hb.2⟩

end Paper60.X18ModelWork.CuspArithmetic
