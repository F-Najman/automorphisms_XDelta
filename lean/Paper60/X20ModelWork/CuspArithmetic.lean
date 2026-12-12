import Paper60.X20ModelWork.Coordinates
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1

/-! Bernoulli sums for the possible cusp residues of Yang's level-20 eta coordinates. -/

namespace Paper60.X20ModelWork.CuspArithmetic

open Coordinates Asymptotics UpperHalfPlane CongruenceSubgroup TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient X13ModelWork.CompactDescent
open scoped MatrixGroups

abbrev bernoulliNumerator := IndependentWork.GeneralizedEta.bernoulliNumerator 20

/-- For the scale ratio at a cusp, `n = 20 / gcd(20,c)` and the numerator `a` is coprime
to `20/n`. The two Bernoulli sums are negative only when `n = 1` and `a = ±1`. -/
theorem cusp_residue_certificate : ∀ (n : Fin 21) (a : Fin 20),
    n.val ∣ 20 → Nat.Coprime a.val (20 / n.val) →
    if n.val = 1 ∧ (a.val = 1 ∨ a.val = 19) then
      bernoulliNumerator xExponents ((n.val : ℤ) * a.val) = -960 ∧
        bernoulliNumerator wExponents ((n.val : ℤ) * a.val) = -1200
    else
      0 ≤ bernoulliNumerator xExponents ((n.val : ℤ) * a.val) ∧
        0 ≤ bernoulliNumerator wExponents ((n.val : ℤ) * a.val) := by
  decide +kernel

private theorem numerators_nonnegative (γ : SL(2, ℤ)) {n k : ℤ} (hn : 0 < n) (hk : 0 < k)
    (hnk : n * k = 20) (hdiv : k ∣ γ 1 0) (hcop : IsCoprime (γ 0 0) k)
    (hγ : ¬ ((20 : ℤ) ∣ γ 1 0 ∧ (γ 0 0 % 20 = 1 ∨ γ 0 0 % 20 = 19))) :
    0 ≤ bernoulliNumerator xExponents (n * γ 0 0) ∧
      0 ≤ bernoulliNumerator wExponents (n * γ 0 0) := by
  have hle : n ≤ 20 := Int.le_of_dvd (by decide) ⟨k, hnk.symm⟩
  let j : Fin 21 := ⟨n.toNat, by omega⟩
  let a : Fin 20 := ⟨(γ 0 0 % 20).toNat, by omega⟩
  have hj : (j.val : ℤ) = n := Int.toNat_of_nonneg hn.le
  have ha : (a.val : ℤ) = γ 0 0 % 20 := Int.toNat_of_nonneg (by omega)
  have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
  have hmul : j.val * k.toNat = 20 := by exact_mod_cast (show (j.val : ℤ) * k.toNat = 20 by
    rw [hj, hk', hnk])
  have hdiv' : 20 / j.val = k.toNat := by
    rw [← hmul, Nat.mul_div_cancel_left _ (by change 0 < n.toNat; omega)]
  have he : γ 0 0 % 20 + 20 * (γ 0 0 / 20) = γ 0 0 := by
    rw [Int.emod_def]
    ring
  have hcop' : Nat.Coprime a.val k.toNat := by
    apply IsCoprime.natCoprime
    rw [ha, hk']
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u, v + u * n * (γ 0 0 / 20), ?_⟩
    linear_combination huv + u * he + u * (γ 0 0 / 20) * hnk
  have hnot : ¬ (j.val = 1 ∧ (a.val = 1 ∨ a.val = 19)) := by
    rintro ⟨h1, h2⟩
    have hn1 : n = 1 := by omega
    have hk20 : k = 20 := by rwa [hn1, one_mul] at hnk
    exact hγ ⟨hk20 ▸ hdiv, by omega⟩
  have h := cusp_residue_certificate j a ⟨k.toNat, hmul.symm⟩ (hdiv'.symm ▸ hcop')
  rw [ite_eq_right hnot, hj, ha] at h
  have hmod (e : Fin 10 → ℤ) :
      bernoulliNumerator e (n * (γ 0 0 % 20)) = bernoulliNumerator e (n * γ 0 0) :=
    IndependentWork.GeneralizedEta.bernoulliNumerator_mul_mod 20 e n (γ 0 0)
  rw [hmod xExponents, hmod wExponents] at h
  exact h

/-- Yang's coordinates stay bounded at cusps whose representative does not satisfy the
congruences of the cusp at infinity. -/
theorem coordinates_bounded_at_cusp (γ : SL(2, ℤ))
    (hγ : ¬ ((20 : ℤ) ∣ γ 1 0 ∧ (γ 0 0 % 20 = 1 ∨ γ 0 0 % 20 = 19))) :
    ((fun τ : ℍ ↦ xCoord (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ)) ∧
      ((fun τ : ℍ ↦ yCoord (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ)) := by
  have hprod (m : Fin 10 → ℤ)
      (hm : ∀ a : ℤ, 0 ≤ bernoulliNumerator xExponents a ∧ 0 ≤ bernoulliNumerator wExponents a →
        0 ≤ bernoulliNumerator m a) :
      (fun τ : ℍ ↦ IndependentWork.X13Hyperelliptic.etaProd 20 Finset.univ etaIndex m (γ • τ))
        =O[atImInfty] fun _ ↦ (1 : ℝ) := by
    obtain ⟨n, k, hn, hk, hnk, hdiv, hcop, h⟩ := etaProd_growth_at_cusp m γ
    have hs : 0 ≤ cuspBernoulliSum m (n * γ 0 0) := by
      change 0 ≤ IndependentWork.GeneralizedEta.cuspBernoulliSum 20 m (n * γ 0 0)
      rw [IndependentWork.GeneralizedEta.bernoulli_sum]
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
  exact (hprod _ (fun _ h ↦ h.2)).add (isBigO_const_one ℝ (1 : ℂ) atImInfty)

noncomputable def infinityCusp : X20 := ofCusp ((Gamma1 20).cuspOrbitOfSL2Z 1)

private theorem cusp_eq_infinity (γ : SL(2, ℤ)) (hc : (20 : ℤ) ∣ γ 1 0)
    (ha : γ 0 0 % 20 = 1 ∨ γ 0 0 % 20 = 19) :
    (Gamma1 20).cuspOrbitOfSL2Z γ = (Gamma1 20).cuspOrbitOfSL2Z 1 := by
  have hc' : ((γ 1 0 : ℤ) : ZMod 20) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 20).mpr hc
  have hd := congrArg (Int.cast : ℤ → ZMod 20) (X13ModelWork.CuspDivisor.det_eq_one γ)
  push_cast at hd
  rw [hc', mul_zero, sub_zero] at hd
  have hk : ∀ a d : ZMod 20, a * d = 1 → (a = 1 ∨ a = 19) → (d = 1 ∨ d = -1) := by
    decide +kernel
  have hcast : ((γ 0 0 % 20 : ℤ) : ZMod 20) = (γ 0 0 : ZMod 20) := by
    simpa using ZMod.intCast_mod (γ 0 0) 20
  have ha' : ((γ 0 0 : ℤ) : ZMod 20) = 1 ∨ ((γ 0 0 : ℤ) : ZMod 20) = 19 := by
    rw [← hcast]
    rcases ha with ha | ha <;> simp [ha]
  refine ((TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff 1 γ).mpr ⟨0, ?_⟩).symm
  rcases hk _ _ hd ha' with he | he
  · left
    simp [hc', he]
  · right
    simp [hc', he]

/-- The two descended coordinates have no poles away from the single cusp at infinity. -/
theorem orders_nonnegative_away_from_infinity
    {x y : MeromorphicFunction X20}
    (hxy : ∀ τ : ℍ, x (ofQuotient (Quotient.mk _ τ)) = (xCoord τ : OnePoint ℂ) ∧
      y (ofQuotient (Quotient.mk _ τ)) = (yCoord τ : OnePoint ℂ)) {P : X20}
    (hP : P ≠ infinityCusp) :
    0 ≤ MeromorphicFunction.order P x ∧ 0 ≤ MeromorphicFunction.order P y := by
  cases P with
  | ofQuotient p =>
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep p
    rw [MeromorphicFunction.order_nonneg_iff, MeromorphicFunction.order_nonneg_iff,
      (hxy τ).1, (hxy τ).2]
    exact ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
  | ofCusp p =>
    obtain ⟨γ, rfl⟩ := (Gamma1 20).cuspOrbitOfSL2Z_surjective p
    have hb := coordinates_bounded_at_cusp γ fun ⟨hc, ha⟩ ↦
      hP (congrArg ofCusp (cusp_eq_infinity γ hc ha))
    exact ⟨IndependentWork.GeneralizedEta.order_nonnegative_at_bounded_cusp 20 (fun τ ↦ (hxy τ).1) x_invariant γ hb.1,
      IndependentWork.GeneralizedEta.order_nonnegative_at_bounded_cusp 20 (fun τ ↦ (hxy τ).2) y_invariant γ hb.2⟩

end Paper60.X20ModelWork.CuspArithmetic
