import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import CheckGaloisSquares
import CheckIntermediateTateEigenforms

/-! # Proposition 3.2(c) on the embedded strongly irreducible part

Use the square formula before applying any dimension estimate. Thus the
calculation still applies in the trace branch of Section 4, where (CM)
is unavailable. We give both conventions on the actual arithmetic Tate
module, at each choice of a good Frobenius element. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ
local notation "F" => fun s : Gal => (JH.tateGaloisRep N Δ p s).baseChange k
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "conj" => arithmeticAutGaloisConj N Δ

/-- The arithmetic transpose is the inverse diamond times the standard
Hecke operator, also after extension of coefficients. -/
theorem inverseDiamond_mul_heckeTate_eq
    (hg : ¬ ℓ ∣ N) (hne : ℓ ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ) :
    act (D (primeDiamond hg)) * T =
      F s + ℓ • (act (D (primeDiamond hg)) * F s⁻¹) := by
  let d := primeDiamond hg
  let T₀ : AddMonoid.End (JH N Δ) := heckeOperatorHAlong ℚbar N Δ ℓ
  let D₀ : AddMonoid.End (JH N Δ) := diamondHBar N Δ d⁻¹
  let U := JH.tateEnd N Δ p
  let G := JH.tateGaloisRep N Δ p
  have h : U D₀ * U T₀ = G s + ℓ • (U D₀ * G s⁻¹) := by
    rw [← map_mul]
    exact LinearMap.ext (tate_inverseDiamondHecke_of_frobenius Δ hg p hne A hA s hs)
  have he := congrArg (Module.End.baseChangeHom ℤ_[p] k (TateModule p (JH N Δ))) h
  rw [map_mul, map_add, map_nsmul, map_mul] at he
  rw [act_diamond]
  exact he

variable [IsAlgClosed k]
variable {I C : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]

/-- Frobenius intertwining for the bare correspondence, in coefficient
coordinates, on the full image of the strongly irreducible blocks. -/
theorem inverseDiamondHecke_on_strong_range
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
    (hg : ¬ ℓ ∣ N) (hne : ℓ ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) (x : W) (hx : x ∈ LinearMap.range R.embedding) :
    let B := act (D (primeDiamond hg)) * T
    B (act a x) = act (conj s a) (B x) := by
  have hcov (t : Gal) : F t (act a x) = act (conj t a) (F t x) :=
    LinearMap.congr_fun (intermediateJacobianAutTate_galois_covariance N Δ p k t a) x
  have hmem : F s⁻¹ x ∈ LinearMap.range R.embedding := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, (R.map_galois s⁻¹ y).symm⟩
  have hd := tate_diamond_square_on_range N Δ p k κ R (conj s⁻¹ a) s _ hmem
  rw [arithmeticAutGaloisConj_comp, mul_inv_cancel_right,
    levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA s hs] at hd
  dsimp only
  rw [inverseDiamond_mul_heckeTate_eq N Δ p k ℓ hg hne A hA s hs]
  change F s (act a x) + ℓ • act (D (primeDiamond hg)) (F s⁻¹ (act a x)) =
    act (conj s a) (F s x + ℓ • act (D (primeDiamond hg)) (F s⁻¹ x))
  rw [hcov, hcov, hd, map_add, map_nsmul]

/-- Proposition 3.2(c) for the actual Hecke operator on the intermediate
Jacobian, with the positive diamond correction in the Galois action.
This holds for any choice of Frobenius above ℓ. -/
theorem intermediateHeckeTate_on_strong_range
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
    (hg : ¬ ℓ ∣ N) (hne : ℓ ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) (x : W) (hx : x ∈ LinearMap.range R.embedding) :
    T (act a x) = act (cyclotomicDiamondConj N Δ κ s a) (T x) := by
  let d := primeDiamond hg
  have h := inverseDiamondHecke_on_strong_range N Δ p k ℓ κ R hg hne A hA s hs a x hx
  have hinj : Function.Injective (act (D d)) := by
    have hl (z : W) : act ((D d)⁻¹) (act (D d) z) = z := by
      simpa only [map_inv, inv_inv] using act_inverse_diamond_apply N Δ p k d⁻¹ z
    exact Function.LeftInverse.injective hl
  apply hinj
  rw [cyclotomicDiamondConj, levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA s hs,
    act_mul_rev, act_mul_rev, mul_apply_eq_comp, act_inverse_diamond_apply]
  exact h

#print axioms inverseDiamond_mul_heckeTate_eq
#print axioms inverseDiamondHecke_on_strong_range
#print axioms intermediateHeckeTate_on_strong_range

omit [IsAlgClosed k] [Fintype I] [DecidableEq I] [∀ i, FiniteDimensional k (V i)] in
/-- For good ℓ the arithmetic transpose preserves the strong summands,
as is immediate from the Frobenius expansion. -/
theorem inverseDiamondHecke_mem_strong_range
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
    (hg : ¬ ℓ ∣ N) (hne : ℓ ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ) (x : W) (hx : x ∈ LinearMap.range R.embedding) :
    act (D (primeDiamond hg)) (T x) ∈ LinearMap.range R.embedding := by
  change (act (D (primeDiamond hg)) * T) x ∈ _
  rw [inverseDiamond_mul_heckeTate_eq N Δ p k ℓ hg hne A hA s hs]
  obtain ⟨y, rfl⟩ := hx
  change F s (R.embedding y) + ℓ • act (D (primeDiamond hg)) (F s⁻¹ (R.embedding y)) ∈ _
  rw [R.map_galois, R.map_galois, act_diamond, R.map_diamond]
  exact (LinearMap.range R.embedding).add_mem ⟨_, rfl⟩
    ((LinearMap.range R.embedding).nsmul_mem ⟨_, rfl⟩ ℓ)

/-- Proposition 3.2(c) on the strong summands for **every** lift of
the prescribed cyclotomic element, once the conductor input is supplied.
There is no bound on the number of CM copies. -/
theorem intermediateHeckeTate_proposition32c
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (hg : ¬ ℓ ∣ N) (hne : ℓ ≠ p)
    (s : Gal) (hs : levelCyclotomicCharacter N κ s = primeDiamond hg)
    (a : Fa ≃ₐ[ℚbar] Fa) (x : W) (hx : x ∈ LinearMap.range R.embedding) :
    T (act a x) = act (cyclotomicDiamondConj N Δ κ s a) (T x) := by
  obtain ⟨A, t, hA, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  have htℓ := levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA t ht
  have hker : levelCyclotomicCharacter N κ (s * t⁻¹) = 1 := by
    rw [map_mul, map_inv, hs, htℓ, mul_inv_cancel]
  obtain ⟨y, hy⟩ := inverseDiamondHecke_mem_strong_range N Δ p k ℓ κ
    R.toPrimitiveJacobianRealization hg hne A hA t ht x hx
  have he := (tate_invariance_and_diamond_on_nonCM N Δ p k κ R
    (conj t a)).1 (s * t⁻¹) hker y
  rw [arithmeticAutGaloisConj_comp, inv_mul_cancel_right, hy] at he
  rw [intermediateHeckeTate_on_strong_range N Δ p k ℓ κ
    R.toPrimitiveJacobianRealization hg hne A hA t ht a x hx]
  simp only [cyclotomicDiamondConj, hs, htℓ, act_mul_rev, mul_apply_eq_comp, he]

#print axioms inverseDiamondHecke_mem_strong_range
#print axioms intermediateHeckeTate_proposition32c

end
end Paper60.OggPort
