import CheckHecke127Special
import CheckIntersectionWeil
import CheckFullNormTrace
import CheckDiamondRealization
import Paper60.X0Batch.Genera

/-! # The trace at 107 on the level 84 Jacobian

The integral comparison gives twice the classical trace on the Tate module.
The two summands in Eichler–Shimura are adjoint under the Frobenius
similitude pairing, so each has the classical trace. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.X84
open ModularCurve AlgebraicCurve Paper60.OggHecke Paper60.OggPort
open IndependentWork.HeckeInclusion TateRealization
open scoped TensorProduct
noncomputable section

private theorem trace_integer_matrix {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (e : V ≃ₗ[K] (Fin n → K)) (A : Matrix (Fin n) (Fin n) ℤ) (F : Module.End K V)
    (h : ∀ x, e (F x) = (A.map (Int.castRingHom K)).mulVec (e x)) :
    LinearMap.trace K V F = (A.trace : K) := by
  have he : e.conj F = Matrix.toLin' (A.map (Int.castRingHom K)) := by
    refine LinearMap.ext fun x => ?_
    change e (F (e.symm x)) = (A.map (Int.castRingHom K)).mulVec x
    rw [h, e.apply_symm_apply]
  rw [← LinearMap.trace_conj' F e, he, Matrix.trace_toLin'_eq,
    ← AddMonoidHom.map_trace]
  rfl

private theorem trace_eq_of_adjoint {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (e : LinearMap.BilinForm K X) (he : e.SeparatingLeft)
    (F G : Module.End K X) (ha : ∀ x y, e (F x) y = e x (G y)) :
    LinearMap.trace K X F = LinearMap.trace K X G := by
  let φ := e.toDual (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft he)
  have hc : φ.conj F = Module.Dual.transpose G := by
    refine LinearMap.ext fun l ↦ LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := φ.surjective l
    change φ (F (φ.symm (φ x))) y = φ x (G y)
    rw [φ.symm_apply_apply]
    exact ha x y
  rw [← LinearMap.trace_conj' F φ, hc, LinearMap.trace_transpose']

local notation "Qb" => AlgebraicClosure ℚ
local notation "Δ" => (⊤ : Subgroup (ZMod 84)ˣ)
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH 84 Δ)
local notation "S" => SH (gammaDelta 84 Δ)
local notation "T" => heckeH (gamma1_le_gammaDelta 84 Δ) (gammaDelta_le_gamma0 84 Δ) 107
private theorem hp : Nat.Prime 107 := by decide
private theorem hgood : ¬ 107 ∣ 84 := by decide
abbrev H : Module.End ℚ_[2] V := op 84 Δ 2 (.T 107 hp (by simp) hgood)

theorem dia (d : (ZMod 84)ˣ) : op 84 Δ 2 (.dia d) = 1 := by
  obtain ⟨r, _, hd, hk⟩ := exists_eval 84 Δ 2 hp hgood
  have hc := (DiamondCompare.eval_diamond 84 Δ d).trans
    (DiamondCompare.diamond_trivial 84 Δ d (Subgroup.mem_top _))
  have he := hk (MvPolynomial.X (.inr d) - 1)
    (DiamondCompare.eval_kernel 84 Δ _ (by rw [map_sub, map_one, hc, sub_self]))
  rwa [map_sub, hd, map_one, sub_eq_zero] at he

theorem quartic (ha : (T - 12) * (T - 4) * (T - 18) * (T + 6) = 0) :
    (H - 12) * (H - 4) * (H - 18) * (H + 6) = 0 := by
  obtain ⟨r, ht, _, hk⟩ := exists_eval 84 Δ 2 hp hgood
  let t : MvPolynomial (GoodHeckeGen 84 ∅) ℤ := MvPolynomial.X (.inl ⟨107,hp,hgood,by simp⟩)
  have he : DiamondCompare.eval 84 Δ t = T := DiamondCompare.eval_hecke 84 Δ hp hgood
  have h := hk ((t-12)*(t-4)*(t-18)*(t+6)) (DiamondCompare.eval_kernel 84 Δ _ (by
    simp only [map_mul, map_add, map_sub, map_ofNat, he, ha]))
  have hrt : r t = H := ht
  simpa only [map_mul, map_add, map_sub, map_ofNat, hrt] using h

theorem hecke_trace (ht : LinearMap.trace ℂ S T = 96) : LinearMap.trace ℚ_[2] V H = 192 := by
  let j : GoodHeckeGen 84 ∅ := .inl ⟨107,hp,hgood,by simp⟩
  let U := CuspForm (CohCarrier.GammaH 84 Δ) 2
  let C := cuspHeckeGenerator 84 Δ ∅ j
  let e := DiamondCompare.identify 84 Δ
  have he : e.conj C = T := by
    change e.conjRingEquiv (cuspHeckeGenerator 84 Δ ∅ j) = _
    rw [← cuspHeckeEval_X]
    exact DiamondCompare.eval_hecke 84 Δ hp hgood
  have ht' : LinearMap.trace ℂ U C = 96 := by rw [← LinearMap.trace_conj' _ e, he, ht]
  obtain ⟨n, A, eC, eT, hC, hT⟩ := exists_integral_goodOperator_matrices 84 Δ ∅ 2 ℚ_[2]
  let : FiniteDimensional ℂ U := finiteDimensional_intermediateCuspForms 84 Δ
  have h := trace_integer_matrix eC (A j) (LinearMap.prodMap C C) (hC j)
  rw [LinearMap.trace_prodMap', ht'] at h
  have hz : (A j).trace = 192 := by
    apply Int.cast_injective (α := ℂ)
    rw [← h]
    norm_num
  rw [trace_integer_matrix eT (A j).transpose H (hT j), Matrix.trace_transpose, hz]
  norm_num

variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime 107)
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 107)
local notation "F" => frob 84 Δ 2 σ

include hA hσ in
theorem frob_quad : F ^ 2 - H * F + 107 = 0 := by
  have h := quadratic 84 Δ 2 σ hp hgood (by decide) A hA hσ
  rw [dia, one_mul] at h
  exact h

theorem finiteV : FiniteDimensional ℚ_[2] V :=
  Module.finite_of_finrank_pos (by
    rw [finrank_arithmeticJacobianTate_eq_twice_analyticGenus, X0Batch.genus84]
    decide)

include hA hσ in
theorem frob_trace (ht : LinearMap.trace ℂ S T = 96) :
    LinearMap.trace ℚ_[2] V F = 96 := by
  let : FiniteDimensional ℚ_[2] V := finiteV
  obtain ⟨e, _, _, _, he, hf, _⟩ :=
    exists_diamondCyclotomicSimilitudePairing_rationalTateModule_jH 84 2 Δ
      (heckeDiamondInputsHAll 84 Δ)
  have hsim := hf 107 hp hgood (by decide) A hA σ hσ
  let d := ZMod.unitOfCoprime 107 (hp.coprime_iff_not_dvd.mpr hgood)
  change ∀ x y, e (op 84 Δ 2 (.dia d) (F x)) (F y) = (107 : ℚ_[2]) * e x y at hsim
  rw [dia] at hsim
  have hu : IsUnit F :=
    (Group.isUnit σ).map (rationalGaloisRep 2 (JH 84 Δ) (Qb ≃ₐ[ℚ] Qb))
  have htr : LinearMap.trace ℚ_[2] V F = LinearMap.trace ℚ_[2] V (H - F) := by
    refine trace_eq_of_adjoint e he _ _ ?_
    intro x z
    obtain ⟨y, rfl⟩ := ((Module.End.isUnit_iff F).mp hu).2 z
    have h : (H - F) * F = 107 := by
      rw [sub_mul, ← pow_two]
      rw [← sub_eq_zero, ← neg_eq_zero, ← frob_quad A hA σ hσ]
      abel
    change e (F x) (F y) = e x (((H - F) * F) y)
    rw [h, Module.End.ofNat_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2]]
    exact hsim x y
  rw [map_sub, hecke_trace ht] at htr
  linear_combination htr / 2

end
end Paper60.X84
#print axioms Paper60.X84.frob_trace
#print axioms Paper60.X84.quartic
