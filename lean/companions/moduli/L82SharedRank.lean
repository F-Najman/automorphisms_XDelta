import L82SharedHecke
import CheckNewformMultiplicity

/-! # Tate rank of a Hecke polynomial = twice its rank on cusp forms

Worker 3, Paper 60. Using the common integral matrices of the good Hecke and diamond operators on
`S₂ × S₂` and on `PadicAlgCl 2 ⊗ T₂(J_Δ(N))` (`exists_integral_goodOperator_matrices`,
CheckNewformMultiplicity.lean), the rank over `PadicAlgCl 2` of the extended Tate action of the
evaluation `w` of a Hecke polynomial `P` equals twice the complex rank of `P` on `S₂(Γ_Δ(N))`
(`tate_rank_eq`). This turns the Tate-rank premise of Lemma 8.2(b) into a cusp-form statement. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Lemma82

open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.CMComparison Paper60.OggHecke
open Paper60.OggHecke.TateComparison
open scoped TensorProduct

/-! ### Linear algebra -/

section LinAlg

theorem finrank_range_eq_rank {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (e : M ≃ₗ[K] (Fin n → K)) (g : Module.End K M) (B : Matrix (Fin n) (Fin n) K)
    (h : ∀ v, e (g v) = B.mulVec (e v)) :
    Module.finrank K (LinearMap.range g) = B.rank := by
  have hg : g = e.symm.toLinearMap ∘ₗ B.mulVecLin ∘ₗ e.toLinearMap := by
    ext v
    simp [← h]
  rw [hg, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.range,
    ← Matrix.finrank_range_mulVecLin B]
  exact LinearEquiv.finrank_map_eq e.symm _

/-- The product of two submodules is linearly equivalent to the product of the submodules. -/
def prodSubEquiv {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (p : Submodule K M) (q : Submodule K N) : ↥(p.prod q) ≃ₗ[K] ↥p × ↥q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_range_prodMap {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (g : Module.End K M) :
    Module.finrank K (LinearMap.range (LinearMap.prodMap g g)) =
      2 * Module.finrank K (LinearMap.range g) := by
  rw [LinearMap.range_prodMap, (prodSubEquiv _ _).finrank_eq, Module.finrank_prod, two_mul]

theorem intMatrix_mulVec {K : Type*} [Field K] {n : ℕ} (m : ℤ) (x : Fin n → K) :
    ((m : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom K)).mulVec x = (m : K) • x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.intCast_apply]

theorem rank_intMatrix_map {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) :
    (B.map (Int.castRingHom K)).rank = (B.map (Int.castRingHom ℚ)).rank := by
  have : B.map (Int.castRingHom K) = (B.map (Int.castRingHom ℚ)).map (Rat.castHom K) := by
    ext i j
    simp
  rw [this, Matrix.rank_map]

end LinAlg

/-! ### The common integral matrix of a Hecke polynomial -/

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "EndJ" => AddMonoid.End (JH N Δ)
local notation "U" => CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
  (CohCarrier.GammaH N Δ)) 2
local notation "Lp" => PadicAlgCl 2
local notation "VL" => Lp ⊗[ℤ_[2]] TateModule 2 (JH N Δ)

theorem matrix_of_evaluates {n : ℕ} (A : GoodHeckeGen N ∅ → Matrix (Fin n) (Fin n) ℤ)
    (eC : (U × U) ≃ₗ[ℂ] (Fin n → ℂ)) (eT : VL ≃ₗ[Lp] (Fin n → Lp))
    (hC : ∀ j v, eC (LinearMap.prodMap (cuspHeckeGenerator N Δ ∅ j)
      (cuspHeckeGenerator N Δ ∅ j) v) = ((A j).map (Int.castRingHom ℂ)).mulVec (eC v))
    (hT : ∀ j v, eT (extendedAction Δ 2 Lp (generator Δ j) v) =
      ((A j).transpose.map (Int.castRingHom Lp)).mulVec (eT v))
    {P : PolynomialAt N} {w : EndJ} (hw : Evaluates Δ P w) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ,
      (∀ v, eC (LinearMap.prodMap (cuspHeckeEval N Δ ∅ P) (cuspHeckeEval N Δ ∅ P) v) =
        (B.map (Int.castRingHom ℂ)).mulVec (eC v)) ∧
      (∀ v, eT (extendedAction Δ 2 Lp w v) = (B.transpose.map (Int.castRingHom Lp)).mulVec (eT v)) := by
  induction hw with
  | constant m =>
    refine ⟨(m : Matrix (Fin n) (Fin n) ℤ), fun v => ?_, fun v => ?_⟩
    · have hE : cuspHeckeEval N Δ ∅ (MvPolynomial.C m) = (m : Module.End ℂ U) :=
        map_intCast ((cuspHeckeEval N Δ ∅).comp MvPolynomial.C) m
      rw [hE]
      have hv : LinearMap.prodMap (m : Module.End ℂ U) (m : Module.End ℂ U) v = m • v := by
        ext <;> simp [intCast_apply_eq_smul]
      rw [hv, map_zsmul, intMatrix_mulVec, Int.cast_smul_eq_zsmul]
    · rw [map_zsmul, map_one]
      change eT (m • v) = _
      rw [map_zsmul, Matrix.transpose_intCast, intMatrix_mulVec, Int.cast_smul_eq_zsmul]
  | @add Pa Pb u v _ _ hu hv =>
    obtain ⟨B₁, h₁, k₁⟩ := hu
    obtain ⟨B₂, h₂, k₂⟩ := hv
    refine ⟨B₁ + B₂, fun v => ?_, fun v => ?_⟩
    · have hs : LinearMap.prodMap (cuspHeckeEval N Δ ∅ (Pa + Pb)) (cuspHeckeEval N Δ ∅ (Pa + Pb)) v =
          LinearMap.prodMap (cuspHeckeEval N Δ ∅ Pa) (cuspHeckeEval N Δ ∅ Pa) v +
          LinearMap.prodMap (cuspHeckeEval N Δ ∅ Pb) (cuspHeckeEval N Δ ∅ Pb) v := by
        rw [map_add]
        rfl
      rw [hs, map_add, h₁, h₂, Matrix.map_add _ (map_add (Int.castRingHom ℂ)), Matrix.add_mulVec]
    · rw [map_add, LinearMap.add_apply, map_add, k₁, k₂, Matrix.transpose_add,
        Matrix.map_add _ (map_add (Int.castRingHom Lp)), Matrix.add_mulVec]
  | step j _ hu =>
    obtain ⟨B, h₁, k₁⟩ := hu
    refine ⟨B * A j, fun v => ?_, fun v => ?_⟩
    · rw [map_mul, cuspHeckeEval_X]
      change eC (LinearMap.prodMap _ _ (LinearMap.prodMap (cuspHeckeGenerator N Δ ∅ j)
        (cuspHeckeGenerator N Δ ∅ j) v)) = _
      rw [h₁, hC, Matrix.mulVec_mulVec, Matrix.map_mul]
    · rw [map_mul, mul_apply_eq_comp, hT, k₁, Matrix.mulVec_mulVec, ← Matrix.map_mul,
        Matrix.transpose_mul]

/-- **Tate rank of a Hecke polynomial.** The rank over `PadicAlgCl 2` of the extended Tate
action of the evaluation `w` of `P` is twice the complex rank of `P` on `S₂(Γ_Δ(N))`. -/
theorem tate_rank_eq {P : PolynomialAt N} {w : EndJ} (hw : Evaluates Δ P w) :
    Module.finrank Lp (LinearMap.range (extendedAction Δ 2 Lp w)) =
      2 * Module.finrank ℂ (LinearMap.range (cuspHeckeEval N Δ ∅ P)) := by
  obtain ⟨n, A, eC, eT, hC, hT⟩ := exists_integral_goodOperator_matrices N Δ ∅ 2 Lp
  obtain ⟨B, h₁, k₁⟩ := matrix_of_evaluates A eC eT hC hT hw
  have : FiniteDimensional ℂ U := finiteDimensional_intermediateCuspForms N Δ
  rw [finrank_range_eq_rank eT _ _ k₁, ← finrank_range_prodMap,
    finrank_range_eq_rank eC _ _ h₁, Matrix.transpose_map, Matrix.rank_transpose,
    rank_intMatrix_map (K := Lp), rank_intMatrix_map (K := ℂ)]

#print axioms tate_rank_eq

end Paper60.Lemma82
