import CheckFullNormTrace

/-! # Squared Hecke eigenvalues in §4

Compute the complex norm trace in any eigenbasis at the given prime.
In particular the basis obtained from primitive forms counts all
degeneracy indices at once, also at nonsquarefree level.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open IndependentWork.HeckeInclusion TauCeti HeckeRing.GL2 ModularFormClass
open scoped TensorProduct InnerProductSpace ComplexConjugate

noncomputable section

private theorem adjoint_eigen_of_commute {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (F G : Module.End ℂ V)
    (hadj : ∀ x y, c.inner (G x) y = c.inner x (F y))
    (hcomm : ∀ x, F (G x) = G (F x))
    {x : V} {a : ℂ} (hx : F x = a • x) : G x = conj a • x := by
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  have ha : ∀ y, ⟪G x, y⟫_ℂ = ⟪x, F y⟫_ℂ := hadj x
  let y := G x - conj a • x
  have hy : F y = a • y := by
    simp only [y, map_sub, hcomm, hx, map_smul, smul_sub, smul_comm a (conj a)]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪G x - conj a • x, y⟫_ℂ = 0
  rw [inner_sub_left, ha, hy, inner_smul_right, inner_smul_left, starRingEnd_self_apply, sub_self]

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (τ : k →+* ℂ)
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "B" => intermediateJacobianAutTate N Δ p k (arithmeticDiamond N Δ (primeDiamond hg)) * T
local notation "S" => SH (gammaDelta N Δ)
local notation "h₁" => gamma1_le_gammaDelta N Δ
local notation "h₀" => gammaDelta_le_gamma0 N Δ
local notation "hℓ" => (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg

theorem adjoint_heckeH_eigen {x : S} {a : ℂ} (hx : heckeH h₁ h₀ ℓ x = a • x) :
    (diamondH h₁ h₀ (primeDiamond hg)⁻¹ * heckeH h₁ h₀ ℓ) x = conj a • x := by
  refine adjoint_eigen_of_commute (peterssonCoreH h₁) (heckeH h₁ h₀ ℓ)
    (diamondH h₁ h₀ (primeDiamond hg)⁻¹ * heckeH h₁ h₀ ℓ) (peterssonCoreH_adj h₁ h₀ hℓ) ?_ hx
  intro y
  apply resH_injective h₁
  simp only [mul_apply_eq_comp, resH_heckeH, resH_diamondH]
  exact LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 ℓ (primeDiamond hg)⁻¹).eq
    (heckeTCuspNat 2 ℓ (resH h₁ y))

variable {I : Type*} [Fintype I]

/-- Orthogonality of the basis is unnecessary. -/
theorem sumSqOp_trace_eq_sum_norm_sq (b : Module.Basis I ℂ S) (a : I → ℂ)
    (ha : ∀ i, heckeH h₁ h₀ ℓ (b i) = a i • b i) :
    LinearMap.trace ℂ S (sumSqOp h₁ h₀ ℓ hℓ) = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have he (i : I) : sumSqOp h₁ h₀ ℓ hℓ (b i) = ((‖a i‖ ^ 2 : ℝ) : ℂ) • b i := by
    have hi := adjoint_heckeH_eigen N Δ ℓ hg (ha i)
    unfold primeDiamond at hi
    rw [sumSqOp, mul_apply_eq_comp, ha i, map_smul,
      hi, smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, he, map_smul]
  simp

/-- The factor 2 counts the two copies in Eichler–Shimura. Each vector
in a good Hecke eigenbasis contributes its own squared eigenvalue norm. -/
theorem heckeNorm_trace_eq_sum_norm_sq (b : Module.Basis I ℂ S) (a : I → ℂ)
    (ha : ∀ i, heckeH h₁ h₀ ℓ (b i) = a i • b i) :
    τ (LinearMap.trace k W (T * B)) = 2 * ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  rw [heckeNorm_trace_eq_sumSqOp, sumSqOp_trace_eq_sum_norm_sq N Δ ℓ hg b a ha]

open scoped ModularForm

/-- One basis works simultaneously for the good primes. The primitive
level L contributes one vector for each positive divisor of N / L. -/
theorem exists_primitiveBasis_norm_trace :
    ∃ (n : ℕ) (L : Fin n → ℕ) (hL : ∀ i, L i ∣ N)
      (ε : (i : Fin n) → DirichletCharacter ℂ (L i))
      (g : (i : Fin n) → CuspForm (CongruenceSubgroup.Gamma1 (L i)) 2)
      (v : Module.Basis (Σ i, ↥(N / L i).divisors) ℂ S),
      (∀ i, CuspForm.IsPrimitiveForm (ε i) (g i)) ∧
      (∀ i j, i ≠ j → L i ≠ L j ∨ ∃ m : ℕ, qCoeff (g i) m ≠ qCoeff (g j) m) ∧
      (∀ i, ∀ u ∈ Δ, DirichletCharacter.changeLevel (hL i) (ε i) (u : ZMod N) = 1) ∧
      (∀ i z, v i z = g i.1 (ModularForm.heckeDiagMatrix i.2 • z)) ∧
      ∀ (q : ℕ) [Fact q.Prime] (hq : ¬ q ∣ N),
        (∀ i, heckeH h₁ h₀ q (v i) = qCoeff (g i.1) q • v i) ∧
        LinearMap.trace ℂ S (sumSqOp h₁ h₀ q ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hq)) =
          ((∑ i, ((N / L i).divisors.card : ℝ) * ‖qCoeff (g i) q‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨n, L, hL, ε, g, G, hp, hs, hd, hdeg, hli, hspan, hT, _, _⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      N Δ 2
  let e := DiamondCompare.identify N Δ
  let v := (Module.Basis.mk hli hspan.ge).map e
  have hv (i : Σ i, ↥(N / L i).divisors) : v i = e (G i.1 i.2) := by
    rw [Module.Basis.map_apply, Module.Basis.mk_apply]
  refine ⟨n, L, hL, ε, g, v, hp, hs, hd, ?_, ?_⟩
  · intro i z
    rw [hv]
    exact hdeg i.1 i.2 (Nat.mem_divisors.mp i.2.property).1 z
  intro q hq hgood
  let j : GoodHeckeGen N ∅ := .inl ⟨q, hq.out, hgood, Set.notMem_empty _⟩
  have he : e.conjRingEquiv (cuspHeckeGenerator N Δ ∅ j) = heckeH h₁ h₀ q := by
    rw [← cuspHeckeEval_X]
    exact DiamondCompare.eval_hecke N Δ hq.out hgood
  have hev (i : Σ i, ↥(N / L i).divisors) :
      heckeH h₁ h₀ q (v i) = qCoeff (g i.1) q • v i := by
    rw [hv, ← he]
    change e (cuspHeckeGenerator N Δ ∅ j (e.symm (e (G i.1 i.2)))) = _
    rw [e.symm_apply_apply, ← map_smul e]
    exact congrArg e (hT q hq.out hgood i.1 i.2 (Nat.mem_divisors.mp i.2.property).1)
  refine ⟨hev, ?_⟩
  rw [sumSqOp_trace_eq_sum_norm_sq N Δ q hgood v (fun i => qCoeff (g i.1) q) hev, Fintype.sum_sigma]
  apply congrArg Complex.ofReal
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ _ : ↥(N / L i).divisors, ‖qCoeff (g i) q‖ ^ 2) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

#print axioms adjoint_heckeH_eigen
#print axioms sumSqOp_trace_eq_sum_norm_sq
#print axioms heckeNorm_trace_eq_sum_norm_sq
#print axioms exists_primitiveBasis_norm_trace

end
end Paper60.OggPort
