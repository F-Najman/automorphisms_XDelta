import CheckFullNormEigen
import CheckHeckePacketTrace

/-! # The norm of one arithmetic Hecke system under any complex embedding

Apply the integral comparison to the whole system of simultaneous
eigenvalues, including the diamonds. The transposed matrices have a
nonzero common eigenspace on Tate, so the system occurs on a classical
degeneracy vector under the specified embedding.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open IndependentWork.HeckeInclusion
open scoped TensorProduct Matrix ComplexConjugate Classical

noncomputable section

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [Algebra ℤ_[p] k]
local notation "C" => CuspForm (CohCarrier.GammaH M H) 2
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "op" => intermediateGoodTateOperator M H S p k
local notation "cop" => cuspHeckeGenerator M H S

/-- The embedding is prescribed, including on the coefficient ring of the
form. The omitted set S may be arbitrary. -/
theorem exists_complex_eigenform_of_tate (τ : k →+* ℂ) (a : I) :
    ∃ x : C, x ≠ 0 ∧ ∀ j, cop j x = τ (a.val j) • x := by
  obtain ⟨n, A, eC, eT, hC, hT⟩ := exists_integral_goodOperator_matrices M H S p k
  obtain ⟨m, levels, hlevels, chars, forms, G, _, _, _, _, hli, hspan, hHecke, hdiamond, _⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      M H 2
  let α := Σ i : Fin m, ↥(M / levels i).divisors
  let d (j : GoodHeckeGen M S) (v : α) :=
    primitivePacket M S (hlevels v.1) (chars v.1) (forms v.1) j
  let b₀ : Module.Basis α ℂ C := Module.Basis.mk hli hspan.ge
  have hb₀ (j : GoodHeckeGen M S) (v : α) : cop j (b₀ v) = d j v • b₀ v := by
    have hd := (Nat.mem_divisors.mp v.2.property).1
    rw [show b₀ v = G v.1 v.2 from Module.Basis.mk_apply hli hspan.ge v]
    rcases j with ℓ | u
    · exact hHecke ℓ ℓ.property.1 ℓ.property.2.1 v.1 v.2 hd
    · exact hdiamond u v.1 v.2 hd
  let A' (j : GoodHeckeGen M S) := (A j).map (Int.castRingHom k)
  let b := (b₀.prod b₀).map eC
  have hb (j : GoodHeckeGen M S) (v : α ⊕ α) :
      ((A' j).map τ).mulVec (b v) = d j (Sum.elim id id v) • b v := by
    have he : (A' j).map τ = (A j).map (Int.castRingHom ℂ) := by
      ext i l
      exact map_intCast τ _
    rw [he, Module.Basis.map_apply, ← hC, ← map_smul eC]
    apply congrArg eC
    cases v <;> simp [hb₀]
  let f := RingHom.id k
  let U := OldformMultiplicity.jointEigenspace (fun j => ((A' j).map f)ᵀ) (fun j => f (a.val j))
  have hu : U ≠ ⊥ := by
    obtain ⟨v, hmem, hv⟩ := (Submodule.ne_bot_iff _).mp a.property
    refine (Submodule.ne_bot_iff _).mpr ⟨eT v, ?_, (map_ne_zero_iff eT eT.injective).mpr hv⟩
    simp only [U, OldformMultiplicity.jointEigenspace, Submodule.mem_iInf,
      Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    intro j
    have he := hT j v
    rw [mem_heckeEigenspace_iff.mp hmem j, map_smul] at he
    exact he.symm
  have hdim := OldformMultiplicity.finrank_jointEigenspace_transpose_eq_card_of_basis
    τ f τ.injective Function.injective_id A' a.val b (fun j v => d j (Sum.elim id id v)) hb
  have hpos : 0 < Module.finrank k U := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hu)
  rw [hdim] at hpos
  obtain ⟨v, hv⟩ := Classical.choice (Nat.card_pos_iff.mp hpos).1
  let i := Sum.elim id id v
  exact ⟨b₀ i, b₀.ne_zero i, fun j => (hb₀ j i).trans (by rw [show d j i = _ from hv j])⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ M) (ho : ℓ ∉ S)
variable (τ : k →+* ℂ)
local notation "t" => (Sum.inl ⟨ℓ, Fact.out, hg, ho⟩ : GoodHeckeGen M S)
local notation "u" => (primeDiamond hg)⁻¹
local notation "h₁" => gamma1_le_gammaDelta M H
local notation "h₀" => gammaDelta_le_gamma0 M H

theorem packet_adjoint_eq_conj (a : I) :
    τ (a.val (.inr u)) * τ (a.val t) = conj (τ (a.val t)) := by
  obtain ⟨x, hx, he⟩ := exists_complex_eigenform_of_tate τ a
  let e := DiamondCompare.identify M H
  have hy : e x ≠ 0 := (map_ne_zero_iff e e.injective).mpr hx
  have ht : e.conjRingEquiv (cop t) = heckeH h₁ h₀ ℓ := by
    let j : GoodHeckeGen M ∅ := .inl ⟨ℓ, Fact.out, hg, Set.notMem_empty _⟩
    change e.conjRingEquiv (cuspHeckeGenerator M H ∅ j) = _
    rw [← cuspHeckeEval_X]
    exact DiamondCompare.eval_hecke M H Fact.out hg
  have hT : heckeH h₁ h₀ ℓ (e x) = τ (a.val t) • e x := by
    rw [← ht]
    change e (cop t (e.symm (e x))) = _
    rw [e.symm_apply_apply, he, map_smul]
  have hD : diamondH h₁ h₀ u (e x) = τ (a.val (.inr u)) • e x := by
    rw [← DiamondCompare.compare_diamond]
    change e (cop (.inr u) (e.symm (e x))) = _
    rw [e.symm_apply_apply, he, map_smul]
  have hadj := adjoint_heckeH_eigen M H ℓ hg hT
  rw [mul_apply_eq_comp, hT, map_smul, hD, smul_smul, mul_comm] at hadj
  exact (smul_left_injective ℂ hy) hadj

theorem packetNorm_eq_norm_sq (a : I) :
    τ (packetNorm ℓ hg ho a) = ((‖τ (a.val t)‖ ^ 2 : ℝ) : ℂ) := by
  rw [packetNorm, map_mul, map_pow, pow_two, mul_assoc, mul_comm (τ (a.val t)) (τ (a.val (.inr u))),
    packet_adjoint_eq_conj ℓ hg ho τ a, Complex.mul_conj, Complex.normSq_eq_norm_sq]

#print axioms exists_complex_eigenform_of_tate
#print axioms packet_adjoint_eq_conj
#print axioms packetNorm_eq_norm_sq

end
end Paper60.OggPort
