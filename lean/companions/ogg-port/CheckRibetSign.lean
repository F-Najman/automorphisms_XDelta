import CheckPrimitiveDirichletTwistConverse
import CheckGoodFrobeniusDensity
import CheckIntermediateTateContinuity
import Paper60.CMBridgeWork.RibetEuler
import Paper60.CMBridgeWork.RibetRestriction
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Quadratic.Character

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti.Multiquadratic ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section Sign

variable {d : ℤ} (hd : Int.IsFundamentalDiscr d) [NeZero d.natAbs]
    (κ : CyclotomicField d.natAbs ℚ →ₐ[ℚ] ℚbar)

/-- The sign on the absolute Galois group cut out by a fundamental discriminant. -/
def cmSign : Gal →* ℤˣ :=
  (fundamentalDiscriminantChar d hd).toUnitHom.comp (levelCyclotomicCharacter d.natAbs κ)

theorem cmSign_continuous : Continuous (cmSign hd κ) :=
  continuous_comp_levelCyclotomicCharacter d.natAbs κ
    (fundamentalDiscriminantChar d hd).toUnitHom

theorem cmSign_surj_neg (hn : d < 0) : ∃ t : Gal, cmSign hd κ t = -1 := by
  obtain ⟨t,ht⟩ := levelCyclotomicCharacter_surjective d.natAbs κ (-1)
  refine ⟨t, Units.ext ?_⟩
  rw [cmSign, MonoidHom.comp_apply,ht]
  change fundamentalDiscriminantChar d hd ((↑(-1 : (ZMod d.natAbs)ˣ)) : ZMod d.natAbs) = -1
  rw [Units.val_neg,Units.val_one,fundamentalDiscriminantChar_neg_one,Int.sign_eq_neg_one_of_neg hn]

theorem cmSign_frobenius {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓd : ¬ ℓ ∣ d.natAbs)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ) (s : Gal) (hs : A.IsFrobeniusAt s ℓ) :
    (cmSign hd κ s : ℤ) = TauCeti.kroneckerSym d ℓ := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  rw [cmSign,MonoidHom.comp_apply,levelCyclotomicCharacter_of_isFrobeniusAt _ _ hℓd A hA s hs]
  change fundamentalDiscriminantChar d hd (↑(primeDiamond hℓd) : ZMod d.natAbs) = _
  rw [primeDiamond,ZMod.coe_unitOfCoprime]
  simpa only [Int.cast_natCast] using fundamentalDiscriminantChar_intCast hd (ℓ : ℤ)

/-- This is the actual subgroup fixing a square root of the discriminant. -/
theorem mem_cmSign_ker_iff {z : ℚbar} (hz : z^2 = (d : ℚbar)) (s : Gal) :
    s ∈ (cmSign hd κ).ker ↔ s z = z := by
  let : IsCyclotomicExtension {d.natAbs} ℚ (CyclotomicField d.natAbs ℚ) :=
    CyclotomicField.isCyclotomicExtension d.natAbs ℚ
  have hζ : IsPrimitiveRoot (κ (levelCyclotomicRoot d.natAbs)) d.natAbs :=
    (IsCyclotomicExtension.zeta_spec d.natAbs ℚ _).map_of_injective κ.injective
  let y := DirichletCharacter.gaussSumOfPrimitiveRoot (fundamentalDiscriminantChar d hd) hζ
  have hy : y^2 = (d : ℚbar) := gaussSumOfPrimitiveRoot_fundamentalDiscriminantChar_sq hd hζ
  have he : MulAction.stabilizer Gal y = (cmSign hd κ).ker :=
    DirichletCharacter.stabilizer_gaussSumOfPrimitiveRoot _
      (isPrimitive_fundamentalDiscriminantChar hd) hζ
  rw [← he,MulAction.mem_stabilizer_iff,AlgEquiv.smul_def]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hz.symm) with e|e
  · rw [e]
  · rw [e,map_neg,neg_inj]

end Sign

section Trace

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [TopologicalSpace k] [T2Space k]
    {N D : ℕ} [NeZero N] (hd : Int.IsFundamentalDiscr (-(D : ℤ)))
    [NeZero (-(D : ℤ)).natAbs] (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)

/-- The inert-prime definition of CM implies vanishing of the trace everywhere
off the quadratic subgroup, by density of the good Frobenius conjugates. -/
theorem vanishesOff_cmSign (g : Newform N 2) (hg : CMThetaForms.HasCMBy g D)
    (ρ : Representation k Gal V) (ι : ℂ →+* k) (B : Finset ℕ)
    (h₂ : Module.finrank k V = 2)
    (hc : Continuous (fun s : Gal ↦ LinearMap.trace k V (ρ s)))
    (hf : ClassicalPrimitiveFrobenius g.dirichletLift g.toCuspForm ρ ι B) :
    VanishesOff ρ (cmSign hd κ).ker := by
  let S := B ∪ N.primeFactors ∪ (-(D : ℤ)).natAbs.primeFactors
  let T := {s : Gal | LinearMap.trace k V (ρ s) = 0} ∪ {s | cmSign hd κ s = 1}
  have ht : IsClosed T :=
    (isClosed_eq hc continuous_const).union (isClosed_eq (cmSign_continuous hd κ) continuous_const)
  have he : {σ : Gal | ∃ (ℓ : ℕ) (A : ValuationSubring ℚbar)
      (τ r : Gal), ℓ.Prime ∧ ℓ ∉ S ∧ A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt τ ℓ ∧
        σ = r * τ * r⁻¹} ⊆ T := by
    rintro _ ⟨ℓ,A,τ,r,hℓ,hS,hA,hτ,rfl⟩
    simp only [S,Finset.mem_union,not_or] at hS
    have hN : ¬ ℓ ∣ N := fun h ↦ hS.1.2 (Nat.mem_primeFactors.mpr ⟨hℓ,h,NeZero.ne _⟩)
    have hD : ¬ ℓ ∣ (-(D : ℤ)).natAbs :=
      fun h ↦ hS.2 (Nat.mem_primeFactors.mpr ⟨hℓ,h,NeZero.ne _⟩)
    rcases Int.units_eq_one_or (cmSign hd κ τ) with e|e
    · right
      change cmSign hd κ (r * τ * r⁻¹) = 1
      rw [map_mul,map_mul,e,mul_one,map_inv,mul_inv_cancel]
    left
    have hk : TauCeti.kroneckerSym (-(D : ℤ)) ℓ = -1 := by
      rw [← cmSign_frobenius hd κ hℓ hD A hA τ hτ,e]; rfl
    have h0 : qCoeff g.toCuspForm ℓ = 0 := hg ℓ hℓ hN hk
    have e₁ := (trace_det_of_rankTwo_charpoly (ρ τ) _ _ h₂
      (hf ℓ hℓ hN hS.1.1 A hA τ hτ)).1
    change LinearMap.trace k V (ρ (r * τ * r⁻¹)) = 0
    rw [ρ.map_mul,ρ.map_mul,LinearMap.trace_mul_comm k (ρ r * ρ τ) (ρ r⁻¹),← mul_assoc,
      ← ρ.map_mul,inv_mul_cancel,ρ.map_one,one_mul,e₁,h0,map_zero]
  intro s hs
  exact (closure_minimal he ht (dense_goodFrobeniusConjugates S s)).resolve_right hs

end Trace

#print axioms cmSign_frobenius
#print axioms mem_cmSign_ker_iff
#print axioms vanishesOff_cmSign

end
end Paper60.OggPort
