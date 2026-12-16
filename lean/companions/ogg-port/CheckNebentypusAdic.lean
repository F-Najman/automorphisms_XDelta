import CheckNebentypusSpan
import Theorems.Thm_GaloisRepAdic_isFlatAt_of_surjective_tateModule_of_forall_exists_finiteFlat_pi_torsion
import Theorems.Thm_ModularCurve_exists_finiteFlat_prolongation_pi_torsion_pic0_qExpFunctionField_of_not_dvd
import Theorems.Thm_CuspForm_IsEigenformWith_exists_galoisRepAdic_charpoly_frobenius_eq_tateModule_jOne_quotient
import Theorems.Thm_CuspForm_norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen

/-! # Irreducibility of a weight-two adic model with arbitrary nebentypus

Use the finite-flat Γ₁ quotient as a companion and transfer the generic
span by Chebotarev. The scalar extension argument is adapted from FLT's
`S_RibetIrr_span_range_baseChange_eq_top_of_companion` (Apache 2.0,
see FLT-LICENSE). No residual irreducibility hypothesis is needed. -/

open P2MW.S_RibetIrr_span_range_baseChange_eq_top_of_companion
open RibetIrr.Companion IsLocalRing Polynomial ModularFormClass
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Nebentypus
noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

private theorem transfer_span
    (𝒪' : Type) [CommRing 𝒪'] [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪']
    (K : Type) [Field K] [Algebra 𝒪' K] [IsFractionRing 𝒪' K]
    (ρ : GaloisRepAdic 𝒪')
    (𝒪'' : Type) [CommRing 𝒪''] [IsDomain 𝒪''] [IsDiscreteValuationRing 𝒪'']
    (φ : 𝒪' →+* 𝒪'') (hφ : IsLocalHom φ)
    (K'' : Type) [Field K''] [Algebra 𝒪'' K''] [IsFractionRing 𝒪'' K''] [Algebra K K'']
    [Algebra 𝒪' K''] [IsScalarTower 𝒪' K K'']
    (hcomp : ∀ a, algebraMap 𝒪' K'' a = algebraMap 𝒪'' K'' (φ a))
    (ρχ : GaloisRepAdic 𝒪'')
    (hch : ∀ σ, LinearMap.charpoly ((ρ.baseChangeAlong φ hφ).ρ σ) =
      LinearMap.charpoly (ρχ.ρ σ))
    (hχtop : Submodule.span K'' (Set.range fun σ => (ρχ.ρ σ).baseChange K'') = ⊤) :
    Submodule.span K (Set.range fun σ => (ρ.ρ σ).baseChange K) = ⊤ := by

  have hfr1 : Module.finrank K'' (K'' ⊗[𝒪''] (ρ.baseChangeAlong φ hφ).V) = 2 := by
    rw [Module.finrank_baseChange, (ρ.baseChangeAlong φ hφ).finrank_eq]
  have hfr2 : Module.finrank K'' (K'' ⊗[𝒪''] ρχ.V) = 2 := by
    rw [Module.finrank_baseChange, ρχ.finrank_eq]
  have hchK : ∀ g, LinearMap.charpoly (genAction (ρ.baseChangeAlong φ hφ) K'' g) =
      LinearMap.charpoly (genAction ρχ K'' g) := by
    intro g
    show LinearMap.charpoly (((ρ.baseChangeAlong φ hφ).ρ g).baseChange K'') =
      LinearMap.charpoly ((ρχ.ρ g).baseChange K'')
    rw [LinearMap.charpoly_baseChange, LinearMap.charpoly_baseChange, hch]
  have hχK : Submodule.span K'' (Set.range ⇑(genAction ρχ K'')) = ⊤ := hχtop
  have htop'' : Submodule.span K'' (Set.range ⇑(genAction (ρ.baseChangeAlong φ hφ) K'')) = ⊤ :=
    RibetIrr.Transfer.span_range_eq_top_of_charpoly_eq_of_span_range_eq_top
      (genAction (ρ.baseChangeAlong φ hφ) K'') (genAction ρχ K'') hfr1 hfr2 hchK hχK

  obtain ⟨e, he⟩ := exists_genericFibre_equiv φ hφ ρ K'' hcomp
  have htopK'' : Submodule.span K''
      (Set.range fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ =>
        (ρ.ρ σ).baseChange K'') = ⊤ :=
    span_range_eq_top_of_equiv e (fun σ => ((ρ.baseChangeAlong φ hφ).ρ σ).baseChange K'')
      (fun σ => (ρ.ρ σ).baseChange K'') he htop''
  obtain ⟨e₂, he₂⟩ := exists_cancel_equiv 𝒪' K K'' ρ.V
  have htop2 : Submodule.span K''
      (Set.range fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ =>
        ((ρ.ρ σ).baseChange K).baseChange K'') = ⊤ :=
    span_range_eq_top_of_equiv e₂.symm (fun σ => (ρ.ρ σ).baseChange K'')
      (fun σ => ((ρ.ρ σ).baseChange K).baseChange K'')
      (fun σ x => by
        apply e₂.injective
        rw [LinearEquiv.apply_symm_apply, he₂, LinearEquiv.apply_symm_apply]) htopK''
  exact (Representation.span_range_baseChange_eq_top_iff (K := K'') (genAction ρ K)).mp htop2

/-- Ribet irreducibility for a characteristic-zero realization of a
primitive Γ₁ form, with any finite omission set containing the Tate prime. -/
theorem span_of_primitiveForm
    {M : ℕ} [NeZero M] {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (hg : CuspForm.IsPrimitiveForm ε g)
    (p : ℕ) [Fact p.Prime] (S : Finset ℕ) (hpS : p ∈ S)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] [Finite (ResidueField O')]
    [CharZero O'] (hpO' : (p : O') ∈ maximalIdeal O')
    (K : Type) [Field K] [Algebra O' K] [IsFractionRing O' K]
    (R : Type) [CommRing R] [IsDomain R] [Module.Finite ℤ R]
    (toC : R →+* ℂ) (htoC : Function.Injective toC) (φ : R →+* O')
    (b e : ℕ → R)
    (hb : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S → toC (b ℓ) = qCoeff g ℓ)
    (he : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S → toC (e ℓ) = ε (ℓ : ZMod M))
    (ρ : GaloisRepAdic O')
    (hρ : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S →
      ∀ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ →
        ∀ σ : Gal, A.IsFrobeniusAt σ ℓ →
          LinearMap.charpoly (ρ.ρ σ) =
            X ^ 2 - C (φ (b ℓ)) * X + C (φ (e ℓ) * (ℓ : O')))
    (hpM : ¬ p ∣ M) :
    Submodule.span K (Set.range fun σ => (ρ.ρ σ).baseChange K) = ⊤ := by
  classical
  obtain ⟨O'', i1, i2, i3, i4, i5, i6, i7, i8, i9, hinj, ρT, hcp, hunr, iZp, K₀, iFK, iAK,
      iFrK, iZpK, iSTK, π, hπsurj, hπeq⟩ :=
    CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_tateModule_jOne_quotient
      hg.isEigenformWith p S hpS O' hpO' R toC htoC φ b e hb he
  have hpO'' : (p : O'') ∈ maximalIdeal O'' := by
    simpa only [map_natCast] using map_nonunit (algebraMap O' O'') (p : O') hpO'
  have : Module.Finite ℤ_[p] (TateModule p (ModularCurve.JOne M)) :=
    ModularCurve.moduleFinite_padicInt_tateModule_jOne M p
  have hflatT : ρT.IsFlatAt p := by
    refine GaloisRepAdic.isFlatAt_of_surjective_tateModule_of_forall_exists_finiteFlat_pi_torsion p
      (J := ModularCurve.JOne M) (fun n b' => ?_) O'' hpO'' K₀ ρT π hπsurj hπeq
    exact ModularCurve.exists_finiteFlat_prolongation_pi_torsion_pic0_qExpFunctionField_of_not_dvd M
      (CongruenceSubgroup.Gamma1 M) le_rfl (by
        intro x hx
        rw [CongruenceSubgroup.Gamma1_mem] at hx
        exact CongruenceSubgroup.Gamma0_mem.mpr hx.2.2) p hpM b' n
  let j := algebraMap O' O''
  let F := FractionRing O''
  have hinjF : Function.Injective (algebraMap O' F) :=
    (IsFractionRing.injective O'' F).comp hinj
  let : Algebra K F := (IsFractionRing.lift hinjF).toAlgebra
  have : IsScalarTower O' K F := IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap O' F x = IsFractionRing.lift hinjF (algebraMap O' K x)
    rw [IsFractionRing.lift_algebraMap]
  refine transfer_span O' K ρ O'' j i9 F (fun _ => rfl) ρT ?_ ?_
  · refine GaloisRepAdic.charpoly_eq_of_charpoly_frobenius_eq _ _ (S ∪ M.primeFactors) ?_
    intro q hq hqE B t hB ht
    simp only [Finset.mem_union, not_or] at hqE
    have hqM : ¬ q ∣ M := fun h => hqE.2 (Nat.mem_primeFactors.mpr ⟨hq, h, NeZero.ne M⟩)
    rw [charpoly_baseChangeAlong, hρ q hq hqM hqE.1 B hB t ht, hcp q hq hqM hqE.1 B hB t ht]
    simp only [j, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C]
  refine span_of_split_traces p M O'' F ρT hpO'' hpM hunr hflatT (fun q => j (φ (b q))) S ?_ ?_
  · intro q hq hqS hqM hq1 P hP s hs
    have h₁ : e q = 1 := htoC (by rw [he q hq hqM hqS, hq1, map_one, map_one])
    rw [hcp q hq hqM hqS P hP s hs, h₁, map_one, one_mul, map_natCast]
  · intro q hq hqS hqM _ hbad
    have hφ := RibetIrr.TraceShape.injective_of_isIntegral_int φ
    have heq : b q = (q : R) + 1 := by
      apply hφ
      apply hinj
      rw [map_add, map_natCast, map_one, map_add, map_natCast, map_one]
      exact hbad
    have hg₀ : g ≠ 0 := by
      intro hz
      have h := hg.isEigenformWith.qCoeff_one
      simp [hz, ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero] at h
    have hlt := CuspForm.norm_sq_lt_of_hasNebentypus_qCoeff_hecke_eigen M 2 ε g hg₀
      hg.isEigenformWith.hasNebentypus hq hqM (qCoeff g q)
      (hg.isEigenformWith.hecke_of_not_dvd hq hqM)
    rw [← hb q hq hqM hqS, heq, map_add, map_natCast, map_one, ← Nat.cast_succ, Complex.norm_natCast,
      sub_self, zpow_zero, mul_one, Nat.cast_succ] at hlt
    exact lt_irrefl _ hlt

#print axioms span_of_primitiveForm

end
end Paper60.OggPort.Nebentypus
