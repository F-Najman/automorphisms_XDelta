import CheckSquarefreeTateSelfTwist
import CheckGaloisCharacterCyclotomicConductor
import CheckPrimitiveIrreducibilityProjectiveTrace
import CheckPrimitiveIrreducibilityRibet
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.PrimitiveDiscriminant

/-! Ordinary irreducibility implies irreducibility on every open subgroup
for a squarefree-level primitive packet with trivial nebentypus. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve ModularFormClass Paper60.OggHecke TauCeti.Multiquadratic
open scoped TensorProduct

noncomputable section

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k]
variable {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
variable (hg : CuspForm.IsPrimitiveForm 1 g) (hS : S.Finite)
variable (htriv : ∀ u ∈ H, DirichletCharacter.changeLevel (dvd_refl N)
  (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1)

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) 1 g)
variable (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket N S (dvd_refl N) 1 g)).range →+* k)
local notation "a" => intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv f
local notation "E" => heckeEigenspace (intermediateGoodTateOperator N H S p k) (Subtype.val a)
local notation "ρ" => intermediateTateEigenrepresentation N H S p k a

include H hg hS htriv f

local instance : AddCommGroup E := Submodule.addCommGroup _

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The arithmetic primitive block of trivial nebentypus and squarefree
level has no nontrivial continuous quadratic self-twist. -/
theorem squarefree_primitiveTate_no_quadraticSelfTwist
    (hN : Squarefree N) (χ : Gal →* kˣ) (hχ : Continuous χ)
    (hχ₀ : χ ≠ 1) (hχ₂ : ∀ s, χ s ^ 2 = 1) :
    IsEmpty ((ρ).Equiv (scalarTwist ρ χ)) := by
  obtain ⟨m, hm, κ, ε, hε, hε₂, hfactor⟩ :=
    exists_primitiveQuadraticDirichletCharacter χ (Units.continuous_val.comp hχ) hχ₂
  let : NeZero m := ⟨hm.ne'⟩
  have hm₁ : 1 < m := by
    by_contra! h
    have hc : ε.conductor = 1 := (DirichletCharacter.isPrimitive_def ε).mp hε |>.trans (by omega)
    have hε₁ := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc
    exact hχ₀ ((dirichletCharacter_eq_one_iff_galoisCharacter_eq_one χ κ ε hfactor).mp hε₁)
  have hequad : ε.IsQuadratic := by
    intro x
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      have hh := DFunLike.congr_fun hε₂ (u : ZMod m)
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hh
      exact Or.inr (sq_eq_one_iff.mp hh)
    · exact Or.inl (ε.map_nonunit hx)
  obtain ⟨D, ⟨hD, hDm, hval⟩, _⟩ := hequad.existsUnique_isFundamentalDiscr_apply_eq
  have hDm' := hDm.trans ((DirichletCharacter.isPrimitive_def ε).mp hε)
  subst m
  let ψ := fundamentalDiscriminantCharCast ℂ D hD
  have hψ := isPrimitive_fundamentalDiscriminantCharCast (R := ℂ) hD
  have hψ₂ := (fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) hD).sq_eq_one
  refine ⟨fun e => not_primitiveTate_quadraticSelfTwist_of_squarefree N H S p k hg hS htriv f ρ
    (fun q hq hqN hqS hqp A hA s hs =>
      primitiveTate_trace_frobenius_of_trivialNebentypus N H S p k hg hS htriv f
        hq hqN hqS hqp A hA s hs)
    hN χ hm₁ ψ hψ hψ₂ ?_ ⟨e.symm⟩⟩
  intro q hq hqm A hA s hs hneg
  let : Fact q.Prime := ⟨hq⟩
  let z := fundamentalDiscriminantChar D hD (q : ZMod D.natAbs)
  have hz : z = -1 := Int.cast_injective (by simpa only [Int.cast_neg, Int.cast_one] using
    (show (z : ℂ) = -1 from hneg))
  have hv := hval (q : ℤ) (Nat.isCoprime_iff_coprime.mpr hqm)
  rw [galoisCharacter_of_isFrobeniusAt_of_primitiveDirichletCharacter χ κ ε hfactor
    (hq.coprime_iff_not_dvd.mp hqm) A hA s hs]
  change ε (q : ZMod D.natAbs) = -1
  simpa only [Int.cast_natCast, fundamentalDiscriminantCharCast_apply, z, hz, Int.cast_neg,
    Int.cast_one] using hv

set_option maxHeartbeats 1000000 in
/-- At squarefree level and trivial nebentypus the actual rank-two Tate
block stays irreducible on every open subgroup once it is irreducible
over the absolute Galois group. -/
theorem irreducible_on_open_subgroup_of_squarefree_primitiveTate
    [IsTopologicalRing k] (hc : Continuous (algebraMap ℤ_[p] k))
    (hN : Squarefree N) (hirr : Representation.IsIrreducible ρ)
    (J : Subgroup Gal) (hJ : IsOpen (J : Set Gal)) :
    Representation.IsIrreducible ((ρ).comp J.subtype) :=
  irreducible_on_open_subgroup_of_primitivePacket N H S p k hc hS hg htriv f hirr
    (squarefree_primitiveTate_no_quadraticSelfTwist N H S p k hg hS htriv f hN) J hJ

#print axioms squarefree_primitiveTate_no_quadraticSelfTwist
#print axioms irreducible_on_open_subgroup_of_squarefree_primitiveTate

end
end Paper60.OggPort
