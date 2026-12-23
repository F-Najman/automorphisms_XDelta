import CheckOldformPacketSpecialization

/-! Omitting more good primes preserves the actual specialized packet
eigenspace. The equality uses exact dimensions on both sides. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

variable {M L : ℕ} [NeZero M] {S T : Set ℕ} (hST : S ⊆ T)
variable (hL : L ∣ M) {ε : DirichletCharacter ℂ L} {g : CuspForm (CongruenceSubgroup.Gamma1 L) 2}

/-- A generator for the smaller list at the same level is also a generator
for the larger list. -/
def goodHeckeGen_of_omissions_subset : GoodHeckeGen M T → GoodHeckeGen M S
  | .inl q => .inl ⟨q.val, q.property.1, q.property.2.1, fun h => q.property.2.2 (hST h)⟩
  | .inr u => .inr u

omit [NeZero M] in
include hST in
private theorem primitivePacket_omissions_evalRange_le :
    (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M T hL ε g)).range ≤
      (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).range := by
  rintro _ ⟨P, rfl⟩
  refine ⟨MvPolynomial.rename (goodHeckeGen_of_omissions_subset hST) P, ?_⟩
  rw [MvPolynomial.eval₂Hom_rename]
  apply congrArg (fun c => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) c P)
  funext j
  rcases j with q | u <;> rfl

variable {k : Type} [Field k]
variable (ϕ : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket M S hL ε g)).range →+* k)

include hST in
/-- Restrict a packet specialization to the coefficients of the remaining
good primes and the same diamond operators. -/
def primitivePacket_specialization_of_omissions_subset :
    (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M T hL ε g)).range →+* k :=
  ϕ.comp (Subring.inclusion (primitivePacket_omissions_evalRange_le hST hL))

omit [NeZero M] in
theorem primitivePacket_specialization_of_omissions_subset_X (j : GoodHeckeGen M T) :
    primitivePacket_specialization_of_omissions_subset hST hL ϕ
      ((MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (primitivePacket M T hL ε g)).rangeRestrict (MvPolynomial.X j)) =
    ϕ ((MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
      (primitivePacket M S hL ε g)).rangeRestrict
        (MvPolynomial.X (goodHeckeGen_of_omissions_subset hST j))) := by
  unfold primitivePacket_specialization_of_omissions_subset
  rw [RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _) = MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _)
  rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  rcases j with q | u <;> rfl

variable (M) (H : Subgroup (ZMod M)ˣ) (p : ℕ) [Fact p.Prime] [CharZero k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

/-- Passing to a larger finite set of omitted primes leaves the same
submodule of the coefficient-extended intermediate Tate module. -/
theorem intermediateTateEigenspace_eq_of_omissions_subset
    (hg : CuspForm.IsPrimitiveForm ε g) (hT : T.Finite)
    (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1) :
    let a := intermediateTateEigencharacter_of_primitivePacket M H S p k (hT.subset hST) hL hg htriv ϕ
    let ψ := primitivePacket_specialization_of_omissions_subset hST hL ϕ
    let b := intermediateTateEigencharacter_of_primitivePacket M H T p k hT hL hg htriv ψ
    heckeEigenspace (intermediateGoodTateOperator M H S p k) a.val =
      heckeEigenspace (intermediateGoodTateOperator M H T p k) b.val := by
  let a := intermediateTateEigencharacter_of_primitivePacket M H S p k (hT.subset hST) hL hg htriv ϕ
  let ψ := primitivePacket_specialization_of_omissions_subset hST hL ϕ
  let b := intermediateTateEigencharacter_of_primitivePacket M H T p k hT hL hg htriv ψ
  let E := heckeEigenspace (intermediateGoodTateOperator M H S p k) a.val
  let F := heckeEigenspace (intermediateGoodTateOperator M H T p k) b.val
  change E = F
  let : Module.Finite ℤ_[p] (TateModule p (JH M H)) := (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  have ha : Module.finrank k E = 2 * (M / L).divisors.card :=
    finrank_intermediateTateEigenspace_of_primitivePacket M H S p k (hT.subset hST) hL hg htriv ϕ
  have hb : Module.finrank k F = 2 * (M / L).divisors.card :=
    finrank_intermediateTateEigenspace_of_primitivePacket M H T p k hT hL hg htriv ψ
  apply Submodule.eq_of_le_of_finrank_eq ?_ (ha.trans hb.symm)
  intro x hx
  apply mem_heckeEigenspace_iff.mpr
  intro j
  have hv : b.val j = a.val (goodHeckeGen_of_omissions_subset hST j) :=
    primitivePacket_specialization_of_omissions_subset_X hST hL ϕ j
  rw [hv]
  have hx' := mem_heckeEigenspace_iff.mp hx (goodHeckeGen_of_omissions_subset hST j)
  rcases j with q | u
  · exact hx'
  · exact hx'

#print axioms primitivePacket_specialization_of_omissions_subset_X
#print axioms intermediateTateEigenspace_eq_of_omissions_subset

end
end Paper60.OggPort
