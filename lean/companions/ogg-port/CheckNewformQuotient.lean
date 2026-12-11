import CheckNewformMultiplicity

set_option autoImplicit false

/-! # Identifying arithmetic newform quotients

A surjective Galois-equivariant map with a prescribed scalar action for the good
Hecke and diamond operators is surjective from the corresponding source block.
At its primitive level the actual intermediate block has rank two, giving a
Galois isomorphism whenever the quotient has that rank and matching eigenvalues.
-/

namespace Paper60.OggPort

variable {k G J W U : Type*} [Field k] [Monoid G] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

/-- A Hecke-equivariant surjection onto a module with a prescribed scalar action
is already surjective on that joint eigenspace, provided the eigenspaces span. -/
theorem surjective_heckeEigenspace_of_scalar_quotient
    (T : J → Module.End k W) (a : J → k) (f : W →ₗ[k] U)
    (hspan : (⨆ b : J → k, heckeEigenspace T b) = ⊤)
    (hsurj : Function.Surjective f) (hf : ∀ j v, f (T j v) = a j • f v) :
    Function.Surjective (f.comp (heckeEigenspace T a).subtype) := by
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
  apply top_unique
  calc
    ⊤ = (⊤ : Submodule k W).map f := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
    _ = ⨆ b : J → k, (heckeEigenspace T b).map f := by
      rw [← Submodule.map_iSup, hspan]
    _ ≤ (heckeEigenspace T a).map f := by
      refine iSup_le fun b ↦ ?_
      rcases eq_or_ne b a with rfl | hne
      · exact le_rfl
      obtain ⟨j, hj⟩ : ∃ j, b j ≠ a j := by
        by_contra! h
        exact hne (funext h)
      rintro y ⟨x, hx, rfl⟩
      have hh := hf j x
      rw [mem_heckeEigenspace_iff.mp hx j, map_smul] at hh
      have hx₀ : f x = 0 := by
        by_contra hzero
        exact hj ((smul_left_injective k hzero) hh)
      rw [hx₀]
      exact zero_mem _

/-- If the dimensions agree, a Galois-equivariant scalar Hecke quotient
identifies the corresponding eigenspace as a representation. -/
noncomputable def heckeEigenspaceEquiv_scalar_quotient [FiniteDimensional k W] [FiniteDimensional k U]
    (ρ : Representation k G W) (σ : Representation k G U) (T : J → Module.End k W)
    (hρ : ∀ g j, Commute (T j) (ρ g)) (a : J → k)
    (hspan : (⨆ b : J → k, heckeEigenspace T b) = ⊤)
    (f : Representation.IntertwiningMap ρ σ) (hsurj : Function.Surjective f)
    (hf : ∀ j v, f (T j v) = a j • f v)
    (hdim : Module.finrank k (heckeEigenspace T a) = Module.finrank k U) :
    (heckeEigenspaceRepresentation ρ T hρ a).Equiv σ := by
  let l := f.toLinearMap.comp (heckeEigenspace T a).subtype
  have hl : ∀ g v, l (heckeEigenspaceRepresentation ρ T hρ a g v) = σ g (l v) := by
    intro g v
    exact Representation.IntertwiningMap.isIntertwining ρ σ f g v.val
  let f' := l.intertwiningMap_of_isIntertwiningMap (heckeEigenspaceRepresentation ρ T hρ a) σ hl
  have hs : Function.Surjective l :=
    surjective_heckeEigenspace_of_scalar_quotient T a f.toLinearMap hspan hsurj hf
  exact f'.ofBijective ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩

open AlgebraicCurve ModularCurve Paper60.OggHecke

section PrimitiveLevel

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] [Algebra ℤ_[p] F]
  [Algebra ℚ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "T" => intermediateGoodTateOperator M H S p F
local notation "ρ" => intermediateTateRepresentation M H p F

/-- An arithmetic rank-two quotient at its primitive level agrees with the
actual Tate block as soon as the quotient map preserves the native Hecke and
diamond eigenvalues. The eigenvalues in the hypothesis use the labels of `T`. -/
noncomputable def intermediateTateEigenrepresentation_equiv_of_primitiveQuotient
    [IsAlgClosed F] (hS : S.Finite)
    {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (hg : CuspForm.IsPrimitiveForm ε g)
    (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl M) ε (u : ZMod M) = 1)
    (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε g)).range →+* F)
    {V : Type} [AddCommGroup V] [Module F V] (σ : Representation F Gal V)
    (hd : Module.finrank F V = 2) (π : Representation.IntertwiningMap ρ σ)
    (hπ : Function.Surjective π)
    (hscalar : ∀ j v, π (T j v) =
      (intermediateTateEigencharacter_of_primitivePacket M H S p F hS
        (dvd_refl M) hg htriv f).val j • π v) :
    let a := intermediateTateEigencharacter_of_primitivePacket M H S p F hS
      (dvd_refl M) hg htriv f
    (intermediateTateEigenrepresentation M H S p F a).Equiv σ := by
  have : Module.Finite ℤ_[p] (TateModule p (JH M H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by rw [hd]; decide)
  let a := intermediateTateEigencharacter_of_primitivePacket M H S p F hS
    (dvd_refl M) hg htriv f
  have hspan : (⨆ b : GoodHeckeGen M S → F, heckeEigenspace T b) = ⊤ :=
    heckeEigenspace_iSup_eq_top_of_isSemisimple T
      (fun i j _ => intermediateGoodTate_commute M H S p F i j)
      (intermediateGoodTate_isSemisimple M H S p F)
  have he : Module.finrank F (heckeEigenspace T a.val) = Module.finrank F V := by
    rw [hd]
    have he := finrank_intermediateTateEigenspace_of_primitivePacket M H S p F hS
      (dvd_refl M) hg htriv f
    change Module.finrank F (heckeEigenspace T a.val) = 2 * (M / M).divisors.card at he
    simpa [Nat.div_self (NeZero.pos M)] using he
  exact heckeEigenspaceEquiv_scalar_quotient ρ σ T
    (fun s j => intermediateGoodTate_commute_galois M H S p F j s) a.val hspan π hπ hscalar he

end PrimitiveLevel

#print axioms surjective_heckeEigenspace_of_scalar_quotient
#print axioms heckeEigenspaceEquiv_scalar_quotient
#print axioms intermediateTateEigenrepresentation_equiv_of_primitiveQuotient

end Paper60.OggPort
