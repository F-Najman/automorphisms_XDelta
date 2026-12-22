import S3TwistTrace

/-! Semisimple representatives of the classical weight-two Tate blocks, at all primes. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Paper60.Twist
noncomputable section

open Paper60.OggPort HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti Paper60.CMBridgeWork.DimensionBridge ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)
variable {N R : ℕ} [NeZero N] [NeZero R] (F : Newform N 2) (G : Newform R 2)
  (p : ℕ) [Fact p.Prime]
local notation "k" => PadicAlgCl p

section Representation
variable {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] [FiniteDimensional (PadicAlgCl p) V]
    (ι : ℂ →+* PadicAlgCl p) (ρ : Representation (PadicAlgCl p) (Qb ≃ₐ[ℚ] Qb) V)

/-- Semisimple representation attached to a newform in the paper’s normalization.
Unramifiedness and the Frobenius law are imposed at every prime away from Np. -/
structure Attached : Prop where
  rank : Module.finrank k V = 2
  semisimple : ρ.IsSemisimpleRepresentation
  continuous : ∃ b : Module.Basis (Fin 2) k V, Continuous fun s => LinearMap.toMatrix b b (ρ s)
  unramified : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
    ∀ A : ValuationSubring Qb, A.LiesOverPrime ℓ → ∀ s ∈ A.inertiaSubgroupIn ℚ, ρ s = 1
  frobenius : ClassicalPrimitiveFrobenius F.dirichletLift F.toCuspForm ρ ι {p}

omit [FiniteDimensional k V] in
theorem continuous_character {b : Module.Basis (Fin 2) k V}
    (h : Continuous fun s => LinearMap.toMatrix b b (ρ s)) : Continuous ρ.character := by
  apply h.matrix_trace.congr
  intro s
  exact (LinearMap.trace_eq_matrix_trace k b (ρ s)).symm

theorem Attached.continuous_character (h : Attached F p ι ρ) : Continuous ρ.character := by
  obtain ⟨b,hb⟩ := h.continuous
  exact Twist.continuous_character p ρ hb

theorem Attached.goodTrace (h : Attached F p ι ρ) : GoodTrace F ι ρ :=
  goodTrace_of_frobenius F ι ρ h.rank {p} h.frobenius

theorem exists_attached_of_continuous (hd : Module.finrank k V = 2)
    (hc : ∀ b : Module.Basis (Fin 2) k V, Continuous fun s => LinearMap.toMatrix b b (ρ s))
    (hu : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
      ∀ A : ValuationSubring Qb, A.LiesOverPrime ℓ → ∀ s ∈ A.inertiaSubgroupIn ℚ, ρ s = 1)
    (hf : ClassicalPrimitiveFrobenius F.dirichletLift F.toCuspForm ρ ι {p}) :
    ∃ τ : Representation k Gal V, Attached F p ι τ ∧
        ∀ s, (ρ s).charpoly = (τ s).charpoly := by
  obtain ⟨τ,b,hτ,he,hker,ht⟩ := semisimplification ρ hd
  have he' := charpoly_of_character_eq ρ τ hd hd he
  refine ⟨τ,⟨hd,hτ,⟨b,?_⟩,?_,?_⟩,he'⟩
  · rcases ht with rfl | ht
    · exact hc b
    · simp_rw [ht]
      apply continuous_matrix
      intro i j
      by_cases h : i = j
      · subst j
        simpa only [Matrix.diagonal_apply_eq] using (hc b).matrix_elem i i
      · simp only [Matrix.diagonal_apply_ne _ h]
        exact continuous_const
  · intro ℓ hℓ hN hp A hA s hs
    exact hker s (hu ℓ hℓ hN hp A hA s hs)
  · intro ℓ hℓ hN hp A hA s hs
    exact (he' s).symm.trans (hf ℓ hℓ hN hp A hA s hs)

end Representation

section Native
variable (H : Subgroup (ZMod N)ˣ) (S : Set ℕ)

local notation "I" => IntermediateTateEigencharacters N H S p k
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val
local notation "ρ" => intermediateTateEigenrepresentation N H S p k
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket N S (dvd_refl N) F.dirichletLift F.toCuspForm)
local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance (a : I) : AddCommGroup (E a) := Submodule.addCommGroup _
local instance (a : I) : Module.Free k (E a) := Module.Free.of_divisionRing _ _
local instance (a : I) : Module.Finite k (E a) :=
  Module.Finite.of_injective (E a).subtype Subtype.val_injective

theorem trace_of_block (hS : S.Finite)
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (ι : ℂ →+* k) (a : I)
    (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j))) :
    Module.finrank k (E a) = 2 ∧ GoodTrace F ι (ρ a) ∧ Continuous (ρ a).character := by
  classical
  have ht' (u : (ZMod N)ˣ) (hu : u ∈ H) :
      DirichletCharacter.changeLevel (dvd_refl N) F.dirichletLift (u : ZMod N) = 1 := by
    rw [DirichletCharacter.changeLevel_self, ht u hu]
  let B := insert p hS.toFinset
  obtain ⟨hd,hf⟩ := classicalPrimitiveFrobenius_of_primitiveTateBlock N H S p
    (flt_isPrimitiveForm_of_tauceti_newform F) hS ht' ι a ha B
    (Finset.mem_insert_self _ _) (fun q h => Finset.mem_insert_of_mem (hS.mem_toFinset.mpr h))
  exact ⟨hd,goodTrace_of_frobenius F ι (ρ a) hd B hf,
    continuous_character p (ρ a) (continuous_intermediateTateEigenmatrix N H p k
      (continuous_padicInt_algebraMap_padicAlgCl p) S a (Module.finBasisOfFinrankEq k (E a) hd))⟩

end Native

section Empty
variable (H : Subgroup (ZMod N)ˣ)
local notation "I" => IntermediateTateEigencharacters N H ∅ p k
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator N H ∅ p k) a.val
local notation "ρ" => intermediateTateEigenrepresentation N H ∅ p k
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket N ∅ (dvd_refl N) F.dirichletLift F.toCuspForm)
local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance (a : I) : AddCommGroup (E a) := Submodule.addCommGroup _
local instance (a : I) : Module.Free k (E a) := Module.Free.of_divisionRing _ _
local instance (a : I) : Module.Finite k (E a) :=
  Module.Finite.of_injective (E a).subtype Subtype.val_injective

/-- At every auxiliary prime the native primitive eigenspace supplies the required
semisimple representation, preserving all characteristic polynomials. -/
theorem exists_attached_of_block
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (ι : ℂ →+* k) (a : I)
    (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N ∅ j))) :
    ∃ τ : Representation k Gal (E a), Attached F p ι τ ∧
      ∀ s, ((ρ a) s).charpoly = (τ s).charpoly := by
  have ht' (u : (ZMod N)ˣ) (hu : u ∈ H) :
      DirichletCharacter.changeLevel (dvd_refl N) F.dirichletLift (u : ZMod N) = 1 := by
    rw [DirichletCharacter.changeLevel_self, ht u hu]
  obtain ⟨hd,hf⟩ := classicalPrimitiveFrobenius_of_primitiveTateBlock N H ∅ p
    (flt_isPrimitiveForm_of_tauceti_newform F) Set.finite_empty ht' ι a ha {p}
    (Finset.mem_singleton_self p) (Set.empty_subset _)
  apply exists_attached_of_continuous F p ι (ρ a) hd
    (continuous_intermediateTateEigenmatrix N H p k (continuous_padicInt_algebraMap_padicAlgCl p) ∅ a)
    _ hf
  intro ℓ hℓ hN hp A hA s hs
  exact intermediateTateEigenrepresentation_apply_eq_one_of_mem_inertia N H ∅ p k a
    hℓ hN hp A hA s hs

theorem exists_attached (ι : ℂ →+* k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
      (τ : Representation k Gal V), Attached F p ι τ := by
  have ht : ∀ u : (ZMod N)ˣ, u ∈ (⊥ : Subgroup (ZMod N)ˣ) → F.dirichletLift (u : ZMod N) = 1 := by
    intro u hu
    rw [Subgroup.mem_bot.mp hu, Units.val_one, map_one]
  obtain ⟨a,ha,_⟩ := existsUnique_classical_primitiveTateBlock ⊥ ∅ p F Set.finite_empty ht ι
  obtain ⟨τ,hτ,_⟩ := exists_attached_of_block F p ⊥ ht ι a ha
  exact ⟨_,_,_,_,τ,hτ⟩

end Empty

#print axioms trace_of_block
#print axioms exists_attached_of_block
#print axioms exists_attached

end
end Paper60.Twist

