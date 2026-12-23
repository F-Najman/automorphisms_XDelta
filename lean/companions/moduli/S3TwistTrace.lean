import S3TwistLinear

/-! Classical coefficient comparison on Frobenius elements in an open normal subgroup.
Only the equality of complex Fourier coefficients changes coefficient field. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.Twist
noncomputable section

open Paper60.OggPort HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti Paper60.CMBridgeWork.DimensionBridge
open scoped ModularForm TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)
variable {N R : ℕ} [NeZero N] [NeZero R] (F : Newform N 2) (G : Newform R 2)
  {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (ι : ℂ →+* k) (ρ : Representation k Gal V) (σ : Representation k Gal W)
  (D : Subgroup Gal)

/-- The arithmetic Frobenius convention, with a finite omitted set. -/
def GoodTrace : Prop :=
  ∃ B : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ B →
    ∀ A : ValuationSubring Qb, A.LiesOverPrime q → ∀ s : Gal, A.IsFrobeniusAt s q →
      ρ.character s = ι (qCoeff F.toCuspForm q)

/-- Match traces at all but finitely many primes split in the extension fixed by D. -/
def SplitCoefficients : Prop :=
  ∃ B : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ B →
    ∀ A : ValuationSubring Qb, A.LiesOverPrime q → ∀ s : Gal, A.IsFrobeniusAt s q →
      s ∈ D → qCoeff F.toCuspForm q = qCoeff G.toCuspForm q

/-- The primitive twist, including its exact level, with the character trivial on D. -/
def IsTwist : Prop :=
  ∃ (m : ℕ) (hm : 0 < m),
    letI : NeZero m := ⟨hm.ne'⟩
    ∃ (κ : CyclotomicField m ℚ →ₐ[ℚ] Qb) (ψ : DirichletCharacter ℂ m),
      ψ.IsPrimitive ∧ R = F.primitiveTwistLevel ψ ∧
      (⇑G.toCuspForm : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm ∧
      D ≤ (dirichletGaloisCharacter ψ ι κ).ker

theorem goodTrace_of_frobenius (hd : Module.finrank k V = 2)
    (B : Finset ℕ) (hf : ClassicalPrimitiveFrobenius F.dirichletLift F.toCuspForm ρ ι B) :
    GoodTrace F ι ρ := by
  refine ⟨B ∪ N.primeFactors, fun q hq hqB A hA s hs => ?_⟩
  simp only [Finset.mem_union, not_or] at hqB
  have hn : ¬ q ∣ N := fun h =>
    hqB.2 (Nat.mem_primeFactors.mpr ⟨hq,h,NeZero.ne N⟩)
  exact (trace_det_of_rankTwo_charpoly (ρ s) _ _ hd (hf q hq hn hqB.1 A hA s hs)).1

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem split_of_character (hρ : GoodTrace F ι ρ) (hσ : GoodTrace G ι σ)
    (he : ∀ s ∈ D, ρ.character s = σ.character s) : SplitCoefficients F G D := by
  obtain ⟨B,hB⟩ := hρ
  obtain ⟨B',hB'⟩ := hσ
  refine ⟨B ∪ B', fun q hq hqB A hA s hs hd => ι.injective ?_⟩
  simp only [Finset.mem_union, not_or] at hqB
  rw [← hB q hq hqB.1 A hA s hs, ← hB' q hq hqB.2 A hA s hs, he s hd]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem character_of_split [TopologicalSpace k] [T2Space k] [D.Normal]
    (hd : IsOpen (D : Set Gal)) (hρ : GoodTrace F ι ρ) (hσ : GoodTrace G ι σ)
    (hc : Continuous ρ.character) (hc' : Continuous σ.character)
    (he : SplitCoefficients F G D) : ∀ s ∈ D, ρ.character s = σ.character s := by
  obtain ⟨B,hB⟩ := hρ
  obtain ⟨B',hB'⟩ := hσ
  obtain ⟨B₀,h₀⟩ := he
  let S := B ∪ B' ∪ B₀
  let T := {s : Gal | ∃ (ℓ : ℕ) (A : ValuationSubring Qb)
      (τ g : Gal), ℓ.Prime ∧ ℓ ∉ S ∧ A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt τ ℓ ∧
        s = g * τ * g⁻¹}
  have hdense : Dense ((Subtype.val : D → Gal) ⁻¹' T) :=
    (dense_goodFrobeniusConjugates S).preimage hd.isOpenMap_subtypeVal
  have hsub : ((Subtype.val : D → Gal) ⁻¹' T) ⊆ {s : D | ρ.character s = σ.character s} := by
    rintro ⟨_,hs⟩ ⟨q,A,t,g,hq,hqS,hA,ht,rfl⟩
    have hg : t ∈ D := by
      simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
        using Subgroup.Normal.conj_mem _ hs g⁻¹
    simp only [S, Finset.mem_union, not_or] at hqS
    change ρ.character (g*t*g⁻¹) = σ.character (g*t*g⁻¹)
    rw [char_conj, char_conj, hB q hq hqS.1.1 A hA t ht,
      hB' q hq hqS.1.2 A hA t ht, h₀ q hq hqS.2 A hA t ht hg]
  intro s hs
  exact closure_minimal hsub
    (isClosed_eq (hc.comp continuous_subtypeVal) (hc'.comp continuous_subtypeVal))
    (hdense ⟨s,hs⟩)

theorem isTwist_iff (k' : Type) [Field k'] (ι' : ℂ →+* k') :
    IsTwist F G ι D ↔ IsTwist F G ι' D := by
  have h (m : ℕ) [NeZero m] (κ : CyclotomicField m ℚ →ₐ[ℚ] Qb) (ψ : DirichletCharacter ℂ m) :
      (dirichletGaloisCharacter ψ ι κ).ker = (dirichletGaloisCharacter ψ ι' κ).ker := by
    ext s
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff]
    change ι (ψ.toUnitHom (levelCyclotomicCharacter m κ s) : ℂ) = 1 ↔
      ι' (ψ.toUnitHom (levelCyclotomicCharacter m κ s) : ℂ) = 1
    rw [← map_one ι, ← map_one ι', ι.injective.eq_iff, ι'.injective.eq_iff]
  unfold IsTwist
  simp_rw [h]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem twist_character [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    (hρ : GoodTrace F ι ρ) (hσ : GoodTrace G ι σ)
    (hc : Continuous ρ.character) (hc' : Continuous σ.character)
    {m : ℕ} [NeZero m] (κ : CyclotomicField m ℚ →ₐ[ℚ] Qb) (ψ : DirichletCharacter ℂ m)
    (hR : R = F.primitiveTwistLevel ψ)
    (hG : (⇑G.toCuspForm : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm) :
    (scalarTwist ρ (dirichletGaloisCharacter ψ ι κ)).character = σ.character := by
  subst R
  have hsame : G = F.primitiveTwist ψ := Newform.ext (DFunLike.coe_injective hG)
  subst G
  obtain ⟨B,hB⟩ := hρ
  obtain ⟨B',hB'⟩ := hσ
  let χ := dirichletGaloisCharacter ψ ι κ
  have hχ : Continuous (scalarTwist ρ χ).character := by
    have hfun : (scalarTwist ρ χ).character = fun g => (χ g : k) * ρ.character g := by
      funext g
      exact (map_smul (LinearMap.trace k V) (χ g : k) (ρ g)).trans (smul_eq_mul _ _)
    rw [hfun]
    exact (continuous_dirichletGaloisCharacter ψ ι κ).mul hc
  let S := B ∪ B' ∪ N.primeFactors ∪ m.primeFactors
  have hin : {s : Gal | ∃ (ℓ : ℕ) (A : ValuationSubring Qb)
      (τ g : Gal), ℓ.Prime ∧ ℓ ∉ S ∧ A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt τ ℓ ∧
        s = g * τ * g⁻¹} ⊆ {g | (scalarTwist ρ χ).character g = σ.character g} := by
    rintro _ ⟨q,A,t,g,hq,hqS,hA,ht,rfl⟩
    change (scalarTwist ρ χ).character (g*t*g⁻¹) = σ.character (g*t*g⁻¹)
    simp only [S, Finset.mem_union, not_or] at hqS
    have hqN : ¬ q ∣ N := fun h => hqS.1.2 (Nat.mem_primeFactors.mpr ⟨hq,h,NeZero.ne N⟩)
    have hqm : ¬ q ∣ m := fun h => hqS.2 (Nat.mem_primeFactors.mpr ⟨hq,h,NeZero.ne m⟩)
    have htw : qCoeff (F.primitiveTwist ψ).toCuspForm q =
        ψ (q : ZMod m) * qCoeff F.toCuspForm q :=
      F.qExpansion_coeff_primitiveTwist ψ hq (hq.coprime_iff_not_dvd.mpr hqN)
        (hq.coprime_iff_not_dvd.mpr hqm)
    rw [char_conj, char_conj, hB' q hq hqS.1.1.2 A hA t ht, htw, map_mul,
      ← hB q hq hqS.1.1.1 A hA t ht, ← dirichletGaloisCharacter_frobenius ψ ι κ hq hqm A hA t ht]
    exact (map_smul (LinearMap.trace k V) (χ t : k) (ρ t)).trans (smul_eq_mul _ _)
  funext s
  exact closure_minimal hin (isClosed_eq hχ hc') (dense_goodFrobeniusConjugates S s)

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem twisted_restrict [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    (hρ : GoodTrace F ι ρ) (hσ : GoodTrace G ι σ)
    (hc : Continuous ρ.character) (hc' : Continuous σ.character)
    (ht : IsTwist F G ι D) :
    ∃ χ : Gal →* kˣ, D ≤ χ.ker ∧ (scalarTwist ρ χ).character = σ.character := by
  obtain ⟨m,hm,κ,ψ,_,hr,hg,hker⟩ := ht
  let : NeZero m := ⟨hm.ne'⟩
  exact ⟨dirichletGaloisCharacter ψ ι κ,hker,twist_character F G ι ρ σ hρ hσ hc hc' κ ψ hr hg⟩

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem restrict_of_twist_equiv (χ : Gal →* kˣ) (hker : D ≤ χ.ker)
    (e : (scalarTwist ρ χ).Equiv σ) :
    Nonempty (Representation.Equiv (ρ.comp D.subtype) (σ.comp D.subtype)) := by
  refine ⟨Representation.Equiv.mk e.toLinearEquiv fun g => ?_⟩
  have h := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g.val
  have h1 : χ g.val = 1 := hker g.property
  rw [scalarTwist_apply,h1,Units.val_one,one_smul] at h
  exact LinearMap.ext h

theorem restrict_equiv_of_twist [CharZero k] [IsAlgClosed k]
    [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    (hd : Module.finrank k V = 2) (hd' : Module.finrank k W = 2)
    (hρ : GoodTrace F ι ρ) (hσ : GoodTrace G ι σ)
    (hc : Continuous ρ.character) (hc' : Continuous σ.character)
    (hs : ρ.IsSemisimpleRepresentation) (hs' : σ.IsSemisimpleRepresentation)
    (ht : IsTwist F G ι D) :
    Nonempty (Representation.Equiv (ρ.comp D.subtype) (σ.comp D.subtype)) := by
  obtain ⟨χ,hker,he⟩ := twisted_restrict F G ι ρ σ D hρ hσ hc hc' ht
  have hss : (scalarTwist ρ χ).IsSemisimpleRepresentation :=
    (scalarTwistSubrepresentationOrderIso ρ χ).complementedLattice_iff.mpr hs
  obtain ⟨e⟩ := equiv_of_character_eq (scalarTwist ρ χ) σ hd hd' hss hs' he
  exact restrict_of_twist_equiv ρ σ D χ hker e

#print axioms character_of_split
#print axioms restrict_equiv_of_twist

end
end Paper60.Twist

