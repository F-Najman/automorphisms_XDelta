import S3TwistNative

/-! Lemma 3.1(a) of Paper 60. Use an auxiliary prime away from the first level
only in the proof of the split-prime coefficient criterion. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

namespace Paper60.Twist
noncomputable section

open Paper60.OggPort HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti Paper60.CMBridgeWork.DimensionBridge ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)
variable {N R : ℕ} [NeZero N] [NeZero R] (F : Newform N 2) (G : Newform R 2)
  (D : Subgroup Gal) [D.Normal]

section Auxiliary

variable (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod N)ˣ) (H' : Subgroup (ZMod R)ˣ)
local notation "k" => PadicAlgCl p

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance (a : IntermediateTateEigencharacters N H ∅ p k) :
    AddCommGroup (heckeEigenspace (intermediateGoodTateOperator N H ∅ p k) a.val) :=
  Submodule.addCommGroup _
local instance (a : IntermediateTateEigencharacters N H ∅ p k) :
    Module.Finite k (heckeEigenspace (intermediateGoodTateOperator N H ∅ p k) a.val) :=
  Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH R H')) :=
  (moduleFinite_and_free_padicInt_tateModule_jH R p H').1
local instance (a : IntermediateTateEigencharacters R H' ∅ p k) :
    AddCommGroup (heckeEigenspace (intermediateGoodTateOperator R H' ∅ p k) a.val) :=
  Submodule.addCommGroup _
local instance (a : IntermediateTateEigencharacters R H' ∅ p k) :
    Module.Finite k (heckeEigenspace (intermediateGoodTateOperator R H' ∅ p k) a.val) :=
  Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective

private theorem of_split_aux (hd : IsOpen (D : Set Gal))
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (hs : SplitCoefficients F G D) (hp : ¬ p ∣ N) (ι : ℂ ≃+* k)
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (ht' : ∀ u : (ZMod R)ˣ, u ∈ H' → G.dirichletLift (u : ZMod R) = 1) :
    IsTwist F G ι.toRingHom D := by
  obtain ⟨a,ha,_⟩ := existsUnique_classical_primitiveTateBlock H ∅ p F Set.finite_empty ht ι.toRingHom
  obtain ⟨b,hb,_⟩ := existsUnique_classical_primitiveTateBlock H' ∅ p G Set.finite_empty ht' ι.toRingHom
  let ρ := intermediateTateEigenrepresentation N H ∅ p k a
  let σ := intermediateTateEigenrepresentation R H' ∅ p k b
  obtain ⟨hr,hρ,hc⟩ := trace_of_block F p H ∅ Set.finite_empty ht ι.toRingHom a ha
  obtain ⟨hr',hσ,hc'⟩ := trace_of_block G p H' ∅ Set.finite_empty ht' ι.toRingHom b hb
  have he := character_of_split F G ι.toRingHom ρ σ D hd hρ hσ hc hc' hs
  have hi := irreducible_classical_primitiveTateBlock_on_open H ∅ p F hp Set.finite_empty ht
    ι.toRingHom a ha hn D hd
  apply (primitiveTateBlock_restrictEquiv_iff H ∅ p F H' ∅ G hp Set.finite_empty Set.finite_empty
    ht ht' ι a b ha hb hn D hd).mp
  exact equiv_of_irreducible (ρ.comp D.subtype) (σ.comp D.subtype) hr hr' hi
    (funext fun s => he s.val s.property)

end Auxiliary

section Transfer
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (ι : ℂ →+* k) (ρ : Representation k Gal V) (σ : Representation k Gal W)

/-- The coefficient criterion is independent of the prime of realization. -/
theorem of_split (hd : IsOpen (D : Set Gal))
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (hs : SplitCoefficients F G D) : IsTwist F G ι D := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (N + 1)
  let : Fact p.Prime := ⟨hpr⟩
  have hpN : ¬ p ∣ N := fun h => (not_lt_of_ge (Nat.le_of_dvd (NeZero.pos N) h)) hp
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  apply (isTwist_iff F G ι D (PadicAlgCl p) τ.symm.toRingHom).mpr
  apply of_split_aux F G D p ⊥ ⊥ hd hn hs hpN τ.symm
  · intro u hu
    rw [Subgroup.mem_bot.mp hu,Units.val_one,map_one]
  · intro u hu
    rw [Subgroup.mem_bot.mp hu,Units.val_one,map_one]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem of_restrict_equiv (hd : IsOpen (D : Set Gal))
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (hρ : GoodTrace F ι ρ) (hσ : GoodTrace G ι σ)
    (h : Nonempty (Representation.Equiv (ρ.comp D.subtype) (σ.comp D.subtype))) :
    IsTwist F G ι D := by
  obtain ⟨e⟩ := h
  exact of_split F G D ι hd hn (split_of_character F G ι ρ σ D hρ hσ
    (fun s hs => congrFun (char_iso e) ⟨s,hs⟩))

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- Character version, without any semisimplicity assumption. -/
theorem restriction_character_iff [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    (hd : IsOpen (D : Set Gal))
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (hρ : GoodTrace F ι ρ) (hσ : GoodTrace G ι σ)
    (hc : Continuous ρ.character) (hc' : Continuous σ.character) :
    (∀ s ∈ D, ρ.character s = σ.character s) ↔ IsTwist F G ι D := by
  constructor
  · exact fun h => of_split F G D ι hd hn (split_of_character F G ι ρ σ D hρ hσ h)
  · intro ht
    obtain ⟨χ,hker,he⟩ := twisted_restrict F G ι ρ σ D hρ hσ hc hc' ht
    intro s hs
    rw [← he]
    have h1 : χ s = 1 := hker hs
    simp only [character,scalarTwist_apply,h1,Units.val_one,one_smul]

/-- Lemma 3.1(a) for semisimple rank-two realizations. It suffices to
prescribe Frobenius traces away from two arbitrary finite sets. -/
theorem restriction_equiv_iff [CharZero k] [IsAlgClosed k]
    [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    (hd : IsOpen (D : Set Gal))
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (hr : Module.finrank k V = 2) (hr' : Module.finrank k W = 2)
    (hρ : GoodTrace F ι ρ) (hσ : GoodTrace G ι σ)
    (hc : Continuous ρ.character) (hc' : Continuous σ.character)
    (hs : ρ.IsSemisimpleRepresentation) (hs' : σ.IsSemisimpleRepresentation) :
    Nonempty (Representation.Equiv (ρ.comp D.subtype) (σ.comp D.subtype)) ↔ IsTwist F G ι D :=
  ⟨of_restrict_equiv F G D ι ρ σ hd hn hρ hσ,
    restrict_equiv_of_twist F G ι ρ σ D hr hr' hρ hσ hc hc' hs hs'⟩

end Transfer

#print axioms of_split
#print axioms of_restrict_equiv
#print axioms restriction_character_iff
#print axioms restriction_equiv_iff

end
end Paper60.Twist

