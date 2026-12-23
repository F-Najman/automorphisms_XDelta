import CheckTwoFormTwistComplete

/-! At squarefree X₀, quadratic twist exclusion makes the primitive
constituents pairwise inequivalent even after Galois restriction. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke Representation

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {M : ℕ} [NeZero M] {S : Set ℕ} {p : ℕ} [Fact p.Prime] {hS : S.Finite}
local notation "Kₚ" => PadicAlgCl p
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I" => IntermediateTateEigencharacters M H₀ S p Kₚ
variable (P : (a : IntermediateTateEigencharacters M (⊤ : Subgroup (ZMod M)ˣ) S p (PadicAlgCl p)) →
    IntermediateTatePrimitivePacket (M := M) (H := (⊤ : Subgroup (ZMod M)ˣ)) (S := S)
      (p := p) (k := PadicAlgCl p) hS a)

/-- Every scalar twist between primitive constituents is trivial. -/
theorem squarefreeTop_twist_eq_one (hM : Squarefree M) (a b : I) (χ : Gal →* Kₚˣ)
    (e : Representation.Equiv (V := (P a).Space) (W := (P b).Space)
      (scalarTwist (V := (P a).Space) (P a).rep χ) (P b).rep) : χ = 1 := by
  obtain ⟨hc, hs⟩ := continuous_quadratic_of_topTwist P
    (continuous_padicInt_algebraMap_padicAlgCl p) a b χ e
  obtain ⟨m, hm, κm, ε, hε, hε₂, hf⟩ :=
    exists_primitiveQuadraticDirichletCharacter χ (Units.continuous_val.comp hc) hs
  let : NeZero m := ⟨hm.ne'⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h|h
  · subst m
    apply MonoidHom.ext
    intro s
    rw [← hf, MonoidHom.comp_apply,
      show levelCyclotomicCharacter 1 κm s = 1 from Subsingleton.elim _ _,
      map_one, MonoidHom.one_apply]
  obtain ⟨ι⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p Kₚ
  exact (not_squarefreeTop_quadraticTwist_of_embedding ι.toRingHom hM (P a) (P b)
    h κm ε hε hε₂ (by rw [hf]; exact ⟨e⟩)).elim

/-- An equivalence on any open subgroup identifies the arithmetic
characters. This includes restriction to every number field. -/
theorem squarefreeTop_eq_of_restrictEquiv (hM : Squarefree M) (hpM : ¬ p ∣ M)
    (hpS : p ∈ S) (a b : I) (D : Subgroup Gal) (hD : IsOpen (D : Set Gal))
    (hres : Nonempty (Representation.Equiv (V := (P a).Space) (W := (P b).Space)
        ((P a).rep.comp D.subtype) ((P b).rep.comp D.subtype))) : a = b := by
  let _ : AddCommGroup (P a).Space := Submodule.addCommGroup _
  let _ : AddCommGroup (P b).Space := Submodule.addCommGroup _
  let _ : FiniteDimensional Kₚ (P a).Space := Module.finite_of_finrank_pos
    (by rw [(P a).finrank_space]; decide)
  let : Finite (Gal ⧸ D) := Subgroup.quotient_finite_of_isOpen D hD
  let : D.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hC := Subgroup.isOpen_of_isClosed_of_finiteIndex D.normalCore
    (D.normalCore_isClosed (D.isClosed_of_isOpen hD))
  let _ := squarefreeTopPrimitivePacket_irreducible_on_open M S p hS (P a) hM hpM D.normalCore hC
  have hcore : Nonempty (Representation.Equiv (V := (P a).Space) (W := (P b).Space)
      ((P a).rep.comp D.normalCore.subtype) ((P b).rep.comp D.normalCore.subtype)) := by
    obtain ⟨f⟩ := hres
    refine ⟨Representation.Equiv.mk f.toLinearEquiv ?_⟩
    intro g
    apply LinearMap.ext
    intro v
    exact IntertwiningMap.isIntertwining _ _ f.toIntertwiningMap
      ⟨g.val, D.normalCore_le g.property⟩ v
  obtain ⟨χ, _, ⟨e⟩⟩ := (restrict_equiv_iff_scalarTwist
    (V := (P a).Space) (W := (P b).Space) (P a).rep (P b).rep D.normalCore).mp hcore
  have hχ := squarefreeTop_twist_eq_one P hM a b χ e
  apply Subtype.ext
  funext j
  rcases j with ⟨q, hq, hqM, hqS⟩ | u
  · have hqp : q ≠ p := fun h => hqS (h.symm ▸ hpS)
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨A, s, hA, hs⟩ :=
      ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨q, hq⟩
    have ht := LinearMap.trace_conj' (scalarTwist (V := (P a).Space) (P a).rep χ s) e.toLinearEquiv
    have he := Representation.Equiv.conj_apply_self s e
    change e.toLinearEquiv.conj (scalarTwist (V := (P a).Space) (P a).rep χ s) = (P b).rep s at he
    rw [he, scalarTwist_apply, hχ, MonoidHom.one_apply, Units.val_one, one_smul,
      topPrimitivePacket_trace_frobenius (P a) hq hqS hqM hqp A hA s hs,
      topPrimitivePacket_trace_frobenius (P b) hq hqS hqM hqp A hA s hs] at ht
    exact ht.symm
  · obtain ⟨ι⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p Kₚ
    have hone (c : I) : ι (c.val (.inr u)) = 1 := by
      obtain ⟨_, _, _, _, _, htriv, hc⟩ := exists_primitiveForm_of_fixed_embedding ι.toRingHom c
      exact (hc (.inr u)).symm.trans (htriv u (Subgroup.mem_top u))
    exact ι.injective ((hone a).trans (hone b).symm)

#print axioms squarefreeTop_twist_eq_one
#print axioms squarefreeTop_eq_of_restrictEquiv

end
end Paper60.OggPort
