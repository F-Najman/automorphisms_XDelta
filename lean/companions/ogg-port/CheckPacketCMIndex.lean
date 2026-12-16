import CheckLargeLevelTests

/-! # Simultaneous classical specializations and the CM dimension

Realize all arithmetic eigensystems using one embedding into the complex
numbers. A classical newform then determines at most one arithmetic
packet. The degeneracy index remembers each old copy separately.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open Matrix.SpecialLinearGroup TauCeti.Multiquadratic
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N Δ ∅ p K
local notation "Packet" => IntermediateTatePrimitivePacket
  (M := N) (H := Δ) (S := ∅) (p := p) (k := K) Set.finite_empty

/-- Use the same comparison of coefficient fields for every Hecke system. -/
theorem exists_packets_common_embedding (τ : K ≃+* ℂ) :
    ∃ P : (a : I) → Packet a, ∀ (a : I) (j : GoodHeckeGen N ∅),
      primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j) := by
  obtain ⟨m, levels, hlevels, chars, forms, G, hp, _, htriv, _, hli, hspan,
    hHecke, hdiamond, _⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      N Δ 2
  let α := Σ i : Fin m, ↥(N / levels i).divisors
  let b : Module.Basis α ℂ (CuspForm (CohCarrier.GammaH N Δ) 2) := Module.Basis.mk hli hspan.ge
  let d (j : GoodHeckeGen N ∅) (v : α) :=
    primitivePacket N ∅ (hlevels v.1) (chars v.1) (forms v.1) j
  have hb (j : GoodHeckeGen N ∅) (v : α) :
      cuspHeckeGenerator N Δ ∅ j (b v) = d j v • b v := by
    have hd := (Nat.mem_divisors.mp v.2.property).1
    rw [show b v = G v.1 v.2 from Module.Basis.mk_apply hli hspan.ge v]
    rcases j with ℓ | u
    · exact hHecke ℓ ℓ.property.1 ℓ.property.2.1 v.1 v.2 hd
    · exact hdiamond u v.1 v.2 hd
  suffices ∀ a : I, ∃ P : Packet a, ∀ j,
      primitivePacket N ∅ P.level_dvd P.nebentypus P.form j = τ (a.val j) from
    Classical.axiomOfChoice this
  intro a
  obtain ⟨x, hx, he⟩ := exists_complex_eigenform_of_tate τ.toRingHom a
  obtain ⟨⟨i, u⟩, hi⟩ := OldformMultiplicity.exists_basis_index_of_eigenvector b
    (cuspHeckeGenerator N Δ ∅) d hb hx (fun j => τ (a.val j)) he
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    (primitivePacket N ∅ (hlevels i) (chars i) (forms i))
  let f : ev.range →+* K := τ.symm.toRingHom.comp ev.range.subtype
  refine ⟨⟨levels i, hlevels i, chars i, forms i, hp i, htriv i, f, ?_⟩, hi⟩
  apply Subtype.ext
  funext j
  change τ.symm (ev (MvPolynomial.X j)) = a.val j
  simp only [ev, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  exact (congrArg τ.symm (hi j)).trans (τ.symm_apply_apply _)


/-- The level, degeneracy divisor and primitive form, with no CM condition. -/
def compatibleIndices : Set (LRIndex N 2) :=
  {v | ∃ χ : deltaCharacters Δ, Induces v.2 (dvd_of_mul_left_dvd v.1.property) χ.val}

private theorem lrForm_mem_deltaRange (v : LRIndex N 2) {χ : deltaCharacters Δ}
    (hv : Induces v.2 (dvd_of_mul_left_dvd v.1.property) χ.val) :
    lrForm N 2 v ∈ LinearMap.range (resH (gamma1_le_gammaDelta N Δ)) := by
  apply (mem_range_resH_iff (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) _).mpr
  intro b hb
  obtain ⟨_, u, hu, he⟩ := mem_gammaDelta_iff.mp hb
  have hunit : gamma0UnitMap N b = u := Units.ext he.symm
  have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  change diamondOpCusp 2 (gamma0UnitMap N b) _ = _
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 χ.val _
    (lrForm_mem_actualSpace v hv), hunit, hχ u hu]
  simp

theorem card_compatibleIndices_le :
    Nat.card (compatibleIndices Δ) ≤ Module.finrank ℂ (SH (gammaDelta N Δ)) := by
  let r := resH (gamma1_le_gammaDelta N Δ)
  rw [← finrank_span_lrForm_image (compatibleIndices Δ)]
  refine le_trans (Submodule.finrank_mono ?_) (LinearMap.finrank_range_le r)
  apply Submodule.span_le.mpr
  rintro _ ⟨v, ⟨χ, hv⟩, rfl⟩
  exact lrForm_mem_deltaRange Δ v hv

/-- The subfamily of classical CM indices with the required nebentypus.
In particular, no choice of discriminant occurs in its index type. -/
def compatibleCMIndices : Set (LRIndex N 2) :=
  {v | ∃ χ : deltaCharacters Δ, v ∈ cmIndex N χ.val}

theorem card_compatibleCMIndices_le :
    Nat.card (compatibleCMIndices Δ) ≤ Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  let r := resH (gamma1_le_gammaDelta N Δ)
  rw [← finrank_span_lrForm_image (compatibleCMIndices Δ)]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le r (cmSubspaceDelta N Δ))
  apply Submodule.span_le.mpr
  rintro _ ⟨v, ⟨χ, hv⟩, rfl⟩
  have hf : lrForm N 2 v ∈ cmSubspace N χ.val := Submodule.subset_span ⟨v, hv, rfl⟩
  have hr : lrForm N 2 v ∈ LinearMap.range r := lrForm_mem_deltaRange Δ v hv.1
  obtain ⟨x, hx⟩ := hr
  refine ⟨x, ?_, hx⟩
  change r x ∈ ⨆ χ : deltaCharacters Δ, cmSubspace N χ.val
  rw [hx]
  exact Submodule.mem_iSup_of_mem χ hf

theorem card_compatibleCMIndices_eq :
    Nat.card (compatibleCMIndices Δ) = Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  apply le_antisymm (card_compatibleCMIndices_le Δ)
  let r := resH (gamma1_le_gammaDelta N Δ)
  rw [← finrank_span_lrForm_image (compatibleCMIndices Δ),
    (Submodule.equivMapOfInjective r (resH_injective (gamma1_le_gammaDelta N Δ))
      (cmSubspaceDelta N Δ)).finrank_eq]
  apply Submodule.finrank_mono
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.comap_mono
  change (⨆ χ : deltaCharacters Δ, cmSubspace N χ.val) ≤ _
  apply iSup_le
  intro χ
  exact Submodule.span_mono (Set.image_mono fun v hv => ⟨χ, hv⟩)

/-- A nontrivial classical self-twist gives the usual vanishing at inert
primes, with a discriminant of either sign. -/
theorem exists_inert_vanishing_of_dirichletSelfTwist
    {L : ℕ} {g : CuspForm (Gamma1 L) 2} (h : HasQuadraticDirichletSelfTwist g) :
    ∃ (d : ℤ) (_ : Int.IsFundamentalDiscr d), 1 < d.natAbs ∧
      ∃ B : Finset ℕ, ∀ q : ℕ, q.Prime → q.Coprime L → q ∉ B →
        kroneckerSym d (q : ℤ) = -1 → qCoeff g q = 0 := by
  obtain ⟨m, hm, ψ, B, hψ, hψ₂, hfix⟩ := h
  let : NeZero m := ⟨by omega⟩
  have hequad : ψ.IsQuadratic := by
    intro x
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      have hh := DFunLike.congr_fun hψ₂ (u : ZMod m)
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hh
      exact Or.inr (sq_eq_one_iff.mp hh)
    · exact Or.inl (ψ.map_nonunit hx)
  obtain ⟨d, ⟨hd, hdm, hval⟩, _⟩ := hequad.existsUnique_isFundamentalDiscr_apply_eq
  have hdm' := hdm.trans hψ
  subst m
  refine ⟨d, hd, hm, B, fun q hq hqL hqB hs => ?_⟩
  have hqd : q.Coprime d.natAbs := by
    have h : d.gcd q = 1 := by
      by_contra he
      have hz := kroneckerSym_eq_zero_iff.mpr he
      rw [hs] at hz
      contradiction
    rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] at h
    exact Nat.coprime_iff_gcd_eq_one.mpr h
  have hv := hval (q : ℤ) (Nat.isCoprime_iff_coprime.mpr hqd)
  rw [fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast, hs] at hv
  have hx := hfix q hq hqL hqd hqB
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hv
  rw [hv, neg_one_mul] at hx
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp hx.symm)

#print axioms exists_packets_common_embedding
#print axioms card_compatibleIndices_le
#print axioms card_compatibleCMIndices_eq
#print axioms exists_inert_vanishing_of_dirichletSelfTwist

end
end Paper60.OggPort
