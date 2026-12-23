import CMArithmetic
import CheckDiamondHeckeCompare

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison
open Paper60.OggPort Paper60.OggHecke AlgebraicCurve ModularCurve
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open Matrix.SpecialLinearGroup
open scoped Classical ModularForm
noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

/-! The image on forms equals the particular CM subspace used in Section Seven.
The proof treats every degeneracy divisor. -/

def ClassicalValues (m : ℤ) (Q : PolynomialAt N) : Prop :=
  ∀ v : compatibleIndices Δ,
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (classicalIndexSystem v.val) Q =
      if v.val ∈ compatibleCMIndices Δ then (m : ℂ) else 0

theorem exists_classical_selection (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ N) :
    ∃ (m : ℤ) (Q : PolynomialAt N), m ≠ 0 ∧ SelectsCM Δ p m Q ∧ ClassicalValues Δ m Q := by
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  obtain ⟨P, hP⟩ := exists_packets_common_embedding Δ τ
  obtain ⟨m, Q, hm, evalQ⟩ := Audit.cm_packet_polynomial P hp τ hP
  refine ⟨m, Q, hm, ⟨P, evalQ, ?_⟩, ?_⟩
  · rw [← card_selfTwistCopies_eq_cm P hp τ hP]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.refl _) ?_
    intro i
    have hn : (m : PadicAlgCl p) ≠ 0 := by exact_mod_cast hm
    simp [evalQ, hn]
  · obtain ⟨e, he, hc⟩ := exists_classicalIndex_equiv P hp τ hP
    intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    have ev : τ.toRingHom.comp (MvPolynomial.eval₂Hom
        (Int.castRingHom (PadicAlgCl p)) i.1.val) =
        MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (classicalIndexSystem (e i).val) := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro j
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        exact (he i j).symm
    rw [← ev, RingHom.comp_apply, evalQ]
    have lab := ((P i.1).selfTwist_iff_imaginary hp).trans (hc i)
    by_cases h : (e i).val ∈ compatibleCMIndices Δ <;> simp [lab, h]

local notation "rΔ" => resH (gamma1_le_gammaDelta N Δ)

theorem generator_on_oldform (v : LRIndex N 2) (f : SH (gammaDelta N Δ))
    (hf : rΔ f = lrForm N 2 v) (j : GoodHeckeGen N ∅) :
    DiamondCompare.eval N Δ (MvPolynomial.X j) f = classicalIndexSystem v j • f := by
  apply resH_injective (gamma1_le_gammaDelta N Δ)
  rw [map_smul, hf]
  rcases j with ⟨ℓ, hℓ, hlN, _⟩ | d
  · let : NeZero ℓ := ⟨hℓ.ne_zero⟩
    rw [DiamondCompare.eval_hecke N Δ hℓ hlN, resH_heckeH, hf]
    have hc := hℓ.coprime_iff_not_dvd.mpr hlN
    have hm := hc.coprime_dvd_right (dvd_of_mul_left_dvd v.1.property)
    have ha : qCoeff v.2.toCuspForm ℓ = v.2.eigenvalue ⟨ℓ, hℓ.pos⟩ hm :=
      v.2.qExpansion_coeff_eq_eigenvalue ⟨ℓ, hℓ.pos⟩ hm
    change _ = qCoeff v.2.toCuspForm ℓ • _
    rw [lrForm, ha]
    exact v.2.heckeTCuspNat_levelRaise_eq_eigenvalue_smul v.1.property hℓ hc
  · rw [DiamondCompare.eval_diamond, resH_diamondH, hf]
    let h := dvd_of_mul_left_dvd v.1.property
    change _ = ((MulChar.toUnitHom (DirichletCharacter.changeLevel h v.2.dirichletLift)) d : ℂ) • _
    rw [v.2.changeLevel_dirichletLift_toUnitHom]
    exact (mem_cuspFormCharSpace_iff 2 _ _).mp
      (lrForm_mem_actualSpace v (χ := v.2.χ.comp (ZMod.unitsMap h)) rfl) d

theorem polynomial_on_oldform (v : LRIndex N 2) (f : SH (gammaDelta N Δ))
    (hf : rΔ f = lrForm N 2 v) (Q : PolynomialAt N) :
    DiamondCompare.eval N Δ Q f =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (classicalIndexSystem v) Q • f := by
  induction Q using MvPolynomial.induction_on with
  | C m =>
    have hC : (MvPolynomial.C m : PolynomialAt N) = m • 1 := by
      rw [← map_one (MvPolynomial.C : ℤ →+* PolynomialAt N), ← map_zsmul]
      simp
    rw [hC, map_zsmul, map_one, map_zsmul, map_one, LinearMap.smul_apply]
    simp [Int.cast_smul_eq_zsmul ℂ]
  | add A B ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul]
  | mul_X A j ih =>
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', mul_apply_eq_comp,
      generator_on_oldform Δ v f hf, map_smul, ih, smul_smul, mul_comm]

/-- Every CM oldform, at its own nebentypus and degeneracy index, lies in the image. -/
theorem cm_le_range {m : ℤ} {Q : PolynomialAt N} (hm : m ≠ 0)
    (hv : ClassicalValues Δ m Q) :
    cmSubspaceDelta N Δ ≤ LinearMap.range (DiamondCompare.eval N Δ Q) := by
  rw [← Submodule.comap_map_eq_of_injective (resH_injective (gamma1_le_gammaDelta N Δ))
    (LinearMap.range (DiamondCompare.eval N Δ Q))]
  apply Submodule.comap_mono
  change (⨆ χ : deltaCharacters Δ, cmSubspace N χ.val) ≤ _
  apply iSup_le
  intro χ
  apply Submodule.span_le.mpr
  rintro _ ⟨v, h, rfl⟩
  have hr : lrForm N 2 v ∈ LinearMap.range rΔ := by
    apply (mem_range_resH_iff (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) _).mpr
    intro b hb
    obtain ⟨_, d, hd, he⟩ := mem_gammaDelta_iff.mp hb
    have hunit : gamma0UnitMap N b = d := Units.ext he.symm
    have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
    change diamondOpCusp 2 (gamma0UnitMap N b) _ = _
    rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 χ.val _
      (lrForm_mem_actualSpace v h.1), hunit, hχ d hd]
    simp
  obtain ⟨f, hf⟩ := hr
  refine ⟨f, ⟨(m : ℂ)⁻¹ • f, ?_⟩, hf⟩
  have hc := hv ⟨v, χ, h.1⟩
  rw [ite_eq_left (show v ∈ compatibleCMIndices Δ from ⟨χ, h⟩)] at hc
  rw [map_smul, polynomial_on_oldform Δ v f hf, hc, inv_smul_smul₀ (by exact_mod_cast hm : (m : ℂ) ≠ 0)]

theorem cusp_image_eq {p : ℕ} [Fact p.Prime] {m : ℤ} {Q : PolynomialAt N} {u}
    (hs : SelectsCM Δ p m Q) (hp : ¬ p ∣ N) (hm : m ≠ 0) (hu : Evaluates Δ Q u)
    (hv : ClassicalValues Δ m Q) :
    LinearMap.range (DiamondCompare.eval N Δ Q) = cmSubspaceDelta N Δ := by
  let e := DiamondCompare.identify N Δ
  let := finiteDimensional_intermediateCuspForms N Δ
  let : FiniteDimensional ℂ (SH (gammaDelta N Δ)) := Module.Finite.equiv e
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq (cm_le_range Δ hm hv)
  rw [← hs.cover_rank hp hu, coverAction, LinearMap.finrank_range_dualMap_eq_finrank_range]
  apply rank_eq_of_conjugate e
  intro x
  change e (cuspHeckeEval N Δ ∅ Q x) = e (cuspHeckeEval N Δ ∅ Q (e.symm (e x)))
  rw [e.symm_apply_apply]

#print axioms exists_classical_selection
#print axioms cusp_image_eq

end
end Paper60.CMComparison
