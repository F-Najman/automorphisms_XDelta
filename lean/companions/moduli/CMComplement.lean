import CMFactors

/-! Identification of the complementary factor with the span of the oldforms
whose compatible indices have no CM self-twist. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open AlgebraicGeometry.RelPicard
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

open Paper60.OggHecke Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open Matrix.SpecialLinearGroup
open scoped ModularForm

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "rΔ" => resH (gamma1_le_gammaDelta N Δ)

def oldformsOf (S : Set (LRIndex N 2)) : Set (SH (gammaDelta N Δ)) :=
  {f | ∃ v ∈ S, rΔ f = lrForm N 2 v}

def nonCMSubspace : Submodule ℂ (SH (gammaDelta N Δ)) :=
  Submodule.span ℂ (oldformsOf Δ (compatibleIndices Δ \ compatibleCMIndices Δ))

theorem all_oldforms :
    Submodule.span ℂ (oldformsOf Δ (compatibleIndices Δ)) = ⊤ := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N + 1)
  let : Fact p.Prime := ⟨hprime⟩
  have hn : ¬ p ∣ N := fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos N) h)) hp
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  obtain ⟨P, hP⟩ := exists_packets_common_embedding Δ τ
  obtain ⟨e, _, _⟩ := exists_classicalIndex_equiv P hn τ hP
  let := finiteDimensional_intermediateCuspForms N Δ
  let : FiniteDimensional ℂ (SH (gammaDelta N Δ)) := Module.Finite.equiv (DiamondCompare.identify N Δ)
  let S := Submodule.span ℂ (oldformsOf Δ (compatibleIndices Δ))
  have hs : Submodule.span ℂ (lrForm N 2 '' compatibleIndices Δ) ≤ S.map rΔ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, ⟨χ, hv⟩, rfl⟩
    have hr : lrForm N 2 v ∈ LinearMap.range rΔ := by
      apply (mem_range_resH_iff (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) _).mpr
      intro b hb
      obtain ⟨_, d, hd, he⟩ := mem_gammaDelta_iff.mp hb
      have hunit : gamma0UnitMap N b = d := Units.ext he.symm
      have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
      change diamondOpCusp 2 (gamma0UnitMap N b) _ = _
      rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 χ.val _
        (lrForm_mem_actualSpace v hv), hunit, hχ d hd]
      simp
    obtain ⟨f, hf⟩ := hr
    exact ⟨f, Submodule.subset_span ⟨v, ⟨χ, hv⟩, hf⟩, hf⟩
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [← card_all_copies P hn, Nat.card_congr e, ← finrank_span_lrForm_image (compatibleIndices Δ)]
  exact (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le rΔ S)

variable {Δ}

omit [NeZero N] in
theorem Evaluates.negate {Q : PolynomialAt N} {u} (h : Evaluates Δ Q u) :
    Evaluates Δ (-Q) (-u) := by
  induction h with
  | constant m =>
    rw [← map_neg]
    refine (show (-m) • (1 : AddMonoid.End (JH N Δ)) = -(m • (1 : AddMonoid.End (JH N Δ))) from
      AddMonoidHom.ext fun x => show (-m) • x = -(m • x) from neg_zsmul _ _) ▸
        (Evaluates.constant (Δ := Δ) (-m))
  | add _ _ h k => erw [neg_add, neg_add]; exact h.add k
  | @step Q u j _ h =>
    have he : generator Δ j * (-u) = -(generator Δ j * u) :=
      AddMonoidHom.ext fun x => map_neg (generator Δ j) (u x)
    rw [← neg_mul, ← he]
    exact .step j h

namespace CMOperator

variable (A : CMOperator Δ)

def otherPolynomial : PolynomialAt N := MvPolynomial.C A.scale - A.polynomial

theorem other_evaluation : Evaluates Δ A.otherPolynomial (complement A.scale A.op) := by
  rw [otherPolynomial, complement, sub_eq_add_neg, sub_eq_add_neg]
  exact (Evaluates.constant _).add A.evaluation.negate

theorem other_on_oldform (v : LRIndex N 2) (hv : v ∈ compatibleIndices Δ)
    (f : SH (gammaDelta N Δ)) (hf : rΔ f = lrForm N 2 v) :
    DiamondCompare.eval N Δ A.otherPolynomial f =
      if v ∈ compatibleCMIndices Δ then 0 else (A.scale : ℂ) • f := by
  rw [polynomial_on_oldform Δ v f hf, otherPolynomial, map_sub, MvPolynomial.eval₂Hom_C]
  have h := A.values ⟨v, hv⟩
  simp only at h
  by_cases hc : v ∈ compatibleCMIndices Δ <;> simp [h, hc]

theorem other_classical_image :
    LinearMap.range (DiamondCompare.eval N Δ A.otherPolynomial) = nonCMSubspace Δ := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    have hx : f ∈ Submodule.span ℂ (oldformsOf Δ (compatibleIndices Δ)) := by
      rw [all_oldforms]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v, hv, hf⟩ := hf
      rw [A.other_on_oldform v hv f hf]
      split
      · exact Submodule.zero_mem _
      next h => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, ⟨hv, h⟩, hf⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  · apply Submodule.span_le.mpr
    rintro f ⟨v, ⟨hv, hn⟩, hf⟩
    refine ⟨(A.scale : ℂ)⁻¹ • f, ?_⟩
    rw [map_smul, A.other_on_oldform v hv f hf, ite_eq_right hn, inv_smul_smul₀]
    exact_mod_cast A.nonzero

theorem other_identity :
    let w := complement A.scale A.op
    w * w = A.scale • w := by
  dsimp only
  apply AddMonoidHom.ext
  intro x
  have sq : A.op (A.op x) = A.scale • A.op x := DFunLike.congr_fun A.identities.2 x
  change A.scale • (A.scale • x - A.op x) - A.op (A.scale • x - A.op x) =
    A.scale • (A.scale • x - A.op x)
  rw [map_sub, map_zsmul, sq, sub_self, sub_zero]

theorem other_rank (r : ℕ) [Fact r.Prime] :
    Module.finrank ℤ_[r] (TateModule r (complement A.scale A.op).range) =
      2 * Module.finrank ℂ (nonCMSubspace Δ) := by
  let : Module.Finite ℤ_[r] (TateModule r (JH N Δ)) := (moduleFinite_and_free_padicInt_tateModule_jH N r Δ).1
  let : Module.Free ℤ_[r] (TateModule r (JH N Δ)) := (moduleFinite_and_free_padicInt_tateModule_jH N r Δ).2
  refine (image_rank r _ A.nonzero A.other_identity).trans ((A.other_evaluation.period_rank r).trans ?_)
  apply congrArg (2 * ·)
  let e := DiamondCompare.identify N Δ
  let := finiteDimensional_intermediateCuspForms N Δ
  let : FiniteDimensional ℂ (SH (gammaDelta N Δ)) := Module.Finite.equiv e
  rw [← A.other_classical_image, coverAction, LinearMap.finrank_range_dualMap_eq_finrank_range]
  apply rank_eq_of_conjugate e
  intro x
  change e (cuspHeckeEval N Δ ∅ A.otherPolynomial x) =
    e (cuspHeckeEval N Δ ∅ A.otherPolynomial (e.symm (e x)))
  rw [e.symm_apply_apply]

end CMOperator

variable {X : Scheme.{0}} {f : X ⟶ base} {L : RelativeGroupLaw Qbar f}
    {E : JacobianPoints Δ L} {A : CMOperator Δ}

theorem Factor.other_dimension (D : Factor E (complement A.scale A.op)) :
    SmoothOfRelativeDimension (Module.finrank ℂ (nonCMSubspace Δ)) D.b := by
  let : Smooth D.b := D.abelian.smooth
  obtain ⟨g, hg⟩ := D.law.exists_smoothOfRelativeDimension_of_smooth
  let U := (complement A.scale A.op).range
  have one : D.points (D.law.one (𝟙 base)) = 0 := by
    apply Subtype.ext
    apply E.pts.injective
    change E.pts (D.points _).val = E.pts 0
    rw [D.points_apply, Respects.one D.incl_add, E.one]
  have nsmul (n : ℕ) (x : SchemeHomOver (𝟙 base) D.b) :
      D.points (D.law.nsmul (𝟙 base) n x) = n • D.points x := by
    induction n with
    | zero => rw [D.law.nsmul_zero, one, zero_smul]
    | succ n ih => rw [D.law.nsmul_succ, D.points_add, ih, succ_nsmul]
  have card (n : ℕ) (hn : n ≠ 0) :
      Nat.card (Submodule.torsionBy ℤ U (n : ℤ)) = n ^ (2 * g) := by
    have h := RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
      Qbar D.b D.law D.comm D.abelian g n (by exact_mod_cast hn)
    rw [← h]
    apply Eq.symm
    apply Nat.card_congr
    refine Equiv.subtypeEquiv D.points ?_
    intro x
    change D.law.nsmul (𝟙 base) n x = D.law.one (𝟙 base) ↔ (n : ℤ) • D.points x = 0
    rw [← D.points.injective.eq_iff, nsmul, one, natCast_zsmul]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hr := (TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq 2 U (2 * g)
    (fun n => card _ (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)))).2.2.1
  have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hr.symm.trans (A.other_rank 2))
  rw [← eq]
  exact hg

#print axioms Factor.other_dimension
#print axioms CMOperator.other_classical_image

end
end Paper60.CMComparison
