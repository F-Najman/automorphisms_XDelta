import Paper60Sections
import CheckScanTotal
import CheckScanTrace

/-! # Eigenbasis formulation of the three sums before Proposition 4.1

The classical packet indices retain the degeneracy divisor. A nonzero
determinant term pairs the vectors of an arbitrary good-prime eigenbasis
with these indices. Strong multiplicity one makes the CM condition
constant on the support of each vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Criterion.Basis

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison AlgebraicCurve ModularCurve
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open Matrix.SpecialLinearGroup
open scoped Classical ModularForm
noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "rΔ" => resH (gamma1_le_gammaDelta N Δ)
local notation "XΔ" => SH (gammaDelta N Δ)

/-- An old copy restricted to the intermediate level. -/
private theorem old_exists (v : compatibleIndices Δ) :
    ∃ f : XΔ, rΔ f = lrForm N 2 v.val := by
  obtain ⟨χ, hv⟩ := v.property
  change lrForm N 2 v.val ∈ LinearMap.range rΔ
  apply (mem_range_resH_iff (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) _).mpr
  intro b hb
  obtain ⟨_, d, hd, he⟩ := mem_gammaDelta_iff.mp hb
  have hunit : gamma0UnitMap N b = d := Units.ext he.symm
  have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  change diamondOpCusp 2 (gamma0UnitMap N b) _ = _
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 χ.val _
    (lrForm_mem_actualSpace v.val hv), hunit, hχ d hd]
  simp

private def old (v : compatibleIndices Δ) : XΔ := (old_exists Δ v).choose

private theorem old_restrict (v : compatibleIndices Δ) :
    rΔ (old Δ v) = lrForm N 2 v.val := (old_exists Δ v).choose_spec

private theorem old_independent : LinearIndependent ℂ (old Δ) := by
  apply LinearIndependent.of_comp rΔ
  have h : rΔ ∘ old Δ = Scan.lrBasis N ∘ Subtype.val := by
    funext v
    exact (old_restrict Δ v).trans (Scan.lrBasis_apply N v.val).symm
  rw [h]
  exact (Scan.lrBasis N).linearIndependent.comp _ Subtype.val_injective

private theorem old_span : ⊤ ≤ Submodule.span ℂ (Set.range (old Δ)) := by
  rw [← all_oldforms Δ]
  apply Submodule.span_le.mpr
  rintro f ⟨v, hv, hf⟩
  apply Submodule.subset_span
  exact ⟨⟨v, hv⟩, resH_injective (gamma1_le_gammaDelta N Δ)
    ((old_restrict Δ ⟨v, hv⟩).trans hf.symm)⟩

/-- Each pair of a primitive newform and a permitted degeneracy divisor
contributes a separate vector. -/
def oldBasis : Module.Basis (compatibleIndices Δ) ℂ XΔ :=
  Module.Basis.mk (old_independent Δ) (old_span Δ)

theorem oldBasis_restrict (v : compatibleIndices Δ) :
    rΔ (oldBasis Δ v) = lrForm N 2 v.val := by
  rw [oldBasis, Module.Basis.mk_apply]
  exact old_restrict Δ v

/-- Simultaneous eigenvectors at every prime away from the level.
The eigenvalues are independent of the scaling of the basis vectors. -/
def Good {ι : Type*} (b : Module.Basis ι ℂ XΔ) (a : ι → ℕ → ℂ) : Prop :=
  ∀ (i : ι) (q : ℕ) (hq : q.Prime), ¬ q ∣ N →
    letI : NeZero q := ⟨hq.ne_zero⟩
    heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) q (b i) = a i q • b i

/-- An eigenbasis in the manuscript's full sense. After restriction to
Γ₁(N), each vector is an eigenform for the composite Hecke operators at
all positive indices coprime to N, with the specified eigenvalues. -/
def AllGood {ι : Type*} (b : Module.Basis ι ℂ XΔ) (a : ι → ℕ → ℂ) : Prop :=
  ∀ i, ∃ f : EigenformAwayFromLevel N 2,
    f.toCuspForm = rΔ (b i) ∧
    ∀ (n : ℕ+) (hn : Nat.Coprime (n : ℕ) N), f.eigenvalue n hn = a i n

theorem AllGood.good {Δ : Subgroup (ZMod N)ˣ} {ι : Type*}
    {b : Module.Basis ι ℂ (SH (gammaDelta N Δ))} {a : ι → ℕ → ℂ}
    (h : AllGood Δ b a) : Good Δ b a := by
  intro i q hq hg
  let : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨f, hf, he⟩ := h i
  apply resH_injective (gamma1_le_gammaDelta N Δ)
  rw [resH_heckeH, map_smul, ← hf]
  have hqf := f.heckeTCuspNat_eq_eigenvalue_smul hq (hq.coprime_iff_not_dvd.mpr hg)
  rw [he] at hqf
  exact hqf

/-- Each old copy has the eigenvalues of the primitive form at every
positive index coprime to N. -/
theorem oldBasis_allGood :
    AllGood Δ (oldBasis Δ) (fun v n => qCoeff v.val.2.toCuspForm n) := by
  intro v
  let g := v.val.2.toEigenformAwayFromLevel
  let F := lrForm N 2 v.val
  have hd := dvd_of_mul_left_dvd v.val.1.property
  have hχ : F ∈ cuspFormCharSpace 2 (g.χ.comp (ZMod.unitsMap hd)) :=
    lrForm_mem_actualSpace v.val rfl
  have hF : F ≠ 0 := by
    change lrForm N 2 v.val ≠ 0
    rw [← Scan.lrBasis_apply]
    exact (Scan.lrBasis N).ne_zero _
  let f := EigenformAwayFromLevel.ofForallPrime hχ hF (fun q hq hg => by
    let : NeZero q := ⟨hq.ne_zero⟩
    refine ⟨g.eigenvalue ⟨q, hq.pos⟩ (hg.coprime_dvd_right hd), ?_⟩
    rw [← heckeTCompositeGamma0_prime N hq]
    apply heckeRingHomCuspCharSpace_heckeTCompositeGamma0_eq_smul_of_heckeTCuspNat_eq_smul hq
    exact g.heckeTCuspNat_levelRaise_eq_eigenvalue_smul v.val.1.property hq hg)
  have he : f.toCuspForm = F := EigenformAwayFromLevel.ofForallPrime_toCuspForm _ _ _
  have hc : f.χ = g.χ.comp (ZMod.unitsMap hd) :=
    EigenformAwayFromLevel.ofForallPrime_χ _ _ _
  refine ⟨f, he.trans (oldBasis_restrict Δ v).symm, fun n hn => ?_⟩
  symm
  have hm := hn.coprime_dvd_right hd
  refine (v.val.2.qExpansion_coeff_eq_eigenvalue n hm).trans ?_
  refine g.eigenvalue_eq_of_comp_unitsMap_eq_of_forall_prime f hd hc.symm ?_ n hm hn
  intro q hq hg
  have hqf := f.heckeTCuspNat_eq_eigenvalue_smul hq hg
  rw [he] at hqf
  exact smul_left_injective ℂ hF
    ((g.heckeTCuspNat_levelRaise_eq_eigenvalue_smul v.val.1.property hq hg).symm.trans hqf)

theorem oldBasis_good :
    Good Δ (oldBasis Δ) (fun v q => qCoeff v.val.2.toCuspForm q) :=
  (oldBasis_allGood Δ).good

/-- A simultaneous eigenbasis indexed by the dimension of the cusp space. -/
theorem exists_allGood :
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ XΔ)) ℂ XΔ)
      (a : Fin (Module.finrank ℂ XΔ) → ℕ → ℂ), AllGood Δ b a := by
  let : Fintype (compatibleIndices Δ) := Fintype.ofFinite _
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (oldBasis Δ)).symm
  refine ⟨(oldBasis Δ).reindex e, fun i n => qCoeff (e.symm i).val.2.toCuspForm n, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  exact oldBasis_allGood Δ (e.symm i)

/-- A nonzero term in the change-of-basis determinant gives distinct
nonzero coordinates for all members of the second basis. -/
private theorem match_coordinates {V I J : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype I] [Fintype J] (b : Module.Basis I ℂ V) (c : Module.Basis J ℂ V) :
    ∃ e : J ≃ I, ∀ j, b.repr (c j) (e j) ≠ 0 := by
  let t : J ≃ I := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis c).symm.trans (Module.finrank_eq_card_basis b))
  let d := c.reindex t
  have hn : (b.toMatrix d).det ≠ 0 := Matrix.det_ne_zero_of_right_inverse
    (B := d.toMatrix b) (by rw [Module.Basis.toMatrix_mul_toMatrix, b.toMatrix_self])
  rw [Matrix.det_apply] at hn
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hp : ∏ i, b.toMatrix d (σ i) i ≠ 0 := by
    intro he
    exact hσ (by rw [he, smul_zero])
  refine ⟨t.trans σ, fun j => ?_⟩
  have hj := Finset.prod_ne_zero_iff.mp hp (t j) (Finset.mem_univ _)
  rw [Module.Basis.toMatrix_apply, show d = c.reindex t from rfl, Module.Basis.reindex_apply,
    Equiv.symm_apply_apply] at hj
  exact hj

private theorem cm_congr (v w : compatibleIndices Δ)
    (h : ∀ q : ℕ, q.Prime → ¬ q ∣ N →
      qCoeff v.val.2.toCuspForm q = qCoeff w.val.2.toCuspForm q) :
    v.val ∈ compatibleCMIndices Δ ↔ w.val ∈ compatibleCMIndices Δ := by
  obtain ⟨hl, hf⟩ := Twist.eq_of_prime_coeff v.val.2 w.val.2 N.primeFactors
    (fun q hq hN => h q hq (fun hd => hN (Nat.mem_primeFactors.mpr ⟨hq, hd, NeZero.ne N⟩)))
  have he (D : ℕ) : HasCMBy v.val.2 D ↔ HasCMBy w.val.2 D := by
    unfold HasCMBy
    rw [hf, hl]
  obtain ⟨χv, hv⟩ := v.property
  obtain ⟨χw, hw⟩ := w.property
  constructor
  · rintro ⟨_, _, D, hD, hcm⟩
    exact ⟨χw, hw, D, hD, (he D).mp hcm⟩
  · rintro ⟨_, _, D, hD, hcm⟩
    exact ⟨χv, hv, D, hD, (he D).mpr hcm⟩

private theorem mem_diagonal_range {V I : Type} [AddCommGroup V] [Module ℂ V] [Finite I]
    (b : Module.Basis I ℂ V) (A : Module.End ℂ V) (P : I → Prop) [DecidablePred P]
    (m : ℂ) (hm : m ≠ 0) (hA : ∀ i, A (b i) = (if P i then m else 0) • b i) (x : V) :
    x ∈ LinearMap.range A ↔ ∀ i, b.repr x i ≠ 0 → P i := by
  have he := Scan.repr_diagonal b A (fun i => if P i then m else 0) hA
  constructor
  · rintro ⟨y, rfl⟩ i hi
    by_contra hn
    exact hi (by rw [he, ite_eq_right hn, zero_mul])
  · intro hx
    refine ⟨m⁻¹ • x, b.repr.injective ?_⟩
    ext i
    rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : P i
    · rw [ite_eq_left h, mul_inv_cancel_left₀ hm]
    · rw [ite_eq_right h, zero_mul, not_ne_iff.mp (mt (hx i) h)]

theorem mem_cm_iff (f : XΔ) :
    f ∈ cmSubspaceDelta N Δ ↔
      ∀ v, (oldBasis Δ).repr f v ≠ 0 → v.val ∈ compatibleCMIndices Δ := by
  obtain ⟨A⟩ := exists_cm_operator Δ
  rw [← A.classical_image]
  refine mem_diagonal_range (oldBasis Δ) _ (fun v => v.val ∈ compatibleCMIndices Δ)
    (A.scale : ℂ) (by exact_mod_cast A.nonzero) ?_ f
  intro v
  rw [polynomial_on_oldform Δ v.val _ (oldBasis_restrict Δ v), A.values v]

theorem mem_nonCM_iff (f : XΔ) :
    f ∈ nonCMSubspace Δ ↔
      ∀ v, (oldBasis Δ).repr f v ≠ 0 → v.val ∉ compatibleCMIndices Δ := by
  obtain ⟨A⟩ := exists_cm_operator Δ
  rw [← A.other_classical_image]
  refine mem_diagonal_range (oldBasis Δ) _ (fun v => v.val ∉ compatibleCMIndices Δ)
    (A.scale : ℂ) (by exact_mod_cast A.nonzero) ?_ f
  intro v
  rw [A.other_on_oldform v.val v.property _ (oldBasis_restrict Δ v)]
  by_cases h : v.val ∈ compatibleCMIndices Δ <;> simp [h]

variable {ι : Type*} {b : Module.Basis ι ℂ (SH (gammaDelta N Δ))} {a : ι → ℕ → ℂ}
  {Δ}

private theorem eigenvalue_of_coordinate (h : Good Δ b a)
    (i : ι) (v : compatibleIndices Δ) (hv : (oldBasis Δ).repr (b i) v ≠ 0)
    (q : ℕ) (hq : q.Prime) (hg : ¬ q ∣ N) : a i q = qCoeff v.val.2.toCuspForm q := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have he := Scan.repr_diagonal (oldBasis Δ)
    (heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) q)
    (fun w => qCoeff w.val.2.toCuspForm q) (fun w => oldBasis_good Δ w q hq hg) (b i) v
  rw [h i q hq hg, map_smul, Finsupp.smul_apply, smul_eq_mul] at he
  exact mul_right_cancel₀ hv he

/-- Match any simultaneous eigenbasis with all old copies, preserving the
eigenvalues at every good prime and the CM decomposition. -/
theorem match_oldforms [Fintype ι] (h : Good Δ b a) :
    ∃ e : ι ≃ compatibleIndices Δ,
      (∀ i q, Nat.Prime q → ¬ q ∣ N → a i q = qCoeff (e i).val.2.toCuspForm q) ∧
      (∀ i, b i ∈ cmSubspaceDelta N Δ ↔ (e i).val ∈ compatibleCMIndices Δ) ∧
      (∀ i, b i ∈ nonCMSubspace Δ ↔ (e i).val ∉ compatibleCMIndices Δ) := by
  let : Fintype (compatibleIndices Δ) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := match_coordinates (oldBasis Δ) b
  have hv := fun i => eigenvalue_of_coordinate h i (e i) (he i)
  have hc (i : ι) (w : compatibleIndices Δ) (hw : (oldBasis Δ).repr (b i) w ≠ 0) :
      (e i).val ∈ compatibleCMIndices Δ ↔ w.val ∈ compatibleCMIndices Δ :=
    cm_congr Δ (e i) w (fun q hq hg =>
      (hv i q hq hg).symm.trans (eigenvalue_of_coordinate h i w hw q hq hg))
  refine ⟨e, hv, fun i => ?_, fun i => ?_⟩
  · rw [mem_cm_iff]
    exact ⟨fun hm => hm (e i) (he i), fun hm w hw => (hc i w hw).mp hm⟩
  · rw [mem_nonCM_iff]
    exact ⟨fun hm => hm (e i) (he i), fun hm w hw => mt (hc i w hw).mpr hm⟩

private def flattenCM (Δ : Subgroup (ZMod N)ˣ) :
    {v : compatibleIndices Δ // v.val ∈ compatibleCMIndices Δ} ≃ compatibleCMIndices Δ :=
  Equiv.subtypeSubtypeEquivSubtype fun ⟨χ, hχ, _⟩ => ⟨χ, hχ⟩

/-- All three norms in Proposition 4.1 computed with the chosen basis.
Each vector contributes its Hecke eigenvalue, including every old copy. -/
theorem norms [Fintype ι] (h : Good Δ b a) (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) :
    (∑ i, ‖a i ℓ‖ ^ 2) = classicalCMNorm Δ ℓ + classicalNonCMNorm Δ ℓ ∧
    (∑ i : {i // b i ∈ cmSubspaceDelta N Δ}, ‖a i.val ℓ‖ ^ 2) = classicalCMNorm Δ ℓ ∧
    (∑ i : {i // b i ∈ nonCMSubspace Δ}, ‖a i.val ℓ‖ ^ 2) = classicalNonCMNorm Δ ℓ := by
  obtain ⟨e, he, hc, hn⟩ := match_oldforms h
  let : Fintype (compatibleCMIndices Δ) := Fintype.ofFinite _
  let : Fintype (compatibleNonCMIndices Δ) := Fintype.ofFinite _
  have hc' : (∑ i : {i // b i ∈ cmSubspaceDelta N Δ}, ‖a i.val ℓ‖ ^ 2) = classicalCMNorm Δ ℓ := by
    unfold classicalCMNorm
    refine Fintype.sum_equiv ((Equiv.subtypeEquiv e hc).trans (flattenCM Δ)) _ _ ?_
    intro i
    rw [he i.val ℓ Fact.out hg]
    rfl
  have hn' : (∑ i : {i // b i ∈ nonCMSubspace Δ}, ‖a i.val ℓ‖ ^ 2) = classicalNonCMNorm Δ ℓ := by
    unfold classicalNonCMNorm
    refine Fintype.sum_equiv (Equiv.subtypeEquiv e hn) _ _ ?_
    intro i
    rw [he i.val ℓ Fact.out hg]
    rfl
  refine ⟨?_, hc', hn'⟩
  rw [← hc', ← hn']
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => b i ∈ cmSubspaceDelta N Δ)
    (fun i => ‖a i ℓ‖ ^ 2)]
  congr 1
  refine Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl ι)
    (fun i => (not_congr (hc i)).trans (hn i).symm)) _ _ ?_
  intro i
  rfl

/-- The complex trace formula before Proposition 4.1. -/
theorem trace [Fintype ι] (h : Good Δ b a) (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) :
    LinearMap.trace ℂ XΔ
      (sumSqOp (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ
        ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg)) =
      ((∑ i, ‖a i ℓ‖ ^ 2 : ℝ) : ℂ) :=
  sumSqOp_trace_eq_sum_norm_sq N Δ ℓ hg b (fun i => a i ℓ)
    (fun i => h i ℓ Fact.out hg)

#print axioms exists_allGood
#print axioms oldBasis_allGood
#print axioms AllGood.good
#print axioms oldBasis_good
#print axioms match_oldforms
#print axioms norms
#print axioms trace

end
end Paper60.Criterion.Basis
