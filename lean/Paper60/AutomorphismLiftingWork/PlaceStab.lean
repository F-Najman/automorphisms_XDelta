import Paper60.Level63LiftComparison
import Paper60.CompactCurve
import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-! # Point stabilizers and branch data on a compact Riemann surface

Let `X` be a compact connected Riemann surface with function field `F = ℂ(X)`, and `G` a finite
group of `ℂ`-automorphisms of `F`, with fixed field `E = F^G`.  This file collects, for an
arbitrary such `X` (the level-37 versions in `Exceptional37Work` are stated for one curve):

* `card_stabilizer_eq_ramificationIdx`: the stabilizer of a place in `Gal(F/E)` has order
  `e(P | P ∩ E)` (all residue degrees are one over `ℂ`);
* `galEquiv : Gal(F/E) ≃* G`;
* `exists_branch_data`: Riemann–Hurwitz for `F/E` with branch multiset `e`, every entry `≥ 2` and
  dividing `|G|`, **and every ramification index `> 1` of a place of `F` occurring in `e`**;
* `autField : Aut(X) ≃* Aut(F/ℂ)`, `u ↦ (u⁻¹)^*`, and `place_map_autField_eq_iff`: `u^*` fixes the
  place of `x` iff `u` fixes `x`;
* `six_dvd_ramificationIdx_of_fixed`: if `u` has order `6` and fixes `x`, then `6 ∣ e(place x)`
  for `G = ⊤`. -/

namespace Paper60.PlaceStab

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

noncomputable section

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

section Field

variable (G : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)) [Finite G]

local notation "FX" => MeromorphicFunction X
local notation "E" => (IntermediateField.fixedField G)

theorem place_degree_eq_one (P : Place ℂ FX) : P.degree = 1 :=
  P.degree_eq_one_of_isAlgClosed_of_isFunctionField MeromorphicFunction.isFunctionField

theorem fixedField_isFunctionField : IsFunctionField ℂ E :=
  MeromorphicFunction.isFunctionField.fixedField G

/-- Over `ℂ` all residue degrees are one. -/
theorem relativeDegree_eq_one (P : Place ℂ FX) : Place.relativeDegree ℂ E P = 1 := by
  have h := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict ℂ E P
  rw [place_degree_eq_one,
    (P.restrict ℂ E).degree_eq_one_of_isAlgClosed_of_isFunctionField (fixedField_isFunctionField G),
    Module.finrank_self] at h
  simpa using h.symm

/-- **The stabilizer of a place in `Gal(F/F^G)` has order `e`.** -/
theorem card_stabilizer_eq_ramificationIdx (P : Place ℂ FX) :
    Nat.card (MulAction.stabilizer (FX ≃ₐ[E] FX) P) = Place.ramificationIdx E P := by
  have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := ℂ) (F := E) P
  have hstab := Place.ncard_mul_card_stabilizer_eq_finrank (k := ℂ) (F := E) P
  rw [relativeDegree_eq_one, mul_one] at hfund
  have hpos : 0 < Module.finrank E FX := Module.finrank_pos
  have hne : {Q : Place ℂ FX | Q.restrict ℂ E = P.restrict ℂ E}.ncard ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfund; omega
  rw [← hstab] at hfund
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) hfund).symm

/-- `G` is the full group of automorphisms of `F` over `F^G`. -/
theorem fixingSubgroup_fixedField_eq : (IntermediateField.fixedField G).fixingSubgroup = G := by
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
  · rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv E).toEquiv,
      IsGalois.card_aut_eq_finrank, IsGaloisGroup.card_eq_finrank G E FX]

/-- `Gal(F/F^G) ≅ G`, by restriction of scalars. -/
def galEquiv : (FX ≃ₐ[E] FX) ≃* G :=
  (IntermediateField.fixingSubgroupEquiv E).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField_eq G))

theorem coe_galEquiv (σ : FX ≃ₐ[E] FX) :
    ((galEquiv G σ : G) : FX ≃ₐ[ℂ] FX) = σ.restrictScalars ℂ :=
  AlgEquiv.ext fun _ ↦ rfl

/-- **Riemann–Hurwitz for `F → F^G`** with the branch multiset containing every ramification
index `> 1` of a place of `F`. -/
theorem exists_branch_data :
    ∃ (γ : ℕ) (e : Multiset ℕ),
      (∀ n ∈ e, 2 ≤ n ∧ n ∣ Nat.card G) ∧
      (∀ P : Place ℂ FX, 1 < Place.ramificationIdx E P → Place.ramificationIdx E P ∈ e) ∧
      (Nat.card G : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) =
        2 * (genus ℂ FX : ℚ) - 2 := by
  classical
  have hF := MeromorphicFunction.isFunctionField (X := X)
  have hex : IsIntegrallyClosedIn ℂ FX := isIntegrallyClosedIn_of_isAlgClosed
  have hcard : Module.finrank E FX = Nat.card G :=
    (IsGaloisGroup.card_eq_finrank G E FX).symm
  have hFE := fixedField_isFunctionField G
  have hexE : IsIntegrallyClosedIn ℂ E :=
    (IntermediateField.fixedField G).val.isIntegrallyClosedIn
      (IntermediateField.fixedField G).val.injective hex
  have htame : ∀ P : Place ℂ FX, Place.IsTame ℂ E P := fun P ↦
    Place.isTame_of_charZero ℂ E P
  have hfinite := Place.finite_setOf_one_lt_ramificationIdxIn hF hFE
  let s : Finset (Place ℂ E) := hfinite.toFinset
  have hhur : 2 * (genus ℂ FX : ℤ) - 2 =
      Module.finrank E FX * (2 * (genus ℂ E : ℤ) - 2) +
        Divisor.degree (Divisor.tameDifferent ℂ FX hFE) := by
    have := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE hF hexE hex).mpr htame
    rwa [geometricDegree_eq_finrank] at this
  have hbranch : (Divisor.degree (Divisor.tameDifferent ℂ FX hFE) : ℚ) =
      Module.finrank E FX *
        ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn FX : ℚ)) * P.degree := by
    refine Divisor.degree_tameDifferent_eq_finrank_mul_sum hFE hF s fun P' hP' ↦ ?_
    refine hfinite.mem_toFinset.mpr ?_
    rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
  set e : Multiset ℕ :=
    s.val.bind fun P ↦ Multiset.replicate P.degree (P.ramificationIdxIn FX) with he
  have hsum : (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum =
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn FX : ℚ)) * P.degree := by
    rw [he, Multiset.map_bind, Multiset.sum_bind, Finset.sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun P _ ↦ ?_)
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, mul_comm]
  have hGal : Nat.card (FX ≃ₐ[E] FX) = Nat.card G := Nat.card_congr (galEquiv G).toEquiv
  refine ⟨genus ℂ E, e, ?_, ?_, ?_⟩
  · intro n hn
    rw [he, Multiset.mem_bind] at hn
    obtain ⟨P, hPs, hnP⟩ := hn
    have hn' := Multiset.eq_of_mem_replicate hnP
    subst hn'
    have hP1 : 1 < P.ramificationIdxIn FX := by
      have := hfinite.mem_toFinset.mp hPs
      simpa using this
    obtain ⟨P', hP'⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ) hFE hF P
    rw [Place.ramificationIdxIn_eq_ramificationIdx hP'] at hP1 ⊢
    refine ⟨hP1, ?_⟩
    rw [← card_stabilizer_eq_ramificationIdx G P', ← hGal]
    exact Subgroup.card_subgroup_dvd_card _
  · intro P' hP'
    have hmem : P'.restrict ℂ E ∈ s := by
      refine hfinite.mem_toFinset.mpr ?_
      rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
    rw [he, Multiset.mem_bind]
    refine ⟨P'.restrict ℂ E, Finset.mem_val.mpr hmem, ?_⟩
    rw [Multiset.mem_replicate,
      (P'.restrict ℂ E).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE,
      Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
    exact ⟨one_ne_zero, rfl⟩
  · have hcastQ := congrArg (fun n : ℤ ↦ (n : ℚ)) hhur
    push_cast at hcastQ
    rw [hbranch] at hcastQ
    rw [hsum, ← hcard]
    linarith [hcastQ]

end Field

/-! ### Automorphisms of the surface and of its function field -/

/-- Automorphisms of the surface are automorphisms of its function field (`u ↦ (u⁻¹)^*`). -/
def autField : (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) ≃* (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) where
  toFun u := comapAlgEquiv u.symm
  invFun σ := (MeromorphicComparison.comapEquiv.symm σ).symm
  left_inv u := by
    change (MeromorphicComparison.comapEquiv.symm
      (MeromorphicComparison.comapEquiv (X := X) (Y := X) u.symm)).symm = u
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv σ := by
    change MeromorphicComparison.comapEquiv (X := X) (Y := X)
      (MeromorphicComparison.comapEquiv.symm σ).symm.symm = σ
    rw [Diffeomorph.symm_symm, Equiv.apply_symm_apply]
  map_mul' u v := by
    ext f x
    rfl

theorem autField_symm_apply_eq_points (σ : MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)
    (x : X) : (autField.symm σ).symm x = MeromorphicComparison.points σ x := rfl

/-- **A place is fixed by `u^*` iff its point is fixed by `u`.** -/
theorem place_map_autField_eq_iff (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (x : X) :
    (place x).map (autField u) = place x ↔ u x = x := by
  constructor
  · intro h
    set σ := autField u with hσ
    have h' : (place x).map σ.symm = place x := by
      conv_lhs => rw [← h]
      exact Place.map_symm_map _ _
    have hp := MeromorphicComparison.place_points σ x
    rw [h'] at hp
    have hx : MeromorphicComparison.points σ x = x := place_injective hp
    rw [← autField_symm_apply_eq_points, hσ, MulEquiv.symm_apply_apply] at hx
    conv_lhs => rw [← hx]
    simp
  · intro hx
    have hp := MeromorphicComparison.place_points (autField u) x
    have e : MeromorphicComparison.points (autField u) x = x := by
      rw [← autField_symm_apply_eq_points, MulEquiv.symm_apply_apply]
      conv_lhs => rw [← hx]
      simp
    rw [e] at hp
    conv_lhs => rw [hp]
    exact Place.map_map_symm (autField u) (place x)

/-- **A fixed point of an automorphism of order `m` forces `m ∣ e`** for the full group. -/
theorem dvd_ramificationIdx_of_fixed [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]
    (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (x : X) (hx : u x = x) :
    orderOf u ∣ Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ]
        MeromorphicFunction X))) (place x) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, (galEquiv ⊤ τ : (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ]
      MeromorphicFunction X))) = ⟨autField u, Subgroup.mem_top _⟩ :=
    ⟨(galEquiv ⊤).symm _, MulEquiv.apply_symm_apply _ _⟩
  have hc : τ.restrictScalars ℂ = autField u := by
    rw [← coe_galEquiv, hτ]
  have hord : orderOf τ = orderOf u := by
    rw [← MulEquiv.orderOf_eq (galEquiv ⊤) τ, hτ, Subgroup.orderOf_mk, MulEquiv.orderOf_eq]
  have hfix : τ ∈ MulAction.stabilizer (MeromorphicFunction X ≃ₐ[IntermediateField.fixedField
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))] MeromorphicFunction X)
      (place x) := by
    rw [MulAction.mem_stabilizer_iff, Place.smul_eq_map]
    have h1 : (place x).map (τ.restrictScalars ℂ) = place x := by
      rw [hc]
      exact (place_map_autField_eq_iff u x).mpr hx
    exact h1
  rw [← card_stabilizer_eq_ramificationIdx, ← hord]
  exact Subgroup.orderOf_dvd_natCard _ hfix

end

end Paper60.PlaceStab

#print axioms Paper60.PlaceStab.card_stabilizer_eq_ramificationIdx
#print axioms Paper60.PlaceStab.exists_branch_data
#print axioms Paper60.PlaceStab.place_map_autField_eq_iff
#print axioms Paper60.PlaceStab.dvd_ramificationIdx_of_fixed
