import Paper60.Exceptional37Work.CoverSignature
import TauCeti.FieldTheory.FunctionField.Place.Extension.RamificationGroup
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.RingTheory.LocalRing.RamificationGroup.Graded

/-! # `X_Δ₃₇(37)`: cyclic stabilizers and the fixed-point form of Riemann–Hurwitz

Let `F` be the function field of `X_Δ₃₇(37)` and `G` a finite group of `ℂ`-automorphisms of `F`,
with fixed field `E = F^G`.

* `relativeDegree_eq_one`, `card_stabilizer_eq_ramificationIdx`: over `ℂ` every residue degree is
  one, so the stabilizer of a place in `Gal(F/E)` has order `e(P | P ∩ E)`.
* `isCyclic_ramificationGroup_zero`: the inertia group of a place is cyclic (the tame quotient
  `G₀/G₁` is cyclic, and `G₁ = 1` in characteristic zero).
* `exists_orderOf_eq_ramificationIdx`: some automorphism of order `e(P | P ∩ E)` fixes `P`.
* `lefschetz_field`: **Riemann–Hurwitz in fixed-point form**,
  `2g - 2 = |G| (2γ - 2) + ∑_{1 ≠ h ∈ G} #Fix(h)`, and nontrivial elements have finitely many
  fixed places.
* `exists_hurwitz_data_idx`: the branch data of `F/F^G`, each index realized by a place.
* `place_map_autField_eq_iff`, `fixCount`, `finite_fix_of_ne_one`: the same on points of
  `X_Δ₃₇(37)`.
* `lefschetz_cyclic_eight`: for `g` of order `8`,
  `6 = 8 (2γ - 2) + 4 #Fix(g) + 2 #Fix(g²) + #Fix(g⁴)`.
* `exists_orderOf_eight_fixed`: if `#Aut = 48`, an automorphism of order eight has a fixed point.
-/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction

section Field

variable (G : Subgroup (CoverField ≃ₐ[ℂ] CoverField)) [Finite G]

local notation "E" => (IntermediateField.fixedField G)

theorem place_degree_eq_one (P : Place ℂ CoverField) : P.degree = 1 :=
  P.degree_eq_one_of_isAlgClosed_of_isFunctionField MeromorphicFunction.isFunctionField

theorem fixedField_isFunctionField : IsFunctionField ℂ E :=
  MeromorphicFunction.isFunctionField.fixedField G

/-- Over `ℂ` all residue degrees are one. -/
theorem relativeDegree_eq_one (P : Place ℂ CoverField) : Place.relativeDegree ℂ E P = 1 := by
  have h := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict ℂ E P
  rw [place_degree_eq_one,
    (P.restrict ℂ E).degree_eq_one_of_isAlgClosed_of_isFunctionField (fixedField_isFunctionField G),
    Module.finrank_self] at h
  simpa using h.symm

/-- **The stabilizer of a place in `Gal(F/F^G)` has order `e`.** -/
theorem card_stabilizer_eq_ramificationIdx (P : Place ℂ CoverField) :
    Nat.card (MulAction.stabilizer (CoverField ≃ₐ[E] CoverField) P) =
      Place.ramificationIdx E P := by
  have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := ℂ) (F := E) P
  have hstab := Place.ncard_mul_card_stabilizer_eq_finrank (k := ℂ) (F := E) P
  rw [relativeDegree_eq_one, mul_one] at hfund
  have hpos : 0 < Module.finrank E CoverField := Module.finrank_pos
  have hne : {Q : Place ℂ CoverField | Q.restrict ℂ E = P.restrict ℂ E}.ncard ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfund; omega
  rw [← hstab] at hfund
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) hfund).symm

/-- **Inertia groups are cyclic** (characteristic zero, residue field `ℂ`). -/
theorem isCyclic_ramificationGroup_zero (P : Place ℂ CoverField) :
    IsCyclic (Place.ramificationGroup E P 0) := by
  have hFE := fixedField_isFunctionField G
  have hsep : Algebra.IsSeparable (P.restrict ℂ E).ResidueField P.ResidueField :=
    (Place.isSeparable_residueField_iff_of_degree_eq_one P (place_degree_eq_one P)
      ((P.restrict ℂ E).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)).mpr inferInstance
  have key : ∀ A B : Subgroup (P.integers.decompositionSubgroup E),
      A = IsLocalRing.ramificationGroup _ P.integers 0 →
      B = IsLocalRing.ramificationGroup _ P.integers 1 → ∀ [Finite A] [(B.subgroupOf A).Normal],
      IsCyclic (A ⧸ B.subgroupOf A) := by
    rintro A B rfl rfl _ _
    exact IsLocalRing.isCyclic_ramificationGroupGraded_zero (P.restrict ℂ E).integers
  have hc : IsCyclic (Place.ramificationGroup E P 0 ⧸
      (Place.ramificationGroup E P 1).subgroupOf (Place.ramificationGroup E P 0)) :=
    key _ _ (Place.ramificationGroup_def E P 0) (Place.ramificationGroup_def E P 1)
  have : CharZero P.ResidueField := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : Finite (Place.ramificationGroup E P 1) :=
    Finite.of_injective (fun g : Place.ramificationGroup E P 1 ↦
      ((g : P.integers.decompositionSubgroup E) : CoverField ≃ₐ[E] CoverField))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
  have h1 := Place.ramificationGroup_one_eq_bot E P
  refine isCyclic_of_injective (QuotientGroup.mk'
    ((Place.ramificationGroup E P 1).subgroupOf (Place.ramificationGroup E P 0))) ?_
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', h1, Subgroup.bot_subgroupOf]

/-- **Some automorphism of order `e(P)` fixes `P`.** -/
theorem exists_orderOf_eq_ramificationIdx (P : Place ℂ CoverField) :
    ∃ σ : CoverField ≃ₐ[E] CoverField, orderOf σ = Place.ramificationIdx E P ∧ σ • P = P := by
  have hFE := fixedField_isFunctionField G
  have hsep : Algebra.IsSeparable (P.restrict ℂ E).ResidueField P.ResidueField :=
    (Place.isSeparable_residueField_iff_of_degree_eq_one P (place_degree_eq_one P)
      ((P.restrict ℂ E).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)).mpr inferInstance
  have hcyc := isCyclic_ramificationGroup_zero G P
  have hcard : Nat.card (Place.ramificationGroup E P 0) = Place.ramificationIdx E P := by
    rw [Place.ramificationGroup_zero]
    exact Place.card_inertiaSubgroup E P
  have : Finite (Place.ramificationGroup E P 0) :=
    Finite.of_injective (fun g : Place.ramificationGroup E P 0 ↦
      ((g : P.integers.decompositionSubgroup E) : CoverField ≃ₐ[E] CoverField))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Place.ramificationGroup E P 0)
  refine ⟨((τ : P.integers.decompositionSubgroup E) : CoverField ≃ₐ[E] CoverField), ?_, ?_⟩
  · rw [← hcard, ← hτ, Subgroup.orderOf_coe, Subgroup.orderOf_coe]
  · have hmem : ((τ : P.integers.decompositionSubgroup E) : CoverField ≃ₐ[E] CoverField) ∈
        MulAction.stabilizer (CoverField ≃ₐ[E] CoverField) P := by
      rw [Place.stabilizer_eq_decompositionSubgroup]
      exact (τ : P.integers.decompositionSubgroup E).2
    exact MulAction.mem_stabilizer_iff.mp hmem

/-- `G` is the full group of automorphisms of `F` over `F^G`. -/
theorem fixingSubgroup_fixedField_eq : (IntermediateField.fixedField G).fixingSubgroup = G := by
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
  · rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv E).toEquiv,
      IsGalois.card_aut_eq_finrank, IsGaloisGroup.card_eq_finrank G E CoverField]

/-- `Gal(F/F^G) ≅ G`, by restriction of scalars. -/
noncomputable def galEquiv : (CoverField ≃ₐ[E] CoverField) ≃* G :=
  (IntermediateField.fixingSubgroupEquiv E).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField_eq G))

theorem coe_galEquiv (σ : CoverField ≃ₐ[E] CoverField) :
    ((galEquiv G σ : G) : CoverField ≃ₐ[ℂ] CoverField) = σ.restrictScalars ℂ :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The stabilizer of `P` in `G` has order `e(P | P ∩ F^G)`. -/
theorem card_fix_eq_ramificationIdx (P : Place ℂ CoverField) :
    Nat.card {h : G // P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P} =
      Place.ramificationIdx E P := by
  rw [← card_stabilizer_eq_ramificationIdx G P]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (galEquiv G).toEquiv fun σ ↦ ?_)
  rw [MulAction.mem_stabilizer_iff, Place.smul_eq_map]
  change _ ↔ P.map ((galEquiv G σ : G) : CoverField ≃ₐ[ℂ] CoverField) = P
  rw [coe_galEquiv]

open Classical in
/-- **Riemann–Hurwitz in fixed-point form**: `2g - 2 = |G| (2γ - 2) + ∑_{h ≠ 1} #Fix(h)`. -/
theorem lefschetz_field [Fintype G] :
    (∀ h : G, h ≠ 1 →
      {P : Place ℂ CoverField | P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P}.Finite) ∧
    (6 : ℤ) = Nat.card G * (2 * (genus ℂ E : ℤ) - 2) +
      ∑ h : G, if h = 1 then 0 else
        ({P : Place ℂ CoverField | P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P}.ncard : ℤ) := by
  classical
  have hF := MeromorphicFunction.isFunctionField (X := CoverCurve)
  have hex : IsIntegrallyClosedIn ℂ CoverField := isIntegrallyClosedIn_of_isAlgClosed
  have hcard : Module.finrank E CoverField = Nat.card G :=
    (IsGaloisGroup.card_eq_finrank G E CoverField).symm
  have hFE := fixedField_isFunctionField G
  have hexE : IsIntegrallyClosedIn ℂ E :=
    (IntermediateField.fixedField G).val.isIntegrallyClosedIn
      (IntermediateField.fixedField G).val.injective hex
  have htame : ∀ P : Place ℂ CoverField, Place.IsTame ℂ E P := fun P ↦
    Place.isTame_of_charZero ℂ E P
  have hhur : 2 * (genus ℂ CoverField : ℤ) - 2 =
      Module.finrank E CoverField * (2 * (genus ℂ E : ℤ) - 2) +
        Divisor.degree (Divisor.tameDifferent ℂ CoverField hFE) := by
    have := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE hF hexE hex).mpr htame
    rwa [geometricDegree_eq_finrank] at this
  rw [coverField_genus, hcard] at hhur
  set T := (Divisor.tameDifferent ℂ CoverField hFE).support with hT
  -- the number of nontrivial elements of `G` fixing `P`
  have hcount : ∀ P : Place ℂ CoverField, (Place.ramificationIdx E P : ℤ) - 1 =
      ∑ h : G, if h ≠ 1 ∧ P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P then 1 else 0 := by
    intro P
    rw [Finset.sum_boole, ← card_fix_eq_ramificationIdx G P]
    have h1 : Nat.card {h : G // P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P} =
        (Finset.univ.filter fun h : G ↦ P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : (Finset.univ.filter fun h : G ↦ P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P) =
        insert 1 (Finset.univ.filter fun h : G ↦
          h ≠ 1 ∧ P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P) := by
      ext h
      by_cases hh : h = 1
      · subst hh
        simp only [OneMemClass.coe_one, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, true_or, iff_true]
        exact Place.map_refl P
      · simp [hh]
    rw [h1, h2, Finset.card_insert_of_notMem (by simp)]
    push_cast
    ring
  have hdeg : (Divisor.degree (Divisor.tameDifferent ℂ CoverField hFE) : ℤ) =
      ∑ P ∈ T, ((Place.ramificationIdx E P : ℤ) - 1) := by
    rw [Divisor.degree_eq_sum_support]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [show (Divisor.tameDifferent ℂ CoverField hFE) P = _ from
      Divisor.coeff_tameDifferent ℂ CoverField hFE P, place_degree_eq_one]
    simp
  -- every fixed place of a nontrivial element lies in the support of the different
  have hsub : ∀ h : G, h ≠ 1 → ∀ P : Place ℂ CoverField,
      P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P → P ∈ T := by
    intro h hh P hP
    rw [hT, Finsupp.mem_support_iff, show (Divisor.tameDifferent ℂ CoverField hFE) P = _ from
      Divisor.coeff_tameDifferent ℂ CoverField hFE P]
    have := hcount P
    have hpos : (0 : ℤ) < ∑ h : G, if h ≠ 1 ∧ P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P
        then 1 else 0 := by
      refine lt_of_lt_of_le (b := if h ≠ 1 ∧ P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P
        then 1 else 0) (by simp [hh, hP]) ?_
      exact Finset.single_le_sum (f := fun h : G ↦ if h ≠ 1 ∧
        P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P then (1 : ℤ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ h)
    omega
  have hswap : ∑ P ∈ T, ((Place.ramificationIdx E P : ℤ) - 1) =
      ∑ h : G, if h = 1 then 0 else
        ({P : Place ℂ CoverField | P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P}.ncard : ℤ) := by
    rw [Finset.sum_congr rfl fun P _ ↦ hcount P, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hh : h = 1
    · simp [hh]
    · simp only [hh, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      rw [Finset.sum_boole]
      have hset : {P : Place ℂ CoverField | P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P} =
          ↑(T.filter fun P ↦ P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P) := by
        ext P
        simp only [Set.mem_ofPred_eq, Finset.coe_filter]
        exact ⟨fun hP ↦ ⟨hsub h hh P hP, hP⟩, fun hP ↦ hP.2⟩
      rw [hset, Set.ncard_coe_finset]
  refine ⟨fun h hh ↦ T.finite_toSet.subset fun P hP ↦ hsub h hh P hP, ?_⟩
  rw [← hswap, ← hdeg]
  push_cast at hhur
  linarith

/-- **Riemann–Hurwitz for `F → F^G` with the places realizing the branch indices.** -/
theorem exists_hurwitz_data_idx :
    ∃ (γ : ℕ) (e : Multiset ℕ), γ = genus ℂ E ∧
      (∀ n ∈ e, 2 ≤ n ∧ ∃ P' : Place ℂ CoverField, Place.ramificationIdx E P' = n) ∧
      (Nat.card G : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6 := by
  classical
  have hF := MeromorphicFunction.isFunctionField (X := CoverCurve)
  have hex : IsIntegrallyClosedIn ℂ CoverField := isIntegrallyClosedIn_of_isAlgClosed
  have hcard : Module.finrank E CoverField = Nat.card G :=
    (IsGaloisGroup.card_eq_finrank G E CoverField).symm
  have hFE := fixedField_isFunctionField G
  have hexE : IsIntegrallyClosedIn ℂ E :=
    (IntermediateField.fixedField G).val.isIntegrallyClosedIn
      (IntermediateField.fixedField G).val.injective hex
  have htame : ∀ P : Place ℂ CoverField, Place.IsTame ℂ E P := fun P ↦
    Place.isTame_of_charZero ℂ E P
  have hfinite := Place.finite_setOf_one_lt_ramificationIdxIn hF hFE
  let s : Finset (Place ℂ E) := hfinite.toFinset
  have hhur : 2 * (genus ℂ CoverField : ℤ) - 2 =
      Module.finrank E CoverField * (2 * (genus ℂ E : ℤ) - 2) +
        Divisor.degree (Divisor.tameDifferent ℂ CoverField hFE) := by
    have := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE hF hexE hex).mpr htame
    rwa [geometricDegree_eq_finrank] at this
  have hbranch : (Divisor.degree (Divisor.tameDifferent ℂ CoverField hFE) : ℚ) =
      Module.finrank E CoverField *
        ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn CoverField : ℚ)) * P.degree := by
    refine Divisor.degree_tameDifferent_eq_finrank_mul_sum hFE hF s fun P' hP' ↦ ?_
    refine hfinite.mem_toFinset.mpr ?_
    rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
  set e : Multiset ℕ :=
    s.val.bind fun P ↦ Multiset.replicate P.degree (P.ramificationIdxIn CoverField) with he
  have hsum : (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum =
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn CoverField : ℚ)) * P.degree := by
    rw [he, Multiset.map_bind, Multiset.sum_bind, Finset.sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun P _ ↦ ?_)
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, mul_comm]
  refine ⟨genus ℂ E, e, rfl, ?_, ?_⟩
  · intro n hn
    rw [he, Multiset.mem_bind] at hn
    obtain ⟨P, hPs, hnP⟩ := hn
    have hn' := Multiset.eq_of_mem_replicate hnP
    subst hn'
    have hP1 : 1 < P.ramificationIdxIn CoverField := by
      have := hfinite.mem_toFinset.mp hPs
      simpa using this
    obtain ⟨P', hP'⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ) hFE hF P
    rw [Place.ramificationIdxIn_eq_ramificationIdx hP'] at hP1 ⊢
    exact ⟨hP1, P', rfl⟩
  · have hcastQ := congrArg (fun n : ℤ ↦ (n : ℚ)) hhur
    push_cast at hcastQ
    rw [hbranch, coverField_genus] at hcastQ
    rw [hsum, ← hcard]
    push_cast at hcastQ
    linarith [hcastQ]

end Field

/-- **If `#Aut(X_Δ₃₇(37)) = 48`, some automorphism of order eight has a fixed point** (the branch
index `8` of the signature `(0; 2, 4, 8)` is the order of a cyclic inertia group). -/
theorem exists_orderOf_eight_fixed (h48 : Nat.card (Analytic.Aut H) = 48) :
    ∃ g : Analytic.Aut H, orderOf g = 8 ∧ ∃ x : CoverCurve, g x = x := by
  classical
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := Finite.of_injective _ autField.symm.injective
  let G : Subgroup (CoverField ≃ₐ[ℂ] CoverField) := ⊤
  have hc : Nat.card G = 48 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, ← Nat.card_congr autField.toEquiv, h48]
  obtain ⟨γ, br, -, hbr, hkey⟩ := exists_hurwitz_data_idx G
  rw [hc] at hkey
  have hbr' : ∀ n ∈ br, 2 ≤ n ∧ n ∣ 48 ∧ ¬ 3 ∣ n := by
    intro n hn
    obtain ⟨h2, P', hP'⟩ := hbr n hn
    have hst := card_stabilizer_eq_ramificationIdx G P'
    rw [hP'] at hst
    refine ⟨h2, ?_, ?_⟩
    · rw [← hst, ← hc, ← Nat.card_congr (galEquiv G).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    · rw [← hst]
      exact not_three_dvd_card_stabilizer G P'
  obtain ⟨-, rfl⟩ := branch_data_48 γ br hbr' (by exact_mod_cast hkey)
  obtain ⟨-, P', hP'⟩ := hbr 8 (by simp)
  obtain ⟨σ, hσ, hσP⟩ := exists_orderOf_eq_ramificationIdx G P'
  rw [hP'] at hσ
  let ρ : (CoverField ≃ₐ[IntermediateField.fixedField G] CoverField) →*
      (CoverField ≃ₐ[ℂ] CoverField) :=
    { toFun := fun t ↦ t.restrictScalars ℂ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hρ : Function.Injective ρ := AlgEquiv.restrictScalars_injective ℂ
  refine ⟨autField.symm (ρ σ), ?_, ?_⟩
  · exact ((orderOf_injective autField.symm.toMonoidHom autField.symm.injective (ρ σ)).trans
      (orderOf_injective ρ hρ σ)).trans hσ
  · obtain ⟨x, rfl⟩ := place_surjective P'
    refine ⟨x, eq_of_map_place_eq _ x ?_⟩
    rw [MulEquiv.apply_symm_apply]
    rw [Place.smul_eq_map] at hσP
    exact hσP

section Points

/-- **A place is fixed by `u^*` iff its point is fixed by `u`.** -/
theorem place_map_autField_eq_iff (u : Analytic.Aut H) (x : CoverCurve) :
    (place x).map (autField u) = place x ↔ u x = x := by
  refine ⟨eq_of_map_place_eq u x, fun hx ↦ ?_⟩
  have hp := MeromorphicComparison.place_points (autField u) x
  have e : MeromorphicComparison.points (autField u) x = x := by
    rw [← autField_symm_apply_eq_points, MulEquiv.symm_apply_apply]
    conv_lhs => rw [← hx]
    simp
  rw [e] at hp
  conv_lhs => rw [hp]
  exact Place.map_map_symm (autField u) (place x)

/-- The number of fixed points of an automorphism. -/
noncomputable def fixCount (u : Analytic.Aut H) : ℕ := {x : CoverCurve | u x = x}.ncard

theorem ncard_fixedPlaces (u : Analytic.Aut H) :
    {P : Place ℂ CoverField | P.map (autField u) = P}.ncard = fixCount u := by
  have hset : {P : Place ℂ CoverField | P.map (autField u) = P} =
      place '' {x : CoverCurve | u x = x} := by
    ext P
    obtain ⟨x, rfl⟩ := place_surjective P
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    rw [place_map_autField_eq_iff]
    exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ place_injective hyx ▸ hy⟩
  rw [hset, Set.ncard_image_of_injective _ place_injective]
  rfl

theorem mul_apply' (u v : Analytic.Aut H) (x : CoverCurve) : (u * v) x = u (v x) := rfl

theorem pow_apply_of_apply_eq {u : Analytic.Aut H} {x : CoverCurve} (h : u x = x) (n : ℕ) :
    (u ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply', h, ih]

/-- Fixed points of `u` are fixed by every power of `u`. -/
theorem fix_subset_fix_pow (u : Analytic.Aut H) (n : ℕ) :
    {x : CoverCurve | u x = x} ⊆ {x : CoverCurve | (u ^ n) x = x} :=
  fun _ hx ↦ pow_apply_of_apply_eq hx n

theorem fixCount_eq_of_pow {u v : Analytic.Aut H} {m n : ℕ} (hv : v = u ^ m) (hu : u = v ^ n) :
    fixCount v = fixCount u := by
  unfold fixCount
  congr 1
  apply Set.Subset.antisymm
  · intro x hx
    have := pow_apply_of_apply_eq (u := v) hx n
    rwa [← hu] at this
  · intro x hx
    have := pow_apply_of_apply_eq (u := u) hx m
    rwa [← hv] at this

/-- **A nontrivial automorphism has finitely many fixed points.** -/
theorem finite_fix_of_ne_one {u : Analytic.Aut H} (hu : u ≠ 1) :
    {x : CoverCurve | u x = x}.Finite := by
  classical
  let G : Subgroup (CoverField ≃ₐ[ℂ] CoverField) := Subgroup.zpowers (autField u)
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := Finite.of_injective _ autField.symm.injective
  let : Fintype G := Fintype.ofFinite G
  have hne : (⟨autField u, Subgroup.mem_zpowers _⟩ : G) ≠ 1 := by
    intro h
    apply hu
    have h' : autField u = 1 := congrArg Subtype.val h
    rwa [map_eq_one_iff _ autField.injective] at h'
  have hfin := (lefschetz_field G).1 _ hne
  have hset : {x : CoverCurve | u x = x} =
      place ⁻¹' {P : Place ℂ CoverField | P.map (autField u) = P} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact (place_map_autField_eq_iff u x).symm
  rw [hset]
  exact hfin.preimage place_injective.injOn

/-- **Riemann–Hurwitz for a cyclic group of order eight**:
`6 = 8 (2γ - 2) + 4 #Fix(g) + 2 #Fix(g²) + #Fix(g⁴)`. -/
theorem lefschetz_cyclic_eight (g : Analytic.Aut H) (hg : orderOf g = 8) :
    ∃ γ : ℕ, (6 : ℤ) = 8 * (2 * (γ : ℤ) - 2) + 4 * fixCount g + 2 * fixCount (g ^ 2) +
      fixCount (g ^ 4) := by
  classical
  set σ := autField g with hσ
  have hσ8 : orderOf σ = 8 :=
    (orderOf_injective autField.toMonoidHom autField.injective g).trans hg
  let G : Subgroup (CoverField ≃ₐ[ℂ] CoverField) := Subgroup.zpowers σ
  have hfin : IsOfFinOrder σ := by
    rw [← orderOf_pos_iff, hσ8]; norm_num
  have : Finite G := by
    have e := finEquivZPowers hfin
    exact Finite.of_equiv _ e
  let : Fintype G := Fintype.ofFinite G
  have hL := (lefschetz_field G).2
  refine ⟨genus ℂ (IntermediateField.fixedField G), ?_⟩
  have hcardG : Nat.card G = 8 := by rw [Nat.card_zpowers, hσ8]
  rw [hcardG] at hL
  -- reindex the sum by `Fin 8`
  have hsum : (∑ h : G, if h = 1 then (0 : ℤ) else
      ({P : Place ℂ CoverField | P.map (h : CoverField ≃ₐ[ℂ] CoverField) = P}.ncard : ℤ)) =
      ∑ k : Fin 8, if σ ^ (k : ℕ) = 1 then (0 : ℤ) else (fixCount (g ^ (k : ℕ)) : ℤ) := by
    let e : Fin 8 ≃ G := (finCongr hσ8.symm).trans (finEquivZPowers hfin)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hek : ((e k : G) : CoverField ≃ₐ[ℂ] CoverField) = σ ^ (k : ℕ) := rfl
    have hne : (e k = 1) ↔ σ ^ (k : ℕ) = 1 := by
      rw [← hek]; exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Subtype.ext h⟩
    by_cases h1 : σ ^ (k : ℕ) = 1
    · simp [hne.mpr h1, h1]
    · have h2 : ¬ e k = 1 := fun h ↦ h1 (hne.mp h)
      simp only [h1, h2, ↓reduceIte]
      rw [hek, hσ, ← map_pow, ncard_fixedPlaces]
  rw [hsum] at hL
  have hp : ∀ k : ℕ, 0 < k → k < 8 → σ ^ k ≠ 1 := fun k hk hk8 ↦
    pow_ne_one_of_lt_orderOf (by omega) (by rw [hσ8]; exact hk8)
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if σ ^ k = 1 then (0 : ℤ) else
    (fixCount (g ^ k) : ℤ)) 8] at hL
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, ↓reduceIte, zero_add] at hL
  simp only [hp 1 (by norm_num) (by norm_num), hp 2 (by norm_num) (by norm_num),
    hp 3 (by norm_num) (by norm_num), hp 4 (by norm_num) (by norm_num),
    hp 5 (by norm_num) (by norm_num), hp 6 (by norm_num) (by norm_num),
    hp 7 (by norm_num) (by norm_num), ↓reduceIte] at hL
  have hpow : ∀ n, g ^ n = g ^ (n % 8) := fun n ↦ by rw [← hg, pow_mod_orderOf]
  have h3 : fixCount (g ^ 3) = fixCount g :=
    fixCount_eq_of_pow (m := 3) (n := 3) rfl (by rw [← pow_mul, hpow]; norm_num)
  have h5 : fixCount (g ^ 5) = fixCount g :=
    fixCount_eq_of_pow (m := 5) (n := 5) rfl (by rw [← pow_mul, hpow]; norm_num)
  have h7 : fixCount (g ^ 7) = fixCount g :=
    fixCount_eq_of_pow (m := 7) (n := 7) rfl (by rw [← pow_mul, hpow]; norm_num)
  have h6 : fixCount (g ^ 6) = fixCount (g ^ 2) :=
    fixCount_eq_of_pow (m := 3) (n := 3) (by rw [← pow_mul])
      (by rw [← pow_mul, hpow (6 * 3)])
  rw [pow_one, h3, h5, h7, h6] at hL
  push_cast at hL
  linarith

end Points

end Level37
end Paper60

#print axioms Paper60.Level37.card_stabilizer_eq_ramificationIdx
#print axioms Paper60.Level37.isCyclic_ramificationGroup_zero
#print axioms Paper60.Level37.exists_orderOf_eq_ramificationIdx
#print axioms Paper60.Level37.lefschetz_field
#print axioms Paper60.Level37.exists_hurwitz_data_idx
#print axioms Paper60.Level37.exists_orderOf_eight_fixed
#print axioms Paper60.Level37.place_map_autField_eq_iff
#print axioms Paper60.Level37.finite_fix_of_ne_one
#print axioms Paper60.Level37.lefschetz_cyclic_eight
