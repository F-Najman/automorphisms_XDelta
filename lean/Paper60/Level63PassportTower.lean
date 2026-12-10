import Paper60.Level63PassportExhaustion
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-! The tame passport of a tower is computed from its actual place fibers. -/

namespace Paper60.Level63.Passport

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators

noncomputable section

variable {k B E F : Type*} [Field k] [Field B] [Field E] [Field F]
  [Algebra k B] [Algebra k E] [Algebra k F] [Algebra B E] [Algebra E F] [Algebra B F]
  [IsScalarTower k B E] [IsScalarTower k B F] [IsScalarTower k E F] [IsScalarTower B E F]
  [FiniteDimensional B E] [FiniteDimensional E F] [FiniteDimensional B F]
  [Algebra.IsSeparable B E]
  [IsGalois B F] [IsGalois E F]

/-- The downstairs branch values of a finite Galois extension. -/
def branchPlaces (hB : IsFunctionField k B) (hF : IsFunctionField k F) :
    Finset (Place k B) :=
  (Place.finite_setOf_one_lt_ramificationIdxIn hF hB).toFinset

@[simp]
theorem mem_branchPlaces (hB : IsFunctionField k B) (hF : IsFunctionField k F)
    (P : Place k B) : P ∈ branchPlaces hB hF ↔ 1 < P.ramificationIdxIn F :=
  Set.Finite.mem_toFinset _

/-- All places in an intermediate fiber, with no repetitions. -/
def placeFiber (E : Type*) [Field E] [Algebra k E] [Algebra B E] [IsScalarTower k B E]
    [FiniteDimensional B E] (P : Place k B) : Finset (Place k E) :=
  (Place.finite_setOf_restrict_eq (k' := k) (F' := E) k B P).toFinset

@[simp]
theorem mem_placeFiber (P : Place k B) (Q : Place k E) :
    Q ∈ placeFiber E P ↔ Q.restrict k B = P :=
  Set.Finite.mem_toFinset _

/-- The local degrees of the intermediate map and the upper stabilizer orders. -/
def branchFiber (E F : Type*) [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra B E]
    [Algebra E F] [Algebra B F] [IsScalarTower k B E] [IsScalarTower k E F] [IsScalarTower k B F]
    [FiniteDimensional B E] [Algebra.IsIntegral E F] [Algebra.IsIntegral B F]
    (P : Place k B) : BranchFiber :=
  ⟨P.ramificationIdxIn F, (placeFiber E P).toList.map
    (fun Q ↦ (Q.ramificationIdx B, Q.ramificationIdxIn F))⟩

omit [FiniteDimensional B E] in
theorem ramificationIdxIn_eq_mul (hE : IsFunctionField k E)
    (hF : IsFunctionField k F) (Q : Place k E) :
    (Q.restrict k B).ramificationIdxIn F = Q.ramificationIdx B * Q.ramificationIdxIn F := by
  obtain ⟨R, hR⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k)
    (F := E) (F' := F) hE hF Q
  change R.restrict k E = Q at hR
  have hRP : R.restrict k B = Q.restrict k B := by
    rw [← Place.restrict_restrict (k₁ := k) (F₁ := E), hR]
  have hm := Place.ramificationIdx_restrict_mul (k₁ := k) (F₀ := B) (F₁ := E) R
  rw [hR, ← Place.ramificationIdxIn_eq_ramificationIdx hRP,
    ← Place.ramificationIdxIn_eq_ramificationIdx hR, mul_comm] at hm
  exact hm

private theorem ramificationIdxIn_pos (hE : IsFunctionField k E)
    (hF : IsFunctionField k F) (Q : Place k E) : 0 < Q.ramificationIdxIn F := by
  obtain ⟨R, hR⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k)
    (F := E) (F' := F) hE hF Q
  rw [Place.ramificationIdxIn_eq_ramificationIdx hR]
  exact Place.ramificationIdx_pos E R

/-- The degree sum and multiplicative indices for an actual intermediate fiber. -/
theorem branchFiber_localData [IsAlgClosed k]
    (hB : IsFunctionField k B) (hE : IsFunctionField k E) (hF : IsFunctionField k F)
    (hmark : ∀ Q : Place k E, Q.ramificationIdxIn F = 1 ∨
      Q.ramificationIdxIn F = 2 ∨ Q.ramificationIdxIn F = 3)
    {P : Place k B} (hP : P ∈ branchPlaces hB hF) :
    (branchFiber E F P).LocalData (Module.finrank B E) := by
  classical
  refine ⟨(mem_branchPlaces hB hF P).mp hP, ?_, ?_⟩
  · have hs := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
      k B hB P (mem_placeFiber (E := E) P)
    have hdeg (Q : Place k E) : Q.relativeDegree k B = 1 := by
      have hh := Q.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict (k := k) (F := B)
      simpa only [Module.finrank_self, one_mul, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE,
        (Q.restrict k B).degree_eq_one_of_isAlgClosed_of_isFunctionField hB, mul_one] using hh.symm
    simp only [hdeg, mul_one] at hs
    change (((placeFiber E P).toList.map _).map Prod.fst).sum = _
    simpa only [List.map_map, Function.comp_def, Finset.sum_map_toList] using hs
  · intro z hz
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hz
    have hQ' : Q.restrict k B = P := (mem_placeFiber P Q).mp (Finset.mem_toList.mp hQ)
    have hm := ramificationIdxIn_eq_mul (B := B) hE hF Q
    rw [hQ'] at hm
    exact ⟨Place.ramificationIdx_pos B Q, hm, hmark Q⟩

/-- A finite extension of a genus-zero function field has genus-zero base,
and its tame different has degree twice the extension degree minus two. -/
theorem tameDifferent_degree_of_genus_zero [IsAlgClosed k] [CharZero k]
    (hB : IsFunctionField k B) (hE : IsFunctionField k E) (hg : genus k E = 0) :
    Divisor.degree (Divisor.tameDifferent k E hB) = 2 * (Module.finrank B E : ℤ) - 2 := by
  have hBgen := genus_le_genus hB hE isIntegrallyClosedIn_of_isAlgClosed
    isIntegrallyClosedIn_of_isAlgClosed
  have hB0 : genus k B = 0 := by omega
  have hh := (two_mul_genus_sub_two_eq_iff_forall_isTame hB hE
    isIntegrallyClosedIn_of_isAlgClosed isIntegrallyClosedIn_of_isAlgClosed).mpr
      (fun P ↦ Place.isTame_of_charZero k B P)
  rw [geometricDegree_eq_finrank, hg, hB0] at hh
  push_cast at hh
  linarith

/-- The list of actual intermediate fibers over the branch values of the full extension. -/
def towerFibers (hB : IsFunctionField k B) (hF : IsFunctionField k F) : List BranchFiber :=
  (branchPlaces hB hF).toList.map (branchFiber E F)

private theorem fibers_pairwiseDisjoint [DecidableEq (Place k E)] (s : Finset (Place k B)) :
    (s : Set (Place k B)).PairwiseDisjoint (placeFiber E) := by
  intro P _ R _ hPR
  simp only [Function.onFun, Finset.disjoint_left]
  intro Q hQ hQ'
  exact hPR (((mem_placeFiber P Q).mp hQ).symm.trans ((mem_placeFiber R Q).mp hQ'))

omit [FiniteDimensional B E] in
private theorem restrict_mem_branch_of_ramified (hB : IsFunctionField k B)
    (hE : IsFunctionField k E) (hF : IsFunctionField k F) (Q : Place k E)
    (hQ : 1 < Q.ramificationIdx B ∨ 1 < Q.ramificationIdxIn F) :
    Q.restrict k B ∈ branchPlaces hB hF := by
  rw [mem_branchPlaces, ramificationIdxIn_eq_mul hE hF Q]
  have h := Place.ramificationIdx_pos B Q
  have h' := ramificationIdxIn_pos hE hF Q
  rcases hQ with hQ | hQ
  · exact hQ.trans_le (Nat.le_mul_of_pos_right _ h')
  · exact hQ.trans_le (Nat.le_mul_of_pos_left _ h)

omit [IsScalarTower B E F] [FiniteDimensional E F] [FiniteDimensional B F] in
private theorem cast_defect_branchFiber (P : Place k B) :
    ((branchFiber E F P).defect : ℤ) =
    ∑ Q ∈ placeFiber E P, ((Q.ramificationIdx B : ℤ) - 1) := by
  unfold BranchFiber.defect branchFiber
  rw [List.map_map, Finset.sum_map_toList, Nat.cast_sum]
  exact Finset.sum_congr rfl fun Q _ ↦ Int.natCast_sub (Place.ramificationIdx_pos B Q)

private theorem sum_towerFibers_defect_eq_degree [IsAlgClosed k]
    (hB : IsFunctionField k B) (hE : IsFunctionField k E) (hF : IsFunctionField k F) :
    ((List.map BranchFiber.defect (towerFibers (E := E) hB hF)).sum : ℤ) =
      Divisor.degree (Divisor.tameDifferent k E hB) := by
  classical
  let s := branchPlaces hB hF
  let T := Divisor.tameDifferent k E hB
  have hdeg (Q : Place k E) : Q.degree = 1 :=
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
  have hC (Q : Place k E) : T Q = (Q.ramificationIdx B : ℤ) - 1 :=
    Divisor.coeff_tameDifferent _ _ hB Q
  unfold towerFibers
  rw [List.map_map, Finset.sum_map_toList, Nat.cast_sum, Divisor.degree_eq_sum_support]
  simp only [Function.comp_def, cast_defect_branchFiber, hdeg, Nat.cast_one, mul_one]
  rw [← Finset.sum_biUnion (fibers_pairwiseDisjoint (E := E) s)]
  rw [Finset.sum_congr rfl fun Q _ ↦ (hC Q).symm]
  symm
  refine Finset.sum_subset (fun Q hQ ↦ ?_) (fun Q _ hQ ↦ Finsupp.notMem_support_iff.mp hQ)
  have hne := Finsupp.mem_support_iff.mp hQ
  rw [hC] at hne
  have hp := Place.ramificationIdx_pos B Q
  refine Finset.mem_biUnion.mpr ⟨Q.restrict k B, ?_, (mem_placeFiber _ _).mpr rfl⟩
  exact restrict_mem_branch_of_ramified hB hE hF Q (Or.inl (by omega))

/-- The tame defect of the actual intermediate cover of a sphere. -/
theorem sum_towerFibers_defect [IsAlgClosed k] [CharZero k]
    (hB : IsFunctionField k B) (hE : IsFunctionField k E) (hF : IsFunctionField k F)
    (hg : genus k E = 0) :
    (List.map BranchFiber.defect (towerFibers (E := E) hB hF)).sum =
      2 * Module.finrank B E - 2 := by
  have h := sum_towerFibers_defect_eq_degree hB hE hF
  rw [tameDifferent_degree_of_genus_zero hB hE hg] at h
  have hpos : 0 < Module.finrank B E := Module.finrank_pos
  omega

/-- The intermediate places with the indicated upper stabilizer order, for orders above one. -/
def markedPlaces (hE : IsFunctionField k E) (hF : IsFunctionField k F) (a : ℕ) :
    Finset (Place k E) :=
  (branchPlaces hE hF).filter (fun Q ↦ Q.ramificationIdxIn F = a)

private theorem list_profile_counts (e : ℕ) (l : List (ℕ × ℕ)) :
    (BranchFiber.profile ⟨e, l⟩).ordinary = (l.map (fun z ↦ if z.2 = 1 then 1 else 0)).sum ∧
    (BranchFiber.profile ⟨e, l⟩).double = (l.map (fun z ↦ if z.2 = 2 then 1 else 0)).sum ∧
    (BranchFiber.profile ⟨e, l⟩).triple = (l.map (fun z ↦ if z.2 = 3 then 1 else 0)).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons z zs ih =>
      refine ⟨?_, ?_, ?_⟩
      · change (if z.2 = 1 then 1 else 0) + (BranchFiber.profile ⟨e, zs⟩).ordinary = _
        rw [ih.1]
        rfl
      · change (if z.2 = 2 then 1 else 0) + (BranchFiber.profile ⟨e, zs⟩).double = _
        rw [ih.2.1]
        rfl
      · change (if z.2 = 3 then 1 else 0) + (BranchFiber.profile ⟨e, zs⟩).triple = _
        rw [ih.2.2]
        rfl

omit [IsScalarTower B E F] [FiniteDimensional E F] [Algebra.IsSeparable B E] in
/-- A profile entry of the classified list comes from an actual bottom place. -/
theorem mem_towerProfiles_iff (hB : IsFunctionField k B) (hF : IsFunctionField k F)
    (f : Fiber) :
    f ∈ (towerFibers (E := E) hB hF).map BranchFiber.profile ↔
      ∃ P ∈ branchPlaces hB hF, (branchFiber E F P).profile = f := by
  simp only [towerFibers, List.map_map, List.mem_map, Finset.mem_toList, Function.comp_def]

omit [IsScalarTower B E F] [FiniteDimensional E F] [FiniteDimensional B F]
  [Algebra.IsSeparable B E] in
/-- The three counts in the passport are cardinalities of actual preimage
sets of the bottom place, filtered by their ramification indices in the top field. -/
theorem branchFiber_profile_cards (P : Place k B) :
    let V := placeFiber E P
    let r (Q : Place k E) := Q.ramificationIdxIn F
    (branchFiber E F P).profile.ordinary = (V.filter (fun Q ↦ r Q = 1)).card ∧
    (branchFiber E F P).profile.double = (V.filter (fun Q ↦ r Q = 2)).card ∧
    (branchFiber E F P).profile.triple = (V.filter (fun Q ↦ r Q = 3)).card := by
  have h := list_profile_counts (P.ramificationIdxIn F) (branchFiber E F P).preimages
  simpa only [branchFiber, List.map_map, Function.comp_def, Finset.sum_map_toList,
    Finset.sum_boole, Nat.cast_id] using h

/-- The common bottom order in a passport entry is the product of the
intermediate local degree and the upper stabilizer order at any of its preimages. -/
theorem fiber_ramification_product (hE : IsFunctionField k E)
    (hF : IsFunctionField k F) {P : Place k B} {Q : Place k E} (hQ : Q ∈ placeFiber E P) :
    P.ramificationIdxIn F = Q.ramificationIdx B * Q.ramificationIdxIn F := by
  simpa only [(mem_placeFiber P Q).mp hQ] using ramificationIdxIn_eq_mul (B := B) hE hF Q

private theorem sum_profile_eq_markedPlaces
    (hB : IsFunctionField k B) (hE : IsFunctionField k E) (hF : IsFunctionField k F)
    (a : ℕ) (ha : 1 < a) (v : BranchFiber → ℕ)
    (hv : ∀ P : Place k B, v (branchFiber E F P) =
      ∑ Q ∈ placeFiber E P, if Q.ramificationIdxIn F = a then 1 else 0) :
    ((towerFibers (E := E) hB hF).map v).sum = (markedPlaces hE hF a).card := by
  classical
  let s := branchPlaces hB hF
  unfold towerFibers
  rw [List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_def, hv]
  rw [← Finset.sum_biUnion (fibers_pairwiseDisjoint (E := E) s), Finset.sum_boole]
  apply congrArg (Finset.card : Finset (Place k E) → ℕ)
  ext Q
  simp only [markedPlaces, Finset.mem_filter, Finset.mem_biUnion, mem_placeFiber, mem_branchPlaces]
  constructor
  · rintro ⟨_, heq⟩
    exact ⟨by omega, heq⟩
  · rintro ⟨hQ, heq⟩
    have hm := restrict_mem_branch_of_ramified hB hE hF Q (Or.inr hQ)
    exact ⟨⟨Q.restrict k B, hm, rfl⟩, heq⟩

/-- The order-two and order-three marks in the passport are exactly the globally
marked places of the intermediate field, each counted once. -/
theorem towerProfile_mark_totals
    (hB : IsFunctionField k B) (hE : IsFunctionField k E) (hF : IsFunctionField k F) :
    ((towerFibers (E := E) hB hF).map (fun b ↦ b.profile.double)).sum =
      (markedPlaces hE hF 2).card ∧
    ((towerFibers (E := E) hB hF).map (fun b ↦ b.profile.triple)).sum =
      (markedPlaces hE hF 3).card := by
  refine ⟨sum_profile_eq_markedPlaces hB hE hF 2 (by decide) _ ?_,
    sum_profile_eq_markedPlaces hB hE hF 3 (by decide) _ ?_⟩
  · intro P
    have h := (list_profile_counts (P.ramificationIdxIn F) (branchFiber E F P).preimages).2.1
    simpa only [branchFiber, List.map_map, Function.comp_def, Finset.sum_map_toList] using h
  · intro P
    have h := (list_profile_counts (P.ramificationIdxIn F) (branchFiber E F P).preimages).2.2
    simpa only [branchFiber, List.map_map, Function.comp_def, Finset.sum_map_toList] using h

/-- A characteristic-zero tower with an intermediate sphere and three double
marks and one triple mark gives one of the four level-63 passports. -/
theorem classify_tower [IsAlgClosed k] [CharZero k]
    (hB : IsFunctionField k B) (hE : IsFunctionField k E) (hF : IsFunctionField k F)
    (hg : genus k E = 0)
    (hmark : ∀ Q : Place k E, Q.ramificationIdxIn F = 1 ∨
      Q.ramificationIdxIn F = 2 ∨ Q.ramificationIdxIn F = 3)
    (h2 : (markedPlaces hE hF 2).card = 3) (h3 : (markedPlaces hE hF 3).card = 1)
    (hn : 2 ≤ Module.finrank B E) (hn' : Module.finrank B E ≤ 7) :
    Classified (Module.finrank B E) ((towerFibers (E := E) hB hF).map BranchFiber.profile) := by
  have ht := towerProfile_mark_totals hB hE hF
  refine classify_of_ramification_indices hn hn' _ ?_ (ht.1.trans h2) (ht.2.trans h3)
    (sum_towerFibers_defect hB hE hF hg)
  intro b hb
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hb
  exact branchFiber_localData hB hE hF hmark (Finset.mem_toList.mp hP)

omit [Algebra k E] [IsScalarTower k B E] [IsScalarTower k E F] in
/-- The Hurwitz bound for the genus-nine field makes the intermediate
degree at most seven when the upper extension has degree 96. -/
theorem finrank_intermediate_le_seven [IsAlgClosed k] [CharZero k]
    (hF : IsFunctionField k F) (hg : genus k F = 9)
    (h96 : Module.finrank E F = 96) : Module.finrank B E ≤ 7 := by
  have htwo : 2 ≤ genus k F := by omega
  have : Finite (F ≃ₐ[k] F) := finite_algEquiv_of_two_le_genus hF
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn) htwo
  have hb := card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero hF
    isIntegrallyClosedIn_of_isAlgClosed htwo
  let r (σ : F ≃ₐ[B] F) := σ.restrictScalars k
  have hr : Function.Injective r := fun _ _ h ↦
    AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
  have hc := (Nat.card_le_card_of_injective r hr).trans hb
  rw [IsGalois.card_aut_eq_finrank, hg] at hc
  have hmul := Module.finrank_mul_finrank B E F
  rw [h96] at hmul
  omega

/-- All four possible proper passports follow from the genus and the branch data
of the order-96 quotient. No branch orders of the larger group are assumed. -/
theorem classify_genusNine_tower [IsAlgClosed k] [CharZero k]
    (hB : IsFunctionField k B) (hE : IsFunctionField k E) (hF : IsFunctionField k F)
    (hg : genus k F = 9) (hgE : genus k E = 0) (h96 : Module.finrank E F = 96)
    (hmark : ∀ Q : Place k E, Q.ramificationIdxIn F = 1 ∨
      Q.ramificationIdxIn F = 2 ∨ Q.ramificationIdxIn F = 3)
    (h2 : (markedPlaces hE hF 2).card = 3) (h3 : (markedPlaces hE hF 3).card = 1)
    (hn : 2 ≤ Module.finrank B E) :
    Classified (Module.finrank B E) ((towerFibers (E := E) hB hF).map BranchFiber.profile) :=
  classify_tower hB hE hF hgE hmark h2 h3 hn (finrank_intermediate_le_seven hF hg h96)

end
end Paper60.Level63.Passport
