import Paper60.Exceptional37Work.CoverInversion
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-! # `X_Δ₃₇(37)`: the Riemann–Hurwitz formula for the full automorphism group

* `TauCeti.exists_hurwitz_data`: for a finite group `G` of automorphisms of a function field `F`
  of genus `g` over a field of characteristic zero, there are a genus `γ` (of `F^G`) and a multiset
  `e` of ramification indices, each `≥ 2` and dividing `|G|`, with
  `|G| (2γ - 2 + ∑ (1 - 1/e)) = 2g - 2`.  This is the first half of Tau Ceti's proof of the
  Hurwitz bound, together with `e ∣ |G|` from the fundamental identity.
* `Level37.card_coverAut_ne_192`: `#Aut(X_Δ₃₇(37)) ≠ 192`: with `g = 4` and `|G| = 192` the
  equation becomes `384 γ + 192 #e = 390 + ∑ 192/e`, which has no solution.
* `Level37.card_coverAut_mem_three`: `#Aut(X_Δ₃₇(37)) ∈ {12, 48, 120}`. -/

namespace TauCeti

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- **Riemann–Hurwitz for `F → F^G`**, in the form of branch data whose indices divide `|G|`. -/
theorem exists_hurwitz_data [CharZero k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (G : Subgroup (F ≃ₐ[k] F)) [Finite G] :
    ∃ (γ : ℕ) (e : Multiset ℕ), γ = genus k ↥(IntermediateField.fixedField G) ∧
      (∀ n ∈ e, 2 ≤ n ∧ n ∣ Nat.card G ∧
        ∃ P' : Place k F, n ∣ Nat.card (MulAction.stabilizer
          (F ≃ₐ[IntermediateField.fixedField G] F) P')) ∧
      (Nat.card G : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) =
        2 * (genus k F : ℚ) - 2 := by
  classical
  set E := IntermediateField.fixedField G
  have hcard : Module.finrank ↥E F = Nat.card G := (IsGaloisGroup.card_eq_finrank G E F).symm
  have hFE : IsFunctionField k ↥E := hF.fixedField G
  have hexE : IsIntegrallyClosedIn k ↥E := E.val.isIntegrallyClosedIn E.val.injective hex
  have htame : ∀ P : Place k F, Place.IsTame k (IntermediateField.fixedField G) P := fun P ↦
    Place.isTame_of_charZero k ↥(IntermediateField.fixedField G) P
  have hfinite := Place.finite_setOf_one_lt_ramificationIdxIn hF hFE
  let s : Finset (Place k ↥E) := hfinite.toFinset
  have hhur : 2 * (genus k F : ℤ) - 2 =
      Module.finrank ↥E F * (2 * (genus k ↥E : ℤ) - 2) +
        Divisor.degree (Divisor.tameDifferent k F hFE) := by
    have := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE hF hexE hex).mpr htame
    rwa [geometricDegree_eq_finrank] at this
  have hbranch : (Divisor.degree (Divisor.tameDifferent k F hFE) : ℚ) =
      Module.finrank ↥E F * ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn F : ℚ)) * P.degree := by
    refine Divisor.degree_tameDifferent_eq_finrank_mul_sum hFE hF s fun P' hP' ↦ ?_
    refine hfinite.mem_toFinset.mpr ?_
    rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
  set e : Multiset ℕ := s.val.bind fun P ↦ Multiset.replicate P.degree (P.ramificationIdxIn F)
    with he
  have hsum : (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum =
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn F : ℚ)) * P.degree := by
    rw [he, Multiset.map_bind, Multiset.sum_bind, Finset.sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun P _ ↦ ?_)
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, mul_comm]
  refine ⟨genus k ↥E, e, rfl, ?_, ?_⟩
  · intro n hn
    rw [he, Multiset.mem_bind] at hn
    obtain ⟨P, hPs, hnP⟩ := hn
    have hn' := Multiset.eq_of_mem_replicate hnP
    subst hn'
    have hP1 : 1 < P.ramificationIdxIn F := by
      have := hfinite.mem_toFinset.mp hPs
      simpa using this
    obtain ⟨P', hP'⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k) hFE hF P
    rw [Place.ramificationIdxIn_eq_ramificationIdx hP'] at hP1 ⊢
    have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
      (k := k) (F := ↥E) P'
    have hstab := Place.ncard_mul_card_stabilizer_eq_finrank (k := k) (F := ↥E) P'
    refine ⟨hP1, ⟨{Q : Place k F | Q.restrict k ↥E = P'.restrict k ↥E}.ncard *
      Place.relativeDegree k ↥E P', ?_⟩, P', ⟨Place.relativeDegree k ↥E P', ?_⟩⟩
    · rw [← hcard, ← hfund]
      ring
    · have hpos : 0 < Module.finrank ↥E F := by
        rw [hcard]; exact Nat.card_pos
      have hne : {Q : Place k F | Q.restrict k ↥E = P'.restrict k ↥E}.ncard ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hfund; omega
      rw [← hstab] at hfund
      exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) hfund).symm
  · have hcastQ := congrArg (fun n : ℤ ↦ (n : ℚ)) hhur
    push_cast at hcastQ
    rw [hbranch] at hcastQ
    rw [hsum, ← hcard]
    linarith [hcastQ]

end TauCeti

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface

/-- Clearing denominators in the branch data of a group of order `192`. -/
theorem mul_sum_branch_eq (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ 192) :
    (192 : ℚ) * (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum =
      192 * (Multiset.card e : ℚ) - ((e.map fun n : ℕ ↦ 192 / n).sum : ℕ) := by
  induction e using Multiset.induction_on with
  | empty => simp
  | cons a e ih =>
    have ha := he a (Multiset.mem_cons_self a e)
    have ih' := ih fun n hn ↦ he n (Multiset.mem_cons_of_mem hn)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    have ha0 : (a : ℚ) ≠ 0 := by have := ha.1; positivity
    rw [Nat.cast_div ha.2 ha0]
    rw [mul_add, ih']
    field_simp
    push_cast
    ring

/-- The divisors of `192` that are at most `96`. -/
def smallDivisors : Finset ℕ := {1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96}

theorem mem_smallDivisors {q : ℕ} (h : q ∣ 192) (h96 : q ≤ 96) : q ∈ smallDivisors := by
  interval_cases q <;> first | decide | (exfalso; omega)

theorem smallDivisors_three :
    ∀ a ∈ smallDivisors, ∀ b ∈ smallDivisors, ∀ c ∈ smallDivisors, a + b + c ≠ 186 := by
  decide

theorem smallDivisors_le {q : ℕ} (h : q ∈ smallDivisors) : q = 96 ∨ q ≤ 64 := by
  simp only [smallDivisors, Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-- **The integer form of Riemann–Hurwitz for `|G| = 192`, `g = 4` has no solution.** -/
theorem no_branch_data_192 (γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ 192)
    (h : (192 : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6) :
    False := by
  have hsum := mul_sum_branch_eq e he
  set m : Multiset ℕ := e.map fun n : ℕ ↦ 192 / n with hm
  have hmem : ∀ q ∈ m, q ∈ smallDivisors ∧ 1 ≤ q := by
    intro q hq
    rw [hm, Multiset.mem_map] at hq
    obtain ⟨n, hn, rfl⟩ := hq
    obtain ⟨hn2, hnd⟩ := he n hn
    refine ⟨mem_smallDivisors (Nat.div_dvd_of_dvd hnd) ?_, ?_⟩
    · exact Nat.div_le_of_le_mul (by omega)
    · exact (Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by norm_num) hnd)
  have hcardm : Multiset.card m = Multiset.card e := by rw [hm, Multiset.card_map]
  -- the equation over `ℕ`
  have hnat : 384 * γ + 192 * Multiset.card m = 390 + m.sum := by
    have h' : (384 : ℚ) * γ + 192 * (Multiset.card e : ℚ) = 390 + (m.sum : ℚ) := by
      linarith
    rw [hcardm]
    exact_mod_cast h'
  have hle : m.sum ≤ Multiset.card m * 96 := by
    have := Multiset.sum_le_card_nsmul m 96 fun q hq ↦ by
      have := smallDivisors_le (hmem q hq).1; omega
    simpa [smul_eq_mul] using this
  have hge : Multiset.card m * 1 ≤ m.sum := by
    have := Multiset.card_nsmul_le_sum (s := m) (a := 1) fun q hq ↦ (hmem q hq).2
    simpa [smul_eq_mul] using this
  clear_value m
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hmem' : ∀ q ∈ l, q ∈ smallDivisors ∧ 1 ≤ q := fun q hq ↦ hmem q hq
  change 384 * γ + 192 * l.length = 390 + l.sum at hnat
  change l.sum ≤ l.length * 96 at hle
  change l.length * 1 ≤ l.sum at hge
  have hlen : l.length = 3 ∨ l.length = 4 := by omega
  have hγ : γ = 0 := by omega
  subst hγ
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, l⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  · simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hnat
    have ha := (hmem' a (by simp)).1
    have hb := (hmem' b (by simp)).1
    have hc := (hmem' c (by simp)).1
    exact smallDivisors_three a ha b hb c hc (by omega)
  · simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hnat
    have ha := smallDivisors_le (hmem' a (by simp)).1
    have hb := smallDivisors_le (hmem' b (by simp)).1
    have hc := smallDivisors_le (hmem' c (by simp)).1
    have hd := smallDivisors_le (hmem' d (by simp)).1
    omega

/-- **`#Aut(X_Δ₃₇(37)) ≠ 192`** (Riemann–Hurwitz). -/
theorem card_coverAut_ne_192 : Nat.card (Analytic.Aut H) ≠ 192 := by
  intro h192
  let e := MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := Finite.of_injective _ e.symm.injective
  have hc : Nat.card (⊤ : Subgroup (CoverField ≃ₐ[ℂ] CoverField)) = 192 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, ← Nat.card_congr e, h192]
  obtain ⟨γ, br, -, hbr, hkey⟩ := exists_hurwitz_data (k := ℂ) (F := CoverField)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed ⊤
  rw [hc, coverField_genus] at hkey
  rw [hc] at hbr
  exact no_branch_data_192 γ br (fun n hn ↦ ⟨(hbr n hn).1, (hbr n hn).2.1⟩)
    (by push_cast at hkey; rw [hkey]; norm_num)

/-- **`#Aut(X_Δ₃₇(37)) ∈ {12, 48, 120}`.** -/
theorem card_coverAut_mem_three :
    Nat.card (Analytic.Aut H) ∈ ({12, 48, 120} : Finset ℕ) := by
  have h := card_coverAut_mem'
  have h192 := card_coverAut_ne_192
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

end Level37
end Paper60

#print axioms TauCeti.exists_hurwitz_data
#print axioms Paper60.Level37.no_branch_data_192
#print axioms Paper60.Level37.card_coverAut_ne_192
#print axioms Paper60.Level37.card_coverAut_mem_three
