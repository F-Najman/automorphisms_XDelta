import Paper60.Exceptional37Work.CoverHurwitz
import Paper60.Level63LiftComparison

/-! # `X_Δ₃₇(37)`: the signature of `X → X/Aut` when `#Aut ∈ {48, 120}`

* `autField : Analytic.Aut H ≃* (CoverField ≃ₐ[ℂ] CoverField)`, `u ↦ (u⁻¹)^*`.
* `eq_of_map_place_eq`: if `u^*` fixes the place of `x`, then `u` fixes `x`.
* `not_three_dvd_card_stabilizer`: no place of `CoverField` has a stabilizer of order divisible by
  three in `Aut(CoverField / F^G)`, for any `G`.  This combines Cauchy's theorem with
  `fixedPointFree_of_orderOf_eq_three`.
* `exists_branch_data`: Riemann–Hurwitz for `X → X/Aut`, with every branch index `≥ 2`, dividing
  `#Aut` and prime to `3`.
* `signature_of_card_eq_48`: if `#Aut = 48`, then `X/Aut` has genus `0` and the branch indices
  are `{2, 4, 8}`.
* `signature_of_card_eq_120`: if `#Aut = 120`, then `X/Aut` has genus `0` and the branch indices
  are `{2, 4, 5}`. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction

/-- Automorphisms of the curve are automorphisms of its function field (`u ↦ (u⁻¹)^*`). -/
noncomputable def autField : Analytic.Aut H ≃* (CoverField ≃ₐ[ℂ] CoverField) where
  toFun u := comapAlgEquiv u.symm
  invFun σ := (MeromorphicComparison.comapEquiv.symm σ).symm
  left_inv u := by
    change (MeromorphicComparison.comapEquiv.symm
      (MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve) u.symm)).symm = u
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv σ := by
    change MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)
      (MeromorphicComparison.comapEquiv.symm σ).symm.symm = σ
    rw [Diffeomorph.symm_symm, Equiv.apply_symm_apply]
  map_mul' u v := by
    ext f x
    rfl

theorem autField_symm_apply_eq_points (σ : CoverField ≃ₐ[ℂ] CoverField) (x : CoverCurve) :
    (autField.symm σ).symm x = MeromorphicComparison.points σ x := rfl

/-- **A fixed place is a fixed point.** -/
theorem eq_of_map_place_eq (u : Analytic.Aut H) (x : CoverCurve)
    (h : (place x).map (autField u) = place x) : u x = x := by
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

/-- **No place has a stabilizer of order divisible by three.** -/
theorem not_three_dvd_card_stabilizer (G : Subgroup (CoverField ≃ₐ[ℂ] CoverField)) [Finite G]
    (P : Place ℂ CoverField) :
    ¬ 3 ∣ Nat.card (MulAction.stabilizer
      (CoverField ≃ₐ[IntermediateField.fixedField G] CoverField) P) := by
  intro h3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card' 3 h3
  let ρ : (CoverField ≃ₐ[IntermediateField.fixedField G] CoverField) →*
      (CoverField ≃ₐ[ℂ] CoverField) :=
    { toFun := fun t ↦ t.restrictScalars ℂ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hρ : Function.Injective ρ := AlgEquiv.restrictScalars_injective ℂ
  set σ := ρ τ with hσdef
  have hσ : orderOf σ = 3 := by
    rw [hσdef, orderOf_injective ρ hρ, Subgroup.orderOf_coe, hτ]
  have hfix : P.map σ = P := by
    have := MulAction.mem_stabilizer_iff.mp τ.2
    rwa [Place.smul_eq_map] at this
  obtain ⟨x, rfl⟩ := place_surjective P
  set u := autField.symm σ with hu
  have hu3 : orderOf u = 3 := by
    rw [hu]
    exact (orderOf_injective autField.symm.toMonoidHom autField.symm.injective σ).trans hσ
  have hux : u x = x := by
    apply eq_of_map_place_eq
    rw [hu, MulEquiv.apply_symm_apply]
    exact hfix
  exact fixedPointFree_of_orderOf_eq_three hu3 x hux

/-- **Riemann–Hurwitz for `X → X/Aut`**: genus `γ` of the quotient, branch indices `≥ 2`,
dividing `#Aut`, prime to `3`. -/
theorem exists_branch_data :
    ∃ (γ : ℕ) (e : Multiset ℕ),
      γ = genus ℂ ↥(IntermediateField.fixedField (⊤ : Subgroup (CoverField ≃ₐ[ℂ] CoverField))) ∧
      (∀ n ∈ e, 2 ≤ n ∧ n ∣ Nat.card (Analytic.Aut H) ∧ ¬ 3 ∣ n) ∧
      (Nat.card (Analytic.Aut H) : ℚ) *
        (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6 := by
  let e := MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := Finite.of_injective _ e.symm.injective
  have hc : Nat.card (⊤ : Subgroup (CoverField ≃ₐ[ℂ] CoverField)) =
      Nat.card (Analytic.Aut H) := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, ← Nat.card_congr e]
  obtain ⟨γ, br, hγ, hbr, hkey⟩ := exists_hurwitz_data (k := ℂ) (F := CoverField)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed ⊤
  rw [hc, coverField_genus] at hkey
  refine ⟨γ, br, hγ, fun n hn ↦ ?_, by push_cast at hkey; rw [hkey]; norm_num⟩
  obtain ⟨h2, hdvd, P, hP⟩ := hbr n hn
  rw [hc] at hdvd
  exact ⟨h2, hdvd, fun h3 ↦ not_three_dvd_card_stabilizer ⊤ P (h3.trans hP)⟩

/-! ### The finite analysis -/

/-- Clearing denominators in the branch data of a group of order `N`. -/
theorem mul_sum_branch_eq' (N : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ N) :
    (N : ℚ) * (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum =
      N * (Multiset.card e : ℚ) - ((e.map fun n : ℕ ↦ N / n).sum : ℕ) := by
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

theorem nat_branch_eq (N γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ N)
    (h : (N : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6) :
    2 * N * γ + N * Multiset.card e = 2 * N + 6 + (e.map fun n : ℕ ↦ N / n).sum := by
  have hs := mul_sum_branch_eq' N e he
  have h' : (2 * N * γ + N * Multiset.card e : ℚ) =
      2 * N + 6 + ((e.map fun n : ℕ ↦ N / n).sum : ℕ) := by
    linear_combination h - hs
  exact_mod_cast h'

theorem sum_div_le (N : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n) :
    (e.map fun n : ℕ ↦ N / n).sum ≤ Multiset.card e * (N / 2) := by
  have := Multiset.sum_le_card_nsmul (e.map fun n : ℕ ↦ N / n) (N / 2) fun q hq ↦ by
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hq
    exact Nat.div_le_div_left (he n hn) (by norm_num)
  simpa [smul_eq_mul] using this

def T48 : Finset ℕ := {2, 4, 8, 16}

theorem mem_T48 {n : ℕ} (h2 : 2 ≤ n) (hd : n ∣ 48) (h3 : ¬ 3 ∣ n) : n ∈ T48 := by
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> first | decide | (exfalso; omega)

theorem T48_three : ∀ a ∈ T48, ∀ b ∈ T48, ∀ c ∈ T48, 48 / a + 48 / b + 48 / c = 42 →
    ({a, b, c} : Multiset ℕ) = {2, 4, 8} := by
  decide

def T120 : Finset ℕ := {2, 4, 5, 8, 10, 20, 40}

theorem mem_T120 {n : ℕ} (h2 : 2 ≤ n) (hd : n ∣ 120) (h3 : ¬ 3 ∣ n) : n ∈ T120 := by
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> first | decide | (exfalso; omega)

theorem T120_three : ∀ a ∈ T120, ∀ b ∈ T120, ∀ c ∈ T120, 120 / a + 120 / b + 120 / c = 114 →
    ({a, b, c} : Multiset ℕ) = {2, 4, 5} := by
  decide

theorem div_cases {N n : ℕ} (h2 : 2 ≤ n) (h3 : ¬ 3 ∣ n) : N / n = N / 2 ∨ N / n ≤ N / 4 := by
  rcases Nat.lt_or_ge n 4 with h | h
  · left
    have : n = 2 := by
      interval_cases n
      · rfl
      · exact absurd (dvd_refl 3) h3
    rw [this]
  · right
    exact Nat.div_le_div_left h (by norm_num)

/-- **Branch data for `|G| = 48`**: genus `0`, indices `{2, 4, 8}`. -/
theorem branch_data_48 (γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ 48 ∧ ¬ 3 ∣ n)
    (h : (48 : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6) :
    γ = 0 ∧ e = {2, 4, 8} := by
  have hnat := nat_branch_eq 48 γ e (fun n hn ↦ ⟨(he n hn).1, (he n hn).2.1⟩) h
  have hle := sum_div_le 48 e fun n hn ↦ (he n hn).1
  obtain ⟨l, rfl⟩ := Quot.exists_rep e
  have he' : ∀ n ∈ l, 2 ≤ n ∧ n ∣ 48 ∧ ¬ 3 ∣ n := fun n hn ↦ he n hn
  change 2 * 48 * γ + 48 * l.length = 2 * 48 + 6 + (l.map fun n : ℕ ↦ 48 / n).sum at hnat
  change (l.map fun n : ℕ ↦ 48 / n).sum ≤ l.length * (48 / 2) at hle
  have hγ : γ = 0 := by omega
  subst hγ
  refine ⟨rfl, ?_⟩
  have hlen : l.length = 3 ∨ l.length = 4 := by omega
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, l⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  · simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hnat
    have ha := he' a (by simp)
    have hb := he' b (by simp)
    have hc := he' c (by simp)
    exact T48_three a (mem_T48 ha.1 ha.2.1 ha.2.2) b (mem_T48 hb.1 hb.2.1 hb.2.2)
      c (mem_T48 hc.1 hc.2.1 hc.2.2) (by omega)
  · exfalso
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hnat
    have ha := he' a (by simp)
    have hb := he' b (by simp)
    have hc := he' c (by simp)
    have hd := he' d (by simp)
    have := div_cases (N := 48) ha.1 ha.2.2
    have := div_cases (N := 48) hb.1 hb.2.2
    have := div_cases (N := 48) hc.1 hc.2.2
    have := div_cases (N := 48) hd.1 hd.2.2
    omega

/-- **Branch data for `|G| = 120`**: genus `0`, indices `{2, 4, 5}`. -/
theorem branch_data_120 (γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ 120 ∧ ¬ 3 ∣ n)
    (h : (120 : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6) :
    γ = 0 ∧ e = {2, 4, 5} := by
  have hnat := nat_branch_eq 120 γ e (fun n hn ↦ ⟨(he n hn).1, (he n hn).2.1⟩) h
  have hle := sum_div_le 120 e fun n hn ↦ (he n hn).1
  obtain ⟨l, rfl⟩ := Quot.exists_rep e
  have he' : ∀ n ∈ l, 2 ≤ n ∧ n ∣ 120 ∧ ¬ 3 ∣ n := fun n hn ↦ he n hn
  change 2 * 120 * γ + 120 * l.length = 2 * 120 + 6 + (l.map fun n : ℕ ↦ 120 / n).sum at hnat
  change (l.map fun n : ℕ ↦ 120 / n).sum ≤ l.length * (120 / 2) at hle
  have hγ : γ = 0 := by omega
  subst hγ
  refine ⟨rfl, ?_⟩
  have hlen : l.length = 3 ∨ l.length = 4 := by omega
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, l⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  · simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hnat
    have ha := he' a (by simp)
    have hb := he' b (by simp)
    have hc := he' c (by simp)
    exact T120_three a (mem_T120 ha.1 ha.2.1 ha.2.2) b (mem_T120 hb.1 hb.2.1 hb.2.2)
      c (mem_T120 hc.1 hc.2.1 hc.2.2) (by omega)
  · exfalso
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hnat
    have ha := he' a (by simp)
    have hb := he' b (by simp)
    have hc := he' c (by simp)
    have hd := he' d (by simp)
    have := div_cases (N := 120) ha.1 ha.2.2
    have := div_cases (N := 120) hb.1 hb.2.2
    have := div_cases (N := 120) hc.1 hc.2.2
    have := div_cases (N := 120) hd.1 hd.2.2
    omega

/-- **If `#Aut(X_Δ₃₇(37)) = 48`, then `X/Aut ≅ ℙ¹` with branch indices `{2, 4, 8}`.** -/
theorem signature_of_card_eq_48 (h48 : Nat.card (Analytic.Aut H) = 48) :
    genus ℂ ↥(IntermediateField.fixedField (⊤ : Subgroup (CoverField ≃ₐ[ℂ] CoverField))) = 0 ∧
      ∃ e : Multiset ℕ, e = {2, 4, 8} ∧
        (∀ n ∈ e, 2 ≤ n ∧ n ∣ Nat.card (Analytic.Aut H) ∧ ¬ 3 ∣ n) ∧
        (Nat.card (Analytic.Aut H) : ℚ) *
          (2 * (0 : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6 := by
  obtain ⟨γ, e, hγ, he, hkey⟩ := exists_branch_data
  rw [h48] at he hkey
  obtain ⟨h0, rfl⟩ := branch_data_48 γ e he (by exact_mod_cast hkey)
  subst h0
  refine ⟨hγ.symm, _, rfl, ?_, ?_⟩
  · rw [h48]; exact he
  · rw [h48]; exact_mod_cast hkey

/-- **If `#Aut(X_Δ₃₇(37)) = 120`, then `X/Aut ≅ ℙ¹` with branch indices `{2, 4, 5}`.** -/
theorem signature_of_card_eq_120 (h120 : Nat.card (Analytic.Aut H) = 120) :
    genus ℂ ↥(IntermediateField.fixedField (⊤ : Subgroup (CoverField ≃ₐ[ℂ] CoverField))) = 0 ∧
      ∃ e : Multiset ℕ, e = {2, 4, 5} ∧
        (∀ n ∈ e, 2 ≤ n ∧ n ∣ Nat.card (Analytic.Aut H) ∧ ¬ 3 ∣ n) ∧
        (Nat.card (Analytic.Aut H) : ℚ) *
          (2 * (0 : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 6 := by
  obtain ⟨γ, e, hγ, he, hkey⟩ := exists_branch_data
  rw [h120] at he hkey
  obtain ⟨h0, rfl⟩ := branch_data_120 γ e he (by exact_mod_cast hkey)
  subst h0
  refine ⟨hγ.symm, _, rfl, ?_, ?_⟩
  · rw [h120]; exact he
  · rw [h120]; exact_mod_cast hkey

end Level37
end Paper60

#print axioms Paper60.Level37.autField
#print axioms Paper60.Level37.eq_of_map_place_eq
#print axioms Paper60.Level37.not_three_dvd_card_stabilizer
#print axioms Paper60.Level37.exists_branch_data
#print axioms Paper60.Level37.branch_data_48
#print axioms Paper60.Level37.branch_data_120
#print axioms Paper60.Level37.signature_of_card_eq_48
#print axioms Paper60.Level37.signature_of_card_eq_120
