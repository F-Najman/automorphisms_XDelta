import Paper60.AutomorphismLiftingWork.L36Genus
import Paper60.AutomorphismLiftingWork.L36Six
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismLiftingWork.HurwitzGap
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 13 (zero based): `X_Δ(36)`, `Δ = ⟨-1, 23⟩`, genus three, exactly `48`
automorphisms, all modular

* **Genus** (`L36Genus`): `g = 3` (index `144`, no elliptic points, `20` cusps).
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 168` or `#Aut ≤ 48 (g - 1) = 96`.
* **Divisibility**: the `48` modular automorphisms (`table1_modularAutomorphisms 13`) form a
  subgroup, so `48 ∣ #Aut`.  Since `48 ∤ 168`, `#Aut ∈ {48, 96}`.
* **Excluding `96`.** If `#Aut = 96`, Riemann–Hurwitz for `X → X/Aut`,
  `96 (2γ - 2 + ∑ (1 - 1/eᵢ)) = 4`, forces `γ = 0` and `{eᵢ} = {2, 3, 8}` (`no_six`: in any case
  no `eᵢ` is divisible by `6`).  Every place with nontrivial stabilizer has its stabilizer order
  among the `eᵢ` (`PlaceStab.exists_branch_data`).  But the modular automorphism `N` of `L36Six`
  has order `6` and fixes the cusp `1/2`, so `6` divides the stabilizer order of that place
  (`PlaceStab.dvd_ramificationIdx_of_fixed`), a contradiction.

So `#Aut = 48`, and the modular subgroup, of order `48`, is everything. -/

namespace Paper60.L36

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X36 := Analytic.Curve H

noncomputable instance : CompactSpace X36 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X36 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(36)`. -/
abbrev K36 := MeromorphicFunction X36

theorem k36_genus : TauCeti.genus ℂ K36 = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X36)).trans genus_H)

instance finiteFieldAut : Finite (K36 ≃ₐ[ℂ] K36) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k36_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X36) (Y := X36)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K36 ≃ₐ[ℂ] K36) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X36) (Y := X36))

/-- The `48` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 48 := by
  have h := table1_modularAutomorphisms (13 : Fin 42)
  exact h

theorem dvd_card_aut : 48 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

/-! ### Branch data of a group of order `96` in genus `3` -/

/-- Clearing denominators in branch data. -/
theorem mul_sum_branch_eq (N : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ N) :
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

theorem nat_branch_eq (N K γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ N)
    (h : (N : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = K) :
    2 * N * γ + N * Multiset.card e = 2 * N + K + (e.map fun n : ℕ ↦ N / n).sum := by
  have hs := mul_sum_branch_eq N e he
  have h' : (2 * N * γ + N * Multiset.card e : ℚ) =
      2 * N + K + ((e.map fun n : ℕ ↦ N / n).sum : ℕ) := by
    linear_combination h - hs
  exact_mod_cast h'

theorem sum_div_le (N : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n) :
    (e.map fun n : ℕ ↦ N / n).sum ≤ Multiset.card e * (N / 2) := by
  have := Multiset.sum_le_card_nsmul (e.map fun n : ℕ ↦ N / n) (N / 2) fun q hq ↦ by
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hq
    exact Nat.div_le_div_left (he n hn) (by norm_num)
  simpa [smul_eq_mul] using this

def T96 : Finset ℕ := {2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96}

theorem mem_T96 {n : ℕ} (h2 : 2 ≤ n) (hd : n ∣ 96) : n ∈ T96 := by
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> first | decide | (exfalso; omega)

theorem T96_three : ∀ a ∈ T96, ∀ b ∈ T96, ∀ c ∈ T96, 96 / a + 96 / b + 96 / c = 92 →
    ¬ 6 ∣ a ∧ ¬ 6 ∣ b ∧ ¬ 6 ∣ c := by
  decide

theorem div96_cases {n : ℕ} (h2 : 2 ≤ n) : 96 / n = 48 ∨ 96 / n ≤ 32 := by
  rcases Nat.lt_or_ge n 3 with h | h
  · left
    have : n = 2 := by omega
    rw [this]
  · right
    exact (Nat.div_le_div_left h (by norm_num)).trans (by norm_num)

/-- **Branch data for `|G| = 96`, `g = 3`**: no branch index is divisible by `6` (in fact the
signature is `(0; 2, 3, 8)`). -/
theorem no_six (γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ 96)
    (h : (96 : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 4) :
    ∀ n ∈ e, ¬ 6 ∣ n := by
  have hnat := nat_branch_eq 96 4 γ e he (by exact_mod_cast h)
  have hle := sum_div_le 96 e fun n hn ↦ (he n hn).1
  obtain ⟨l, rfl⟩ := Quot.exists_rep e
  have he' : ∀ n ∈ l, 2 ≤ n ∧ n ∣ 96 := fun n hn ↦ he n hn
  change 2 * 96 * γ + 96 * l.length = 2 * 96 + 4 + (l.map fun n : ℕ ↦ 96 / n).sum at hnat
  change (l.map fun n : ℕ ↦ 96 / n).sum ≤ l.length * (96 / 2) at hle
  have hγ : γ = 0 := by omega
  subst hγ
  have hlen : l.length = 3 ∨ l.length = 4 := by omega
  intro n hn
  change n ∈ l at hn
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, l⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  · simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hnat
    have ha := he' a (by simp)
    have hb := he' b (by simp)
    have hc := he' c (by simp)
    have key := T96_three a (mem_T96 ha.1 ha.2) b (mem_T96 hb.1 hb.2) c (mem_T96 hc.1 hc.2)
      (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact key.1
    · exact key.2.1
    · exact key.2.2
  · exfalso
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hnat
    have ha := he' a (by simp)
    have hb := he' b (by simp)
    have hc := he' c (by simp)
    have hd := he' d (by simp)
    have := div96_cases ha.1
    have := div96_cases hb.1
    have := div96_cases hc.1
    have := div96_cases hd.1
    omega

/-! ### Excluding `#Aut = 96` -/

/-- **`X_Δ(36)` does not have `96` automorphisms.** -/
theorem card_aut_ne_96 : Nat.card (Analytic.Aut H) ≠ 96 := by
  intro h96
  obtain ⟨γ, e, he, hmem, hkey⟩ := PlaceStab.exists_branch_data (X := X36) ⊤
  have hc : Nat.card (⊤ : Subgroup (K36 ≃ₐ[ℂ] K36)) = 96 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, ← card_aut_eq_card_fieldAut, h96]
  rw [hc] at he hkey
  rw [k36_genus] at hkey
  have hno := no_six γ e he (by push_cast at hkey; linarith)
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed tAut x0 tAut_x0
  rw [orderOf_tAut] at hd
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K36 ≃ₐ[ℂ] K36))) (place x0) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have h6 := Nat.le_of_dvd hpos hd
  exact hno _ (hmem _ (lt_of_lt_of_le (by norm_num : 1 < 6) h6)) hd

/-- **`#Aut(X_Δ(36)) = 48`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 48 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K36)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k36_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k36_genus] at hgap
  have hge : 48 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have hne := card_aut_ne_96
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end Paper60.L36

namespace Paper60

/-- **Table 1, row 13**: `X_Δ(36)` with `Δ = ⟨−1, 23⟩` has genus `3` and exactly `48`
automorphisms, all of them modular. -/
theorem table1_row13_genus_full_aut :
    let r := NormalizerLean.Table1.entries (13 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 3 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 48 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 48 := L36.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 48 := L36.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L36.finiteAut
  refine ⟨L36.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60

#print axioms Paper60.L36.genus_H
#print axioms Paper60.L36.card_aut_ne_96
#print axioms Paper60.L36.card_aut
#print axioms Paper60.table1_row13_genus_full_aut
