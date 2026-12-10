import Paper60.AutomorphismLiftingWork.L48Genus
import Paper60.AutomorphismLiftingWork.L48Six
import Paper60.AutomorphismLiftingWork.Level36
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismLiftingWork.HurwitzGap
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 24 (zero based): `X_Δ(48)`, `Δ = ⟨-1, 37, 47⟩`, genus five, exactly `96`
automorphisms, all modular

* **Genus** (`L48Genus`): `g = 5` (index `192`, no elliptic points, `24` cusps).
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 336` or `#Aut ≤ 48 (g - 1) = 192`.
* **Divisibility**: the `96` modular automorphisms (`table1_modularAutomorphisms 24`) form a
  subgroup, so `96 ∣ #Aut`.  Since `96 ∤ 336`, `#Aut ∈ {96, 192}`.
* **Excluding `192`.** If `#Aut = 192`, Riemann–Hurwitz for `X → X/Aut`,
  `192 (2γ - 2 + ∑ (1 - 1/eᵢ)) = 8`, forces `γ = 0` and `{eᵢ} = {2, 3, 8}` (`no_six`: in any
  case no `eᵢ` is divisible by `6`).  Every place with nontrivial stabilizer has its stabilizer
  order among the `eᵢ` (`PlaceStab.exists_branch_data`).  The cusps do not help here (their
  modular stabilizers have order `h = 4`), but the modular automorphism `eAut` of `L48Six`,
  induced by the elliptic element `(1/√48)(12 -1; 48 0)` of the normalizer, has order `6` and
  fixes the image of `τ₀ = 1/8 + i√3/24`.  So `6` divides the stabilizer order of that place
  (`PlaceStab.dvd_ramificationIdx_of_fixed`), a contradiction.

So `#Aut = 96`, and the modular subgroup, of order `96`, is everything. -/

namespace Paper60.L48

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X48 := Analytic.Curve H

noncomputable instance : CompactSpace X48 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X48 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(48)`. -/
abbrev K48 := MeromorphicFunction X48

theorem k48_genus : TauCeti.genus ℂ K48 = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X48)).trans genus_H)

instance finiteFieldAut : Finite (K48 ≃ₐ[ℂ] K48) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k48_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X48) (Y := X48)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K48 ≃ₐ[ℂ] K48) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X48) (Y := X48))

/-- The `96` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 96 := by
  have h := table1_modularAutomorphisms (24 : Fin 42)
  exact h

theorem dvd_card_aut : 96 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

/-! ### Branch data of a group of order `192` in genus `5` -/

def T192 : Finset ℕ := {2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 192}

theorem mem_T192 {n : ℕ} (h2 : 2 ≤ n) (hd : n ∣ 192) : n ∈ T192 := by
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> first | decide | (exfalso; omega)

theorem T192_three : ∀ a ∈ T192, ∀ b ∈ T192, ∀ c ∈ T192, 192 / a + 192 / b + 192 / c = 184 →
    ¬ 6 ∣ a ∧ ¬ 6 ∣ b ∧ ¬ 6 ∣ c := by
  decide

theorem div192_cases {n : ℕ} (h2 : 2 ≤ n) : 192 / n = 96 ∨ 192 / n ≤ 64 := by
  rcases Nat.lt_or_ge n 3 with h | h
  · left
    have : n = 2 := by omega
    rw [this]
  · right
    exact (Nat.div_le_div_left h (by norm_num)).trans (by norm_num)

/-- **Branch data for `|G| = 192`, `g = 5`**: no branch index is divisible by `6` (in fact the
signature is `(0; 2, 3, 8)`). -/
theorem no_six (γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ 192)
    (h : (192 : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 8) :
    ∀ n ∈ e, ¬ 6 ∣ n := by
  have hnat := L36.nat_branch_eq 192 8 γ e he (by exact_mod_cast h)
  have hle := L36.sum_div_le 192 e fun n hn ↦ (he n hn).1
  obtain ⟨l, rfl⟩ := Quot.exists_rep e
  have he' : ∀ n ∈ l, 2 ≤ n ∧ n ∣ 192 := fun n hn ↦ he n hn
  change 2 * 192 * γ + 192 * l.length = 2 * 192 + 8 + (l.map fun n : ℕ ↦ 192 / n).sum at hnat
  change (l.map fun n : ℕ ↦ 192 / n).sum ≤ l.length * (192 / 2) at hle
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
    have key := T192_three a (mem_T192 ha.1 ha.2) b (mem_T192 hb.1 hb.2) c
      (mem_T192 hc.1 hc.2) (by omega)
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
    have := div192_cases ha.1
    have := div192_cases hb.1
    have := div192_cases hc.1
    have := div192_cases hd.1
    omega

/-! ### Excluding `#Aut = 192` -/

/-- **`X_Δ(48)` does not have `192` automorphisms.** -/
theorem card_aut_ne_192 : Nat.card (Analytic.Aut H) ≠ 192 := by
  intro h192
  obtain ⟨γ, e, he, hmem, hkey⟩ := PlaceStab.exists_branch_data (X := X48) ⊤
  have hc : Nat.card (⊤ : Subgroup (K48 ≃ₐ[ℂ] K48)) = 192 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, ← card_aut_eq_card_fieldAut, h192]
  rw [hc] at he hkey
  rw [k48_genus] at hkey
  have hno := no_six γ e he (by push_cast at hkey; linarith)
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed eAut x1 eAut_x1
  rw [orderOf_eAut] at hd
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K48 ≃ₐ[ℂ] K48))) (place x1) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have h6 := Nat.le_of_dvd hpos hd
  exact hno _ (hmem _ (lt_of_lt_of_le (by norm_num : 1 < 6) h6)) hd

/-- **`#Aut(X_Δ(48)) = 96`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 96 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K48)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k48_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k48_genus] at hgap
  have hge : 96 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have hne := card_aut_ne_192
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end Paper60.L48

namespace Paper60

/-- **Table 1, row 24**: `X_Δ(48)` with `Δ = ⟨−1, 37, 47⟩` has genus `5` and exactly `96`
automorphisms, all of them modular. -/
theorem table1_row24_genus_full_aut :
    let r := NormalizerLean.Table1.entries (24 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 96 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 96 := L48.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 96 := L48.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L48.finiteAut
  refine ⟨L48.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60

#print axioms Paper60.L48.genus_H
#print axioms Paper60.L48.card_aut_ne_192
#print axioms Paper60.L48.card_aut
#print axioms Paper60.table1_row24_genus_full_aut
