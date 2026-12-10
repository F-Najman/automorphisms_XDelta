import Paper60.AutomorphismLiftingWork.L72Genus
import Paper60.AutomorphismLiftingWork.L72Six
import Paper60.AutomorphismLiftingWork.Level36
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismLiftingWork.HurwitzGap
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 35 (zero based): `X_Δ(72)`, `Δ = ⟨-1, 47, 37⟩`, genus nine, exactly `192`
automorphisms, all modular

* **Genus** (`L72Genus`): `g = 9` (index `288`, no elliptic points, `32` cusps).
* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 672` or `#Aut ≤ 48 (g - 1) = 384`.
* **Divisibility**: the `192` modular automorphisms (`table1_modularAutomorphisms 35`) form a
  subgroup, so `192 ∣ #Aut`.  Since `192 ∤ 672`, `#Aut ∈ {192, 384}`.
* **Excluding `384`.** If `#Aut = 384`, Riemann–Hurwitz for `X → X/Aut`,
  `384 (2γ - 2 + ∑ (1 - 1/eᵢ)) = 16`, forces `γ = 0` and `{eᵢ} = {2, 3, 8}` (`no_six`: in any
  case no `eᵢ` is divisible by `6`).  Every place with nontrivial stabilizer has its stabilizer
  order among the `eᵢ` (`PlaceStab.exists_branch_data`).  But the modular automorphism `M` of
  `L72Six` has order `6` and fixes the cusp `0`, so `6` divides the stabilizer order of that
  place (`PlaceStab.dvd_ramificationIdx_of_fixed`), a contradiction.

So `#Aut = 192`, and the modular subgroup, of order `192`, is everything. -/

namespace Paper60.L72

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

abbrev X72 := Analytic.Curve H

noncomputable instance : CompactSpace X72 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X72 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(72)`. -/
abbrev K72 := MeromorphicFunction X72

theorem k72_genus : TauCeti.genus ℂ K72 = 9 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X72)).trans genus_H)

instance finiteFieldAut : Finite (K72 ≃ₐ[ℂ] K72) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k72_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X72) (Y := X72)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K72 ≃ₐ[ℂ] K72) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X72) (Y := X72))

/-- The `192` modular automorphisms (Table 1). -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 192 := by
  have h := table1_modularAutomorphisms (35 : Fin 42)
  exact h

theorem dvd_card_aut : 192 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

/-! ### Branch data of a group of order `384` in genus `9` -/

def T384 : Finset ℕ := {2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 384}

theorem mem_T384 {n : ℕ} (h2 : 2 ≤ n) (hd : n ∣ 384) : n ∈ T384 := by
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> first | decide | (exfalso; omega)

theorem T384_three : ∀ a ∈ T384, ∀ b ∈ T384, ∀ c ∈ T384, 384 / a + 384 / b + 384 / c = 368 →
    ¬ 6 ∣ a ∧ ¬ 6 ∣ b ∧ ¬ 6 ∣ c := by
  decide

theorem div384_cases {n : ℕ} (h2 : 2 ≤ n) : 384 / n = 192 ∨ 384 / n ≤ 128 := by
  rcases Nat.lt_or_ge n 3 with h | h
  · left
    have : n = 2 := by omega
    rw [this]
  · right
    exact (Nat.div_le_div_left h (by norm_num)).trans (by norm_num)

/-- **Branch data for `|G| = 384`, `g = 9`**: no branch index is divisible by `6` (in fact the
signature is `(0; 2, 3, 8)`). -/
theorem no_six (γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ 384)
    (h : (384 : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 16) :
    ∀ n ∈ e, ¬ 6 ∣ n := by
  have hnat := L36.nat_branch_eq 384 16 γ e he (by exact_mod_cast h)
  have hle := L36.sum_div_le 384 e fun n hn ↦ (he n hn).1
  obtain ⟨l, rfl⟩ := Quot.exists_rep e
  have he' : ∀ n ∈ l, 2 ≤ n ∧ n ∣ 384 := fun n hn ↦ he n hn
  change 2 * 384 * γ + 384 * l.length = 2 * 384 + 16 + (l.map fun n : ℕ ↦ 384 / n).sum at hnat
  change (l.map fun n : ℕ ↦ 384 / n).sum ≤ l.length * (384 / 2) at hle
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
    have key := T384_three a (mem_T384 ha.1 ha.2) b (mem_T384 hb.1 hb.2) c
      (mem_T384 hc.1 hc.2) (by omega)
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
    have := div384_cases ha.1
    have := div384_cases hb.1
    have := div384_cases hc.1
    have := div384_cases hd.1
    omega

/-! ### Excluding `#Aut = 384` -/

/-- **`X_Δ(72)` does not have `384` automorphisms.** -/
theorem card_aut_ne_384 : Nat.card (Analytic.Aut H) ≠ 384 := by
  intro h384
  obtain ⟨γ, e, he, hmem, hkey⟩ := PlaceStab.exists_branch_data (X := X72) ⊤
  have hc : Nat.card (⊤ : Subgroup (K72 ≃ₐ[ℂ] K72)) = 384 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, ← card_aut_eq_card_fieldAut, h384]
  rw [hc] at he hkey
  rw [k72_genus] at hkey
  have hno := no_six γ e he (by push_cast at hkey; linarith)
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed tAut x0 tAut_x0
  rw [orderOf_tAut] at hd
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K72 ≃ₐ[ℂ] K72))) (place x0) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have h6 := Nat.le_of_dvd hpos hd
  exact hno _ (hmem _ (lt_of_lt_of_le (by norm_num : 1 < 6) h6)) hd

/-- **`#Aut(X_Δ(72)) = 192`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 192 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K72)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k72_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k72_genus] at hgap
  have hge : 192 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have hne := card_aut_ne_384
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end Paper60.L72

namespace Paper60

/-- **Table 1, row 35**: `X_Δ(72)` with `Δ = ⟨−1, 47, 37⟩` has genus `9` and exactly `192`
automorphisms, all of them modular. -/
theorem table1_row35_genus_full_aut :
    let r := NormalizerLean.Table1.entries (35 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 9 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 192 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 192 := L72.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 192 := L72.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L72.finiteAut
  refine ⟨L72.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60

#print axioms Paper60.L72.genus_H
#print axioms Paper60.L72.card_aut_ne_384
#print axioms Paper60.L72.card_aut
#print axioms Paper60.table1_row35_genus_full_aut
