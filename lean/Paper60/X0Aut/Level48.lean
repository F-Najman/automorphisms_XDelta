import Paper60.X0Aut.Level72
import Paper60.X0Aut.L48Six0

/-! # Every automorphism of the compact analytic `X₀(48)` is modular

`X₀(48)` (`Δ = ⊤`) has genus three and `48` modular automorphisms (normalizer formula with
`h = 4`).

* **Hurwitz gap**: `#Aut = 84 (g - 1) = 168` or `#Aut ≤ 48 (g - 1) = 96`.
* **Divisibility**: `48 ∣ #Aut`, so `#Aut ∈ {48, 96}`.
* **Excluding `96`.** Then the quotient has signature `(0; 2, 3, 8)` (`no_six`). The elliptic
  normalizer element `(1/√48)(12 -1; 48 0)` (`L48Six0`) induces an automorphism of order six with
  a fixed point in `ℍ`, a contradiction.

So `#Aut(X₀(48)) = 48` and every automorphism is modular (`X0_48_full_aut`). This is one of the
`X₀(N)` cases that the paper cites from Kenku–Momose. -/

namespace Paper60.X0Aut

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup NormalizerLean
open NormalizerLean.IndexComputation
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

namespace L48

theorem center_le_H : Subgroup.center SL(2, ℤ) ≤ H :=
  center_le_iff_neg_one_mem.mpr ((neg_one_mem_gammaDelta_iff 48 ⊤).mpr (Subgroup.mem_top _))

theorem H_withCenter : H.withCenter = H :=
  Subgroup.withCenter_eq_self_iff.mpr center_le_H

private theorem residues_of_mem {g : SL(2, ℤ)} (hg : g ∈ H) :
    (((g 0 0 + g 1 1 : ℤ) : ZMod 48) - ((g 1 1 : ℤ) : ZMod 48)) * ((g 1 1 : ℤ) : ZMod 48) = 1 := by
  have h1 := (mem_H_iff g).mp hg
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 48) hdetZ
  push_cast at hdet ⊢
  rw [h1, mul_zero, sub_zero] at hdet
  rw [add_sub_cancel_right]
  exact hdet

theorem ellipticTwo :
    Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} = 0 := by
  apply H.card_orderTwoElliptic_map_eq_zero
  intro γ h
  have h2 := residues_of_mem h
  rw [Paper60.L48.trace_conj] at h2
  have hS : (ModularGroup.S 0 0 + ModularGroup.S 1 1 : ℤ) = 0 := by
    simp [ModularGroup.coe_S]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d : ZMod 48, (0 - d) * d = 1 → False := by decide +kernel
  exact check _ h2

theorem ellipticThree :
    Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} = 0 := by
  apply H.card_orderThreeElliptic_map_eq_zero
  intro γ h
  have h2 := residues_of_mem h
  rw [Paper60.L48.trace_conj] at h2
  have hS : ((ModularGroup.T⁻¹ * ModularGroup.S) 0 0 +
      (ModularGroup.T⁻¹ * ModularGroup.S) 1 1 : ℤ) = -1 := by
    simp only [coe_mul, ModularGroup.coe_T_inv, ModularGroup.coe_S]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d : ZMod 48, (-1 - d) * d = 1 → False := by decide +kernel
  exact check _ h2

/-- **`X₀(48)` has genus three.** -/
theorem genus_H : Analytic.genus H = 3 := by
  have heq := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [ellipticTwo, ellipticThree, H_withCenter] at heq
  change 12 * Analytic.genus H + 3 * 0 + 4 * 0 +
    6 * Nat.card (H.map sl2zToPSL2R).CuspOrbit = 12 + H.index at heq
  have hcusp : Nat.card (H.map sl2zToPSL2R).CuspOrbit = 12 := by
    rw [H, gammaDelta_top]
    exact Paper60.L48.gamma0_cusps
  have hidx : H.index = 96 := by
    rw [H, gammaDelta_top]
    exact Paper60.L48.gamma0_index
  rw [hcusp, hidx] at heq
  generalize Analytic.genus H = g at heq ⊢
  omega

/-- **`X₀(48)` has `48` modular automorphisms.** -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 48 :=
  card_modular_top 48 (by norm_num) 4 48 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

/-! ### The classification -/

abbrev X := Analytic.Curve H

noncomputable instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

abbrev KX := MeromorphicFunction X

theorem k_genus : TauCeti.genus ℂ KX = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans genus_H)

instance finiteFieldAut : Finite (KX ≃ₐ[ℂ] KX) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X) (Y := X)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (KX ≃ₐ[ℂ] KX) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X) (Y := X))

theorem dvd_card_aut : 48 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

/-! ### Branch data of a group of order `96` in genus `3` -/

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

/-- **Branch data for `|G| = 96`, `g = 3`**: no branch index is divisible by `6`. -/
theorem no_six (γ : ℕ) (e : Multiset ℕ) (he : ∀ n ∈ e, 2 ≤ n ∧ n ∣ 96)
    (h : (96 : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) = 4) :
    ∀ n ∈ e, ¬ 6 ∣ n := by
  have hnat := L36.nat_branch_eq 96 4 γ e he (by exact_mod_cast h)
  have hle := L36.sum_div_le 96 e fun n hn ↦ (he n hn).1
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
    have key := T96_three a (mem_T96 ha.1 ha.2) b (mem_T96 hb.1 hb.2) c
      (mem_T96 hc.1 hc.2) (by omega)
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

/-- **`X₀(48)` does not have `96` automorphisms.** -/
theorem card_aut_ne_96 : Nat.card (Analytic.Aut H) ≠ 96 := by
  intro h96
  obtain ⟨γ, e, he, hmem, hkey⟩ := PlaceStab.exists_branch_data (X := X) ⊤
  have hc : Nat.card (⊤ : Subgroup (KX ≃ₐ[ℂ] KX)) = 96 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, ← card_aut_eq_card_fieldAut, h96]
  rw [hc] at he hkey
  rw [k_genus] at hkey
  have hno := no_six γ e he (by push_cast at hkey; linarith)
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed eAut x1 eAut_x1
  rw [orderOf_eAut] at hd
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (KX ≃ₐ[ℂ] KX))) (place x1) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have h6 := Nat.le_of_dvd hpos hd
  exact hno _ (hmem _ (lt_of_lt_of_le (by norm_num : 1 < 6) h6)) hd

/-- **`#Aut(X₀(48)) = 48`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 48 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := KX)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k_genus] at hgap
  have hge : 48 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have hne := card_aut_ne_96
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end L48

/-- **`X₀(48)` has genus three and exactly `48` automorphisms, all of them modular.** -/
theorem X0_48_full_aut :
    Analytic.genus (gammaDelta 48 ⊤) = 3 ∧ Nat.card (Analytic.Aut (gammaDelta 48 ⊤)) = 48 ∧
      ∀ u : Analytic.Aut (gammaDelta 48 ⊤), Analytic.IsModular u := by
  refine ⟨L48.genus_H, L48.card_aut, fun u ↦ ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut L48.H // Analytic.IsModular u} <
      Nat.card (Analytic.Aut L48.H) := Finite.card_subtype_lt hu
  rw [L48.modular_card, L48.card_aut] at hlt
  omega

end Paper60.X0Aut

#print axioms Paper60.X0Aut.L48.genus_H
#print axioms Paper60.X0Aut.L48.modular_card
#print axioms Paper60.X0Aut.X0_48_full_aut
