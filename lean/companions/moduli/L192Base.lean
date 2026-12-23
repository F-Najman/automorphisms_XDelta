import L192BaseSix
import L82Level192
import Paper60.NearHurwitzWork.Exclude
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! On X₀(192) the normalizer gives 192 automorphisms. The Hurwitz gap leaves
384, 576, 768 and 960 as possible larger orders. The only possible branch
indices for those orders are 2, 3, 8 and 16. The fixed point of the
automorphism of order six excludes all four orders. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Paper60.X0Aut
open Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup NormalizerLean
open NormalizerLean.IndexComputation
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

namespace L192

theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 192 :=
  card_modular_top 192 (by norm_num) 8 192 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

abbrev X := Analytic.Curve H

noncomputable instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

abbrev KX := MeromorphicFunction X

theorem k_genus : TauCeti.genus ℂ KX = 21 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans Lemma82.genus_X0_192)

instance finiteFieldAut : Finite (KX ≃ₐ[ℂ] KX) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X) (Y := X)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (KX ≃ₐ[ℂ] KX) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X) (Y := X))

theorem dvd_card_aut : 192 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

def orders : List ℕ := [384, 576, 768, 960]
def possible : List ℕ := [2, 3, 8, 16]
def indices (n : ℕ) : List ℕ :=
  (List.range (n+1)).filter fun x => decide (2 ≤ x ∧ x ∣ n)

theorem mem_indices {n : ℕ} (hn : 0 < n) (x : ℕ) (hx : 2 ≤ x) (hd : x ∣ n) :
    x ∈ indices n := by
  rw [indices, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hx, hd⟩

theorem signatures : ∀ n ∈ orders, ∀ a ∈ indices n, ∀ b ∈ indices n, ∀ c ∈ indices n,
    n / a + n / b + n / c + 40 = n →
    a ∈ possible ∧ b ∈ possible ∧ c ∈ possible := by decide +kernel

theorem exclude {n : ℕ} (hn : n ∈ orders) : Nat.card (Analytic.Aut H) ≠ n := by
  rw [card_aut_eq_card_fieldAut]
  obtain ⟨he,hk⟩ := (by decide : ∀ m ∈ orders, 2 ∣ m ∧ 6 * 40 < m) n hn
  exact NearHurwitzWork.card_ne_of_fixed (X := X) possible (indices n) (mem_indices (by omega))
    (signatures n hn) he (by decide) hk (by rw [k_genus]; norm_num)
    eAut x1 eAut_x1 (by rw [orderOf_eAut]; decide) (by rw [orderOf_eAut]; decide)

theorem card_aut : Nat.card (Analytic.Aut H) = 192 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := KX)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k_genus] at hgap
  have hge : 192 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  obtain ⟨m, hm⟩ := dvd_card_aut
  by_contra h
  have hn : Nat.card (Analytic.Aut H) ∈ orders := by
    simp only [orders, List.mem_cons, List.not_mem_nil, or_false]
    omega
  exact exclude hn rfl

end L192

theorem X0_192_full_aut :
    Analytic.genus (gammaDelta 192 ⊤) = 21 ∧ Nat.card (Analytic.Aut (gammaDelta 192 ⊤)) = 192 ∧
      ∀ u : Analytic.Aut (gammaDelta 192 ⊤), Analytic.IsModular u := by
  refine ⟨Lemma82.genus_X0_192, L192.card_aut, fun u ↦ ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut L192.H // Analytic.IsModular u} <
      Nat.card (Analytic.Aut L192.H) := Finite.card_subtype_lt hu
  rw [L192.modular_card, L192.card_aut] at hlt
  omega

#print axioms L192.modular_card
#print axioms L192.signatures
#print axioms X0_192_full_aut
end Paper60.X0Aut
