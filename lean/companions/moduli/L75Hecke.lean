import L75Basis

/-! The 17 coefficient functionals separate points. Hence the simultaneous
eigenvalue tests on the 17 explicit forms determine the Hecke action. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Paper60.Lemma82.Chart75
open Module Paper60.NearHurwitzWork.L75
local notation "emb" => GaussianInt.toComplex

theorem dimension : finrank ℂ SX = 17 :=
  (Paper60.Criterion.finrank_SH_eq_genus D75).trans genus_H

theorem inverse (i j : Fin 17) :
    ∑ k, probe k (piece i) * emb (rightInv k j) = if i = j then (scale : ℂ) else 0 := by
  have h := congrArg GaussianInt.toComplex (inverseTest i j)
  simpa only [coordinates, map_sum, map_mul, apply_ite emb, map_natCast, map_zero] using h

theorem recover (c : Fin 17 → ℂ) (j : Fin 17) :
    ∑ k, probe k (∑ i, c i • piece i) * emb (rightInv k j) = c j * (scale : ℂ) := by
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, inverse, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem detect (c : Fin 17 → ℂ) (h : ∀ k, probe k (∑ i, c i • piece i) = 0) :
    ∀ j, c j = 0 := by
  intro j
  have hz : c j * (scale : ℂ) = 0 := by rw [← recover]; simp [h]
  exact (mul_eq_zero.mp hz).resolve_right (by norm_num [scale])

theorem independent : LinearIndependent ℂ piece := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact detect c (by intro k; rw [hc, map_zero])

theorem span : Submodule.span ℂ (Set.range piece) = ⊤ :=
  independent.span_eq_top_of_card_eq_finrank (by rw [dimension, Fintype.card_fin])

theorem express (f : SX) : ∃ c : Fin 17 → ℂ, ∑ i, c i • piece i = f :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rw [span]; exact Submodule.mem_top)

theorem T11_piece (i : Fin 17) : T11 (piece i) = (eig i : ℂ) • piece i := by
  apply sub_eq_zero.mp
  obtain ⟨c,hc⟩ := express (T11 (piece i) - (eig i : ℂ) • piece i)
  have hz : c = 0 := funext (detect c (by
    intro k
    rw [hc, map_sub, coordinates11, map_smul, smul_eq_mul, sub_self]))
  rw [← hc, hz]
  simp

open Polynomial

def pol : Module.End ℂ SX := aeval T11 ((X - 2) * (X + 4) : Polynomial ℤ)

theorem on_plus (i : Fin 17) : pol (piece i + D11 (piece i)) = 0 := by
  rw [D11_piece]
  rcases signTest i with ⟨h,h'⟩ | ⟨h,_⟩
  · rw [h, Int.cast_one, one_smul]
    suffices he : pol (piece i) = 0 by rw [map_add, he, zero_add]
    rw [pol, map_mul, map_sub, map_add, aeval_X, map_ofNat, map_ofNat, mul_apply_eq_comp,
      LinearMap.add_apply, Module.End.ofNat_apply, T11_piece]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
    rw [map_smul, LinearMap.sub_apply, T11_piece, Module.End.ofNat_apply, ← Nat.cast_smul_eq_nsmul ℂ]
    rcases h' with h' | h' <;> norm_num [h']
  · rw [h, Int.cast_neg, Int.cast_one, neg_one_smul, add_neg_cancel, map_zero]

theorem on_minus (i : Fin 17) : T11 (piece i - D11 (piece i)) = 0 := by
  rw [D11_piece]
  rcases signTest i with ⟨h,_⟩ | ⟨_,h⟩
  · rw [h, Int.cast_one, one_smul, sub_self, map_zero]
  · rw [map_sub, map_smul, T11_piece, h, Int.cast_zero, zero_smul, smul_zero, sub_zero]

theorem all_zero (T : Module.End ℂ SX) (h : ∀ i, T (piece i) = 0) (f : SX) : T f = 0 := by
  obtain ⟨c, rfl⟩ := express f
  simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]

theorem tests : CuspTests75 := by
  constructor
  · intro f hf
    have h := all_zero (pol * (1 + D11)) (fun i => by
      rw [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, on_plus]) f
    change D11 f = f at hf
    rw [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hf, map_add,
      ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  · intro f hf
    have h := all_zero (T11 * (1 - D11)) (fun i => by
      rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, on_minus]) f
    change D11 f = -f at hf
    rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hf, sub_neg_eq_add, map_add,
      ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero

#print axioms tests
end Paper60.Lemma82.Chart75
