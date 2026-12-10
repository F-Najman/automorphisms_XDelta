/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Common zeros of few polynomials, and irreducibility of nonsingular hypersurfaces

Copy of `TauCeti.RingTheory.MvPolynomial.CommonZero` (TauCeti rev `0f7badd`), which has no
`.olean` in the resolved package. Proofs are verbatim; docstrings were shortened. Do not import
together with the original.
-/

namespace MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]

omit [Field k] [Algebra k K] in
theorem exists_ne_zero_forall_aeval_eq_zero {k : Type*} [CommSemiring k] [Algebra k K]
    {s : Finset (MvPolynomial σ k)} (hs : s.card < Nat.card σ)
    (h0 : ∀ p ∈ s, constantCoeff p = 0) :
    ∃ x : σ → K, x ≠ 0 ∧ ∀ p ∈ s, aeval x p = 0 := by
  classical
  set t : Finset (MvPolynomial σ K) := s.image (map (algebraMap k K))
  have ht : t.card < Nat.card σ := (Finset.card_image_le).trans_lt hs
  have ht0 : ∀ p ∈ t, constantCoeff p = 0 := by
    simp only [t, Finset.mem_image]
    rintro _ ⟨p, hp, rfl⟩
    rw [constantCoeff_map, h0 p hp, map_zero]
  suffices ∃ x : σ → K, x ≠ 0 ∧ ∀ p ∈ t, eval x p = 0 by
    obtain ⟨x, hx, hxt⟩ := this
    refine ⟨x, hx, fun p hp ↦ ?_⟩
    rw [aeval_def, ← eval_map]
    exact hxt _ (Finset.mem_image_of_mem _ hp)
  by_contra! H
  set I := Ideal.span (t : Set (MvPolynomial σ K))
  set m := RingHom.ker (constantCoeff (σ := σ) (R := K))
  have hm : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, constantCoeff_C σ c⟩
  have hIm : I ≤ m := Ideal.span_le.mpr fun p hp ↦ ht0 p hp
  have hmI : m ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro p hp x hx
    have hx0 : x = 0 := by
      by_contra hx0
      obtain ⟨q, hq, hqx⟩ := H x hx0
      exact hqx (by simpa using hx q (Ideal.subset_span hq))
    rw [hx0, aeval_zero, RingHom.mem_ker.mp hp, map_zero]
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (hIm.trans_lt hm.ne_top.lt_top).ne
  have hpm : m = p :=
    hm.eq_of_le hp.1.1.ne_top (hmI.trans ((hp.1.1.radical_le_iff).mpr hp.1.2))
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp
  rw [← hpm, height_eq_natCard_of_isMaximal] at h1
  exact ht.not_ge (by exact_mod_cast h1)

theorem exists_ne_zero_aeval_mul_eq_zero_and_aeval_pderiv_eq_zero (hσ : 2 < Nat.card σ)
    {a b : MvPolynomial σ k} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    ∃ x : σ → K, x ≠ 0 ∧ aeval x (a * b) = 0 ∧ ∀ i, aeval x (pderiv i (a * b)) = 0 := by
  classical
  obtain ⟨x, hx, hab⟩ := exists_ne_zero_forall_aeval_eq_zero (K := K) (s := {a, b})
    (Finset.card_le_two.trans_lt hσ) (by simp [ha, hb])
  have hxa := hab a (by simp)
  have hxb := hab b (by simp)
  exact ⟨x, hx, by simp [hxa], fun i ↦ by simp [hxa, hxb]⟩

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {n d : ℕ} {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

theorem irreducible_map_dehomogenize (hn : 2 ≤ n) {G : MvPolynomial (Fin (n + 1)) k}
    (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin (n + 1) → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    (i : Fin (n + 1)) (hu : ¬IsUnit (dehomogenize i G)) :
    Irreducible ((dehomogenize i G).map (algebraMap k K)) := by
  set G' := G.map (algebraMap k K) with hG'_def
  have hG' : G'.IsHomogeneous d := hG.map _
  have hsm' (b : Fin (n + 1) → K) (hb : b ≠ 0) (hbG : eval b G' = 0) :
      ∃ l, eval b (pderiv l G') ≠ 0 := by
    obtain ⟨l, hl⟩ := hsm b hb (by rwa [hG'_def, eval_map, ← aeval_def] at hbG)
    exact ⟨l, by rwa [hG'_def, pderiv_map, eval_map, ← aeval_def]⟩
  rw [map_dehomogenize]
  refine ⟨fun h ↦ hu (isUnit_of_map_unit (map (algebraMap k K)) _ (by rwa [map_dehomogenize])),
    fun f g hfg ↦ ?_⟩
  by_contra! hfg'
  obtain ⟨hf, hg⟩ := hfg'
  have hG'0 : dehomogenize i G' ≠ 0 :=
    dehomogenize_ne_zero_of_isHomogeneous i hG' fun h0 ↦ by
      obtain ⟨l, hl⟩ := hsm' 1 one_ne_zero (by simp [h0])
      simp [h0] at hl
  have hfg0 : f * g ≠ 0 := hfg ▸ hG'0
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg0
  obtain ⟨F, hF, rfl⟩ := exists_isHomogeneous_dehomogenize_eq i le_rfl (p := f)
  obtain ⟨G₁, hG₁, rfl⟩ := exists_isHomogeneous_dehomogenize_eq i le_rfl (p := g)
  have hle : (dehomogenize i F).totalDegree + (dehomogenize i G₁).totalDegree ≤ d := by
    rw [← totalDegree_mul_of_isDomain hf0 hg0, ← hfg]
    exact (totalDegree_dehomogenize_le i G').trans hG'.totalDegree_le
  set e := d - ((dehomogenize i F).totalDegree + (dehomogenize i G₁).totalDegree)
  have hP : (X i ^ e * F * G₁).IsHomogeneous d := by
    have := ((isHomogeneous_X_pow (R := K) i e).mul hF).mul hG₁
    rwa [add_assoc, Nat.sub_add_cancel hle] at this
  have hGP : G' = X i ^ e * F * G₁ :=
    dehomogenize_injOn i d hG' hP (by
      rw [map_mul, map_mul, map_pow, dehomogenize_X, Fin.insertNth_apply_same, one_pow, one_mul,
        hG'_def, hfg])
  obtain ⟨x, hx, hx0, hxd⟩ := exists_ne_zero_aeval_mul_eq_zero_and_aeval_pderiv_eq_zero (K := K)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) (a := X i ^ e * F) (b := G₁)
    (by rw [map_mul, hF.constantCoeff_eq_zero (mt (isUnit_iff_totalDegree_eq_zero hf0).mpr hf),
      mul_zero])
    (hG₁.constantCoeff_eq_zero (mt (isUnit_iff_totalDegree_eq_zero hg0).mpr hg))
  obtain ⟨l, hl⟩ := hsm' x hx (by rw [hGP]; exact hx0)
  exact hl (by rw [hGP]; exact hxd l)

theorem irreducible_of_isHomogeneous (hn : 2 ≤ n) {G : MvPolynomial (Fin (n + 1)) k}
    (hG : G.IsHomogeneous d) (hd : d ≠ 0)
    (hsm : ∀ b : Fin (n + 1) → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0) :
    Irreducible G := by
  have hG0 : G ≠ 0 := by
    rintro rfl
    obtain ⟨l, hl⟩ := hsm 1 one_ne_zero (map_zero _)
    simp at hl
  refine ⟨fun hu ↦ hd ?_, fun a b hab ↦ ?_⟩
  · rw [← hG.totalDegree hG0]
    exact (isUnit_iff_totalDegree_eq_zero hG0).mp hu
  by_contra! hab'
  obtain ⟨ha, hb⟩ := hab'
  have hab0 : a * b ≠ 0 := hab ▸ hG0
  rw [hab] at hG
  have ha0 := (hG.of_mul_left (right_ne_zero_of_mul hab0)).constantCoeff_eq_zero
    (mt (isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul hab0)).mpr ha)
  have hb0 := (hG.of_mul_right (left_ne_zero_of_mul hab0)).constantCoeff_eq_zero
    (mt (isUnit_iff_totalDegree_eq_zero (right_ne_zero_of_mul hab0)).mpr hb)
  obtain ⟨x, hx, hx0, hxd⟩ := exists_ne_zero_aeval_mul_eq_zero_and_aeval_pderiv_eq_zero (K := K)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) ha0 hb0
  obtain ⟨l, hl⟩ := hsm x hx (hab ▸ hx0)
  exact hl (hab ▸ hxd l)

end TauCeti
