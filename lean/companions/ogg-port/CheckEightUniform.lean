import CheckEightTrivial
import CheckDeltaAdjustedLevels
import CheckDeltaUniquePair

/-! # Further uniform CM inequalities for Section 8

At the levels below the corrected score can meet the genus threshold.
The trivial character supplies a strict saving. In some cases this
saving absorbs one or two positive contributions of a prescribed type.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec FullScanWork
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup
open scoped Classical

variable {N : ℕ} [NeZero N] {fs : List (ℕ × ℕ)}

/-- The negative sum itself implies the genus hypothesis for the covering bound. -/
theorem cm_of_negative_weight (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (h : ∑ χ : deltaCharacters Δ, cmWeight χ.val < 0) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  have hgen : threshold12 N = 12 * ((Analytic.genus (Gamma0 N) : ℤ) - 1) := by
    have := Genus69.twelve_genus N
    omega
  have hg : 1 ≤ Analytic.genus (Gamma0 N) := by
    by_contra hn
    refine (not_le_of_gt h) (Finset.sum_nonneg fun χ _ => ?_)
    rw [cmWeight, hgen]
    omega
  have hcard : Fintype.card (deltaCharacters Δ) = Δ.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index]
    exact CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ Δ
  have he := Int.ofNat_le.mpr (genus_gammaDelta_ge_index N Δ hs hg)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hg, Nat.cast_one] at he
  simp only [cmWeight, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard, ← Nat.cast_sum] at h
  rw [hgen, ← dimension_sum Δ] at h
  zify
  linarith only [h, he]

private theorem sum_pair_neg {ι : Type} [Fintype ι] (f : ι → ℤ) (i : ι) (k : ℤ)
    (hk : 0 ≤ k) (hi : f i < -(2*k)) (hb : ∀ j, f j ≤ k)
    (hu : ∀ a b c, 0 < f a → 0 < f b → 0 < f c → a = b ∨ a = c ∨ b = c) :
    ∑ j, f j < 0 := by
  by_cases h : ∃ a, 0 < f a
  · obtain ⟨a, ha⟩ := h
    have hia : i ≠ a := by rintro rfl; omega
    let g (j : ι) := if j = a then 0 else f j + if j = i then f a else 0
    have gi : g i = f i + f a := by simp [g, hia]
    have gp (j : ι) (hj : 0 < g j) : a ≠ j ∧ 0 < f j := by
      have := hb a
      unfold g at hj
      split_ifs at hj with h₁ h₂
      · omega
      · subst j; omega
      · exact ⟨Ne.symm h₁, by omega⟩
    have heq : ∑ j, f j = ∑ j, g j := by
      rw [← Finset.add_sum_erase _ g (Finset.mem_univ a), show g a = 0 by simp [g], zero_add,
        ← Finset.add_sum_erase _ f (Finset.mem_univ a)]
      have he : ∑ j ∈ Finset.univ.erase a, g j =
          ∑ j ∈ Finset.univ.erase a, (f j + if j = i then f a else 0) := by
        exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
      rw [he, Finset.sum_add_distrib, add_comm]
      simp [hia]
    rw [heq]
    have := hb a
    refine sum_single_neg g i (by omega) ?_ ?_
    · intro j
      have := hb j
      by_cases hj : 0 < g j
      · have : j ≠ i := by rintro rfl; omega
        rw [show g j = f j by simp [g, (gp j hj).1.symm, this]]
        omega
      · omega
    · intro j l hj hl
      exact ((hu a j l ha (gp j hj).2 (gp l hl).2).resolve_left (gp j hj).1).resolve_left
        (gp l hl).1
  · push Not at h
    exact Finset.sum_neg' (fun j _ => h j) ⟨i, Finset.mem_univ _, by omega⟩

#print axioms cm_of_negative_weight

private def pairCap (bad : List ℕ) (k : ℤ) (cs : List ℕ) : ℤ :=
  if cs.all (· == 0) then -(2*k) - 1 else if cs = bad then k else 0

private theorem cm_pair (c : ℕ → ℕ) (k : ℤ) (hk : 0 ≤ k)
    (hc : unitCheck N fs (pairCap (fs.map fun pe => c pe.1) k))
    (h5 : 5 ∈ N.primeFactors) (hc5 : c 5 = 2)
    (hu : ∀ pe ∈ fs, pe.1 ≠ 5 →
      c pe.1 = 0 ∨ (pe.1 = 2 ∧ c pe.1 ≤ 3) ∨ (pe.1 ≠ 2 ∧ c pe.1 = 3))
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  apply cm_of_negative_weight Δ hs
  have hf := facB_sound hc.2.1
  have he (χ : deltaCharacters Δ) : IsEvenChar χ.val :=
    (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property _ hs
  have hb (χ : deltaCharacters Δ) := cmWeight_le hc χ.val (he χ)
  have ht (χ : deltaCharacters Δ) (hχ : 0 < cmWeight χ.val) :
      ∀ p ∈ N.primeFactors, EvenCharacterTypes.code N χ.val p = c p := by
    have h := hb χ
    unfold pairCap at h
    split_ifs at h with _ hbad
    · omega
    · intro p hp
      rw [hf.primeFactors, List.mem_toFinset, List.mem_map] at hp
      obtain ⟨pe, hpe, rfl⟩ := hp
      exact List.map_inj_left.mp hbad pe hpe
    · omega
  refine sum_pair_neg (fun χ : deltaCharacters Δ => cmWeight χ.val) 1 k hk ?_ ?_ ?_
  · have h := hb 1
    change cmWeight (1 : (ZMod N)ˣ →* ℂˣ) ≤
      pairCap _ k (typesOf fs (1 : (ZMod N)ˣ →* ℂˣ)) at h
    rw [typesOf_one] at h
    simp [pairCap] at h
    change cmWeight (1 : (ZMod N)ˣ →* ℂˣ) < _
    omega
  · intro j
    apply (hb j).trans
    unfold pairCap
    split_ifs <;> omega
  · intro i j l hi hj hl
    have hx := pair_code i.val j.val l.val h5 (Or.inl rfl) (he i) (he j) (he l)
      (fun p hp => (ht i hi p hp).trans (ht j hj p hp).symm)
      (fun p hp => (ht i hi p hp).trans (ht l hl p hp).symm)
      ((ht i hi 5 h5).trans hc5) (by
        intro p hp hne
        rw [ht i hi p hp]
        rw [hf.primeFactors, List.mem_toFinset, List.mem_map] at hp
        obtain ⟨pe, hpe, rfl⟩ := hp
        exact hu pe hpe hne)
    exact hx.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)

/-- The levels failing the earlier uniform test where the new argument
proves the strict inequality simultaneously for all signed subgroups. -/
def eightUniform : List ℕ :=
  [39, 52, 55, 57, 66, 80, 84, 92, 99, 112, 117, 126, 132, 135,
   138, 141, 147, 150, 160, 162, 168, 171, 175, 180, 184, 189, 196, 200]

private def singleCode (n p : ℕ) : ℕ :=
  if p = 2 then (if n ∈ [92, 112, 180, 184] then 1 else 0)
  else if n = 135 ∧ p = 3 then 0 else 3

private def pairCode (n p : ℕ) : ℕ :=
  if p = 5 then 2 else if p = 2 then (if n = 150 then 0 else 1) else 3

open FullScanWork.Verdict69

/-- At four levels there are two choices of the conductor-five component.
Elsewhere we allow a single character the entire saving on the trivial
character less one. For the latter the trivial bound is checked separately. -/
private def checkUniform (n : ℕ) : Bool :=
  let fs := factorL n
  if n ∈ [80, 150, 175, 200] then
    let c := pairCode n
    decide (unitCheck n fs (pairCap (fs.map fun pe => c pe.1) 24) ∧
      5 ∈ n.primeFactors ∧ c 5 = 2 ∧
      ∀ pe ∈ fs, pe.1 ≠ 5 →
        c pe.1 = 0 ∨ (pe.1 = 2 ∧ c pe.1 ≤ 3) ∨ (pe.1 ≠ 2 ∧ c pe.1 = 3))
  else
    let c := singleCode n
    let b := (eightTrivial.lookup n).getD 0
    let k := thrF n fs - 24 * b - 1
    decide ((n, b) ∈ eightTrivial ∧ 0 ≤ k ∧
      unitCheck n fs (fun cs => if cs = fs.map (fun _ => 0) then 0
        else singleCap (fs.map fun pe => c pe.1) k cs) ∧
      ∀ pe ∈ fs, c pe.1 = 0 ∨ (pe.1 = 2 ∧ c pe.1 ≤ 3) ∨ (pe.1 ≠ 2 ∧ c pe.1 = 3))

set_option maxRecDepth 10000 in
private theorem uniform_verified : eightUniform.all checkUniform = true := by decide +kernel

theorem cm_eightUniform (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hm : N ∈ eightUniform) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  have hv := List.all_eq_true.mp uniform_verified N hm
  simp only [checkUniform] at hv
  split at hv
  · obtain ⟨hc, h5, hc5, hu⟩ := of_decide_eq_true hv
    exact cm_pair (pairCode N) 24 (by decide) hc h5 hc5 hu Δ hs
  obtain ⟨hb, hk, hc, hu⟩ := of_decide_eq_true hv
  have hf := facB_sound hc.2.1
  apply cm_of_negative_weight Δ hs
  refine sum_neg_of_singleCap (singleCode N) _ hk hf hu Δ cmWeight ?_
  intro χ
  have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  have ht := cmWeight_le hc χ.val (he _ hs)
  split at ht
  · rename_i h
    rw [h, eq_one_of_types_zero hf χ.val h, cmWeight, thr_eq hf]
    have := cm_eightTrivial hb
    simp [singleCap]
    omega
  · exact ht

#print axioms cm_eightUniform

end Paper60.OggPort.Scan
