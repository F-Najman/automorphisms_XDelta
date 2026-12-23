import Paper60.FullLevel.Examples
import Paper60.NearHurwitzWork.Level75

/-! Full automorphism orders in Table 2. The normalizer counts in the
vendor library give full orders once every automorphism is modular. -/

namespace Paper60.FullLevel.TableTwo
open NormalizerLean.Table2

private theorem eq_square {M : ℕ} (a : (ZMod (M^2))ˣ)
    (ha : (ZMod.castHom (dvd_pow_self M two_ne_zero) (ZMod M) (a : ZMod (M^2)) = 1 ∨
           ZMod.castHom (dvd_pow_self M two_ne_zero) (ZMod M) (a : ZMod (M^2)) = -1))
    (h : ∀ x : ZMod (M^2),
      ZMod.castHom (dvd_pow_self M two_ne_zero) (ZMod M) x = 1 ∨
      ZMod.castHom (dvd_pow_self M two_ne_zero) (ZMod M) x = -1 →
      ∃ j : Fin M, (a : ZMod (M^2)) ^ j.val = x ∨ -((a : ZMod (M^2)) ^ j.val) = x) :
    delta a 1 = squareDelta M := by
  have hn : (-1 : (ZMod (M^2))ˣ) ∈ squareDelta M :=
    NormalizerLean.mem_deltaPm.mpr (Or.inr (by simp))
  rw [delta, Subgroup.zpowers_one_eq_bot, sup_bot_eq]
  refine le_antisymm (sup_le (Subgroup.zpowers_le.mpr hn)
    (Subgroup.zpowers_le.mpr (NormalizerLean.mem_deltaPm.mpr ha))) ?_
  intro u hu
  obtain ⟨j, hj⟩ := h u (NormalizerLean.mem_deltaPm.mp hu)
  have hpow : a ^ j.val ∈ Subgroup.zpowers (-1) ⊔ Subgroup.zpowers a :=
    (show Subgroup.zpowers a ≤ Subgroup.zpowers (-1) ⊔ Subgroup.zpowers a from le_sup_right)
      (Subgroup.npow_mem_zpowers _ _)
  rcases hj with hj | hj
  · have he : a ^ j.val = u := Units.ext (by rw [Units.val_pow_eq_pow_val, hj])
    exact he ▸ hpow
  · have he : (-1) * a ^ j.val = u := Units.ext (by simpa using hj)
    rw [← he]
    exact Subgroup.mul_mem _ ((show Subgroup.zpowers (-1) ≤
      Subgroup.zpowers (-1) ⊔ Subgroup.zpowers a from le_sup_left)
        (Subgroup.mem_zpowers _)) hpow

private def Classified (N : ℕ) [NeZero N] (D : Subgroup (ZMod N)ˣ) : Prop :=
  2 ≤ Analytic.genus (gammaDelta N D) ∧ ∀ u : Analytic.Aut (gammaDelta N D), Analytic.IsModular u

private theorem of_square (M : ℕ) [NeZero M] (hM : 7 ≤ M) :
    Classified (M^2) (squareDelta M) :=
  ⟨square_genus_ge_two M hM, square_all_modular M hM⟩

private theorem of_generator (M : ℕ) [NeZero M] (hM : 7 ≤ M)
    (a : (ZMod (M^2))ˣ) (b : (ZMod (M^2))ˣ) (hb : b = 1)
    (h : delta a 1 = squareDelta M) :
    Classified (M^2) (delta a b) := by
  rw [hb, h]
  exact of_square M hM

/-- Zero-based indices with a full count from the six principal models
or the independent classifications at levels 50 and 75. -/
def provedRows : Finset (Fin 28) := {0, 1, 3, 4, 6, 8, 16, 21}

theorem card_provedRows : provedRows.card = 8 := by decide

set_option maxHeartbeats 1100000 in
private theorem classified (i : Fin 28) (hi : i ∈ provedRows) :
    let r := entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Classified r.level r.subgroup := by
  simp only [provedRows, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Classified 49 (entries 0).subgroup
    rw [← table2_delta49, delta49]
    exact of_square 7 (by decide)
  · change Classified 50 (entries 1).subgroup
    rw [← table2_delta50]
    exact ⟨by change 2 ≤ Analytic.genus L50.H; rw [L50.genus_H]; decide,
      table1_row26_genus_full_aut.2.2⟩
  · let D : Subgroup (ZMod 75)ˣ := (entries 3).subgroup
    let u := ZMod.unitOfCoprime 1 (by decide : Nat.Coprime 1 75)
    have hu : u = 1 := by decide +revert
    have h : NearHurwitzWork.L75.D75 = D := by
      change D ⊔ Subgroup.zpowers u = D
      rw [hu, Subgroup.zpowers_one_eq_bot, sup_bot_eq]
    change Classified 75 D
    rw [← h]
    exact ⟨by change 2 ≤ Analytic.genus NearHurwitzWork.L75.H
              rw [NearHurwitzWork.L75.genus_H]; decide,
      NearHurwitzWork.table1_row36_genus_full_aut.2.2⟩
  · refine of_generator 9 (by decide) (ZMod.unitOfCoprime 8 (by decide))
      (ZMod.unitOfCoprime 1 (by decide)) (by decide) ?_
    apply eq_square <;> decide +kernel
  · refine of_generator 10 (by decide) (ZMod.unitOfCoprime 9 (by decide))
      (ZMod.unitOfCoprime 1 (by decide)) (by decide) ?_
    apply eq_square <;> decide +kernel
  · refine of_generator 11 (by decide) (ZMod.unitOfCoprime 10 (by decide))
      (ZMod.unitOfCoprime 1 (by decide)) (by decide) ?_
    apply eq_square <;> decide +kernel
  · refine of_generator 13 (by decide) (ZMod.unitOfCoprime 12 (by decide))
      (ZMod.unitOfCoprime 1 (by decide)) (by decide) ?_
    apply eq_square <;> decide +kernel
  · refine of_generator 14 (by decide) (ZMod.unitOfCoprime 13 (by decide))
      (ZMod.unitOfCoprime 1 (by decide)) (by decide) ?_
    apply eq_square <;> decide +kernel

/-- For each listed subgroup the printed normalizer index is the full
analytic automorphism order, and all its automorphisms are modular. -/
theorem full_orders (i : Fin 28) (hi : i ∈ provedRows) :
    let r := entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    2 ≤ Analytic.genus (gammaDelta r.level r.subgroup) ∧
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = r.normalizerIndex ∧
    ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  intro r
  let : NeZero r.level := ⟨r.level_ne_zero⟩
  obtain ⟨hg, hall⟩ := classified i hi
  refine ⟨hg, ?_, hall⟩
  have hm : (-1 : (ZMod r.level)ˣ) ∈ r.subgroup :=
    (show Subgroup.zpowers (-1) ≤ r.subgroup from le_trans le_sup_left le_sup_left)
      (Subgroup.mem_zpowers _)
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hall),
    Analytic.card_modularAut_eq_real_normalizer_relIndex _ _ hm,
    gammaDeltaReal_eq_normalizerLean]
  exact (indices i).2.1

end Paper60.FullLevel.TableTwo
