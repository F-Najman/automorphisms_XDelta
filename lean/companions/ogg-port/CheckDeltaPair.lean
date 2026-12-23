import CheckDeltaAdjusted
import CheckDeltaUniquePair

/-! # Two characters of the same type at level 225

The only type with a possible positive contribution is (3, 2).
There are at most two such characters, and the trivial character
outweighs both. This gives the CM inequality for every signed subgroup.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec FullScanWork
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup
open scoped Classical

private theorem two_positive {ι : Type} [Fintype ι] (f : ι → ℤ) (i : ι)
    (hi : f i < -48) (hb : ∀ j, f j ≤ 24)
    (hu : ∀ j k l, 0 < f j → 0 < f k → 0 < f l → j = k ∨ j = l ∨ k = l) :
    ∑ j, f j < 0 := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
  let s := Finset.univ.erase i
  have neg (t : Finset ι) (h : ¬∃ j ∈ t, 0 < f j) : ∑ j ∈ t, f j ≤ 0 :=
    Finset.sum_nonpos fun j hj => le_of_not_gt fun hpos => h ⟨j, hj, hpos⟩
  change f i + ∑ j ∈ s, f j < 0
  by_cases he : ∃ j ∈ s, 0 < f j
  · obtain ⟨j, hj, hp⟩ := he
    rw [← Finset.add_sum_erase s f hj]
    by_cases he' : ∃ k ∈ s.erase j, 0 < f k
    · obtain ⟨k, hk, hq⟩ := he'
      rw [← Finset.add_sum_erase (s.erase j) f hk]
      have hnp : ∑ l ∈ (s.erase j).erase k, f l ≤ 0 := by
        apply neg
        rintro ⟨l, hl, hr⟩
        obtain ⟨hlk, hlj⟩ := Finset.mem_erase.mp hl
        rcases hu j k l hp hq hr with h | h | h
        · exact (Finset.mem_erase.mp hk).1 h.symm
        · exact (Finset.mem_erase.mp hlj).1 h.symm
        · exact hlk h.symm
      have := hb j
      have := hb k
      omega
    · have := neg _ he'
      have := hb j
      omega
  · have := neg _ he
    omega

private def cap225 (cs : List ℕ) : ℤ :=
  if cs = [0, 0] then -72 else if cs = [3, 2] then 24 else 0

private theorem level225 : unitCheck 225 [(3, 2), (5, 2)] cap225 := by decide +kernel

theorem cm_all_225 (Δ : Subgroup (ZMod 225)ˣ) (hs : (-1 : (ZMod 225)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 225 Δ) + 1 < Analytic.genus (gammaDelta 225 Δ) := by
  apply cm_of_weight Δ hs (by decide)
  have he (χ : deltaCharacters Δ) : IsEvenChar χ.val :=
    (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property _ hs
  have hb (χ : deltaCharacters Δ) := cmWeight_le level225 χ.val (he χ)
  have ht (χ : deltaCharacters Δ) (hχ : 0 < cmWeight χ.val) :
      EvenCharacterTypes.code 225 χ.val 3 = 3 ∧ EvenCharacterTypes.code 225 χ.val 5 = 2 := by
    have hc := hb χ
    unfold cap225 at hc
    split_ifs at hc with _ h
    · omega
    · simpa only [typesOf, List.map_cons, List.map_nil, List.cons.injEq, and_true] using h
    · omega
  refine two_positive (fun χ : deltaCharacters Δ => cmWeight χ.val) 1 ?_ ?_ ?_
  · have h := hb 1
    change cmWeight (1 : (ZMod 225)ˣ →* ℂˣ) ≤ cap225 (typesOf [(3, 2), (5, 2)] (1 : (ZMod 225)ˣ →* ℂˣ)) at h
    rw [typesOf_one] at h
    exact lt_of_le_of_lt h (by decide)
  · intro j
    apply (hb j).trans
    unfold cap225
    split_ifs <;> decide
  · intro j k l hj hk hl
    have hpf : (225 : ℕ).primeFactors = {3, 5} := by decide +kernel
    have heq (a b : deltaCharacters Δ) (ha : 0 < cmWeight a.val) (hb' : 0 < cmWeight b.val) :
        ∀ q ∈ (225 : ℕ).primeFactors,
          EvenCharacterTypes.code 225 a.val q = EvenCharacterTypes.code 225 b.val q := by
      intro q hq
      simp only [hpf, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact (ht a ha).1.trans (ht b hb').1.symm
      · exact (ht a ha).2.trans (ht b hb').2.symm
    have hx := pair_code (p := 5) j.val k.val l.val (by decide +kernel) (by decide)
      (he j) (he k) (he l) (heq j k hj hk) (heq j l hj hl) (ht j hj).2 (by
        intro q hq hne
        simp only [hpf, Finset.mem_insert, Finset.mem_singleton] at hq
        have h : q = 3 := hq.resolve_right hne
        subst q
        exact Or.inr (Or.inr ⟨by decide, (ht j hj).1⟩))
    exact hx.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)

#print axioms cm_all_225

end Paper60.OggPort.Scan
