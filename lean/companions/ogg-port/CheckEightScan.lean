import CheckEightMasks
import CheckEightUniform

/-! # Counting pairs with a certified CM inequality

Use the verified list of signed subgroups at the given level. Each
successful row includes its own genus, index and character bound. Dropping the
point-count filter counts the CM inequality alone. Its later application
requires a separate trace certificate.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Kernel
open Paper60.IndependentWork.GenusEnumeration
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.EvenCharacterTypes
open SectionSeven FullScanWork FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup TauCeti
open scoped Classical
variable {N : ℕ} [NeZero N] {m : ℕ}

open Paper60.SectionEight

def passesB (cmOnly : Bool) (n : ℕ) (fs : Rows) (t : ℕ) (f : Improvement) (e : ℕ × ℕ) : Bool :=
  (cmOnly || decide (pointCountBound n (n.totient / e.2))) && genusTwoB n e.1 e.2 &&
    decide (2 * bound n fs t f (enumL n) e.1 + 1 < genusB n e.1 e.2)

def passed (cmOnly : Bool) (n : ℕ) (fs : Rows) (t : ℕ) (f : Improvement) : Rows :=
  (enumL n).filter (passesB cmOnly n fs t f)

def certified (cmOnly : Bool) (n : ℕ) (fs : Rows) (t k : ℕ) (f : Improvement) : Bool :=
  facB n fs && decide ((discGen n fs).Nodup) && decide ((n,t) ∈ eightTrivial) &&
    consistent n (enumL n) && (passed cmOnly n fs t f).length == k

variable {cmOnly : Bool} {fs : Rows} {t k : ℕ} {f : Improvement}

theorem passes_of_mem (h1 : 13 ≤ N) (h2 : N ≤ 200) (hf : Sound N fs f)
    (hc : certified cmOnly N fs t k f = true) (e : Entry (passed cmOnly N fs t f)) :
    ∃ hv : validB N e.val.1 = true, 2 ≤ Analytic.genus (gammaDelta N (maskSub e.val.1 hv)) ∧
      (cmOnly = true ∨ pointCountBound N (maskSub e.val.1 hv).index) ∧
      2 * Module.finrank ℂ (cmSubspaceDelta N (maskSub e.val.1 hv)) + 1 <
        Analytic.genus (gammaDelta N (maskSub e.val.1 hv)) := by
  have he := List.mem_filter.mp e.property
  have h := checkB_of_levelOK (levelOK_of_mem h1 h2)
  have hv := checkB_valid h he.1
  refine ⟨hv, ?_⟩
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hp := he.2
  simp only [passesB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hsz := checkB_size h he.1
  refine ⟨?_, ?_, ?_⟩
  · rw [two_le_genus_maskSub_iff, ← hsz]
    exact hp.1.2
  · rw [index_maskSub, ← hsz]
    exact hp.1.1
  · have hb := finrank_le_bound h (by omega) hc.1.1.2 (by omega) (facB_sound hc.1.1.1.1)
      hc.1.1.1.2 hf hc.1.2 ⟨e.val, he.1⟩
    have hu := hp.2
    rw [hsz, genusB_eq hv] at hu
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) 1) hu

noncomputable def certifiedCount (cmOnly : Bool) (n : ℕ) [NeZero n] :=
  Nat.card {H : Subgroup (ZMod n)ˣ // (-1 : (ZMod n)ˣ) ∈ H ∧
    (∃ _ : (gammaDelta n H).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n H)) ∧
    (cmOnly = true ∨ pointCountBound n H.index) ∧
    2 * Module.finrank ℂ (cmSubspaceDelta n H) + 1 < Analytic.genus (gammaDelta n H)}

theorem certified_le (h1 : 13 ≤ N) (h2 : N ≤ 200) (hf : Sound N fs f)
    (hc : certified cmOnly N fs t k f = true) : k ≤ certifiedCount cmOnly N := by
  let l := passed cmOnly N fs t f
  have h := checkB_of_levelOK (levelOK_of_mem h1 h2)
  have hnd : l.Nodup := (checkB_nodup h).filter _
  have hcard : Nat.card (Entry l) = k := by
    have hlen : l.length = k := by
      simp only [certified, Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.2
    rw [← hlen, ← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e => List.mem_toFinset.symm)
  rw [← hcard]
  have ok := passes_of_mem h1 h2 hf hc
  unfold certifiedCount
  refine Nat.card_le_card_of_injective (fun e => ⟨maskSub e.val.1 (ok e).choose,
    neg_one_mem_maskSub _, ⟨inferInstance, (ok e).choose_spec.1⟩, (ok e).choose_spec.2⟩) ?_
  intro a b hab
  have he := maskSub_injective _ _ (congrArg Subtype.val hab)
  have hs : a.val.2 = b.val.2 := by
    rw [checkB_size h (List.mem_filter.mp a.property).1,
      checkB_size h (List.mem_filter.mp b.property).1, he]
  exact Subtype.ext (Prod.ext he hs)

#print axioms certified_le
end Paper60.OggPort.Scan.Kernel
