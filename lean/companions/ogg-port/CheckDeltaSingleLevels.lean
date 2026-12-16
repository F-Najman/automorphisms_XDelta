import CheckDeltaSingle

/-! # Subgroup bounds at levels with one positive character type -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec FullScanWork
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup
open scoped Classical

variable {N : ℕ} [NeZero N] {fs : List (ℕ × ℕ)}

def singleCap (bad : List ℕ) (k : ℤ) (cs : List ℕ) : ℤ :=
  if cs.all (· == 0) then -k - 1 else if cs = bad then k else 0

/-- The nonzero budget is available only to a prescribed list of types.
Its entry for each prime must uniquely determine the corresponding character. -/
theorem sum_neg_of_singleCap (c : ℕ → ℕ) (k : ℤ) (hk : 0 ≤ k) (hf : FacOK N fs)
    (hu : ∀ pe ∈ fs, c pe.1 = 0 ∨ (pe.1 = 2 ∧ c pe.1 ≤ 3) ∨ (pe.1 ≠ 2 ∧ c pe.1 = 3))
    (Δ : Subgroup (ZMod N)ˣ) (w : ((ZMod N)ˣ →* ℂˣ) → ℤ)
    (hb : ∀ χ : deltaCharacters Δ, w χ.val ≤ singleCap (fs.map fun pe => c pe.1) k (typesOf fs χ.val)) :
    ∑ χ : deltaCharacters Δ, w χ.val < 0 := by
  have hi : w (1 : deltaCharacters Δ).val ≤ -k - 1 := by
    apply (hb 1).trans
    change singleCap _ _ (typesOf fs (1 : (ZMod N)ˣ →* ℂˣ)) ≤ _
    rw [typesOf_one]
    simp [singleCap]
  have hpos (χ : deltaCharacters Δ) (hχ : 0 < w χ.val) :
      ∀ p ∈ N.primeFactors, EvenCharacterTypes.code N χ.val p = c p := by
    have hi' := lt_of_lt_of_le hχ (hb χ)
    have hbad : typesOf fs χ.val = fs.map fun pe => c pe.1 := by
      unfold singleCap at hi'
      split_ifs at hi' with h0 h
      · omega
      · exact h
      · omega
    intro p hp
    rw [hf.primeFactors, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pe, hpe, rfl⟩ := hp
    exact List.map_inj_left.mp hbad pe hpe
  dsimp at hi
  refine sum_single_neg (fun χ : deltaCharacters Δ => w χ.val) 1 (by dsimp; omega) ?_ ?_
  · intro χ
    have ht := hb χ
    unfold singleCap at ht
    dsimp
    split_ifs at ht <;> omega
  · intro χ ψ hχ hψ
    apply Subtype.ext
    apply unique_code_extended _ _ (fun p hp => (hpos χ hχ p hp).trans (hpos ψ hψ p hp).symm)
    intro p hp
    rw [hpos χ hχ p hp]
    rw [hf.primeFactors, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pe, hpe, rfl⟩ := hp
    exact hu pe hpe

#print axioms sum_neg_of_singleCap

theorem perDelta_of_single (c : ℕ → ℕ) (k : ℤ) (hk : 0 ≤ k)
    (hc : capCheck N fs (singleCap (fs.map fun pe => c pe.1) k))
    (hu : ∀ pe ∈ fs, c pe.1 = 0 ∨ (pe.1 = 2 ∧ c pe.1 ≤ 3) ∨ (pe.1 ≠ 2 ∧ c pe.1 = 3))
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) : perDelta Δ := by
  apply perDelta_of_weight Δ hs hn
  have hf := facB_sound hc.2.1
  have hb (χ : deltaCharacters Δ) :
      weight χ.val ≤ singleCap (fs.map fun pe => c pe.1) k (typesOf fs χ.val) := by
    have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
    exact weight_le_cap hc χ.val (he _ hs)
  exact sum_neg_of_singleCap c k hk hf hu Δ weight hb

#print axioms perDelta_of_single

theorem perDelta_207 (Δ : Subgroup (ZMod 207)ˣ) (hs : (-1 : (ZMod 207)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(3, 2), (23, 1)]) (fun _ => 3) 48
    (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_207

theorem perDelta_213 (Δ : Subgroup (ZMod 213)ˣ) (hs : (-1 : (ZMod 213)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(3, 1), (71, 1)])
    (fun _ => 3) 72 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_213

theorem perDelta_240 (Δ : Subgroup (ZMod 240)ˣ) (hs : (-1 : (ZMod 240)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(2, 4), (3, 1), (5, 1)])
    (fun p => if p = 2 then 1 else 3) 240 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_240

theorem perDelta_279 (Δ : Subgroup (ZMod 279)ˣ) (hs : (-1 : (ZMod 279)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(3, 2), (31, 1)])
    (fun _ => 3) 48 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_279

theorem perDelta_285 (Δ : Subgroup (ZMod 285)ˣ) (hs : (-1 : (ZMod 285)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(3, 1), (5, 1), (19, 1)])
    (fun _ => 3) 48 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_285

theorem perDelta_351 (Δ : Subgroup (ZMod 351)ˣ) (hs : (-1 : (ZMod 351)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(3, 3), (13, 1)])
    (fun p => if p = 3 then 0 else 3) 144 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_351

theorem perDelta_392 (Δ : Subgroup (ZMod 392)ˣ) (hs : (-1 : (ZMod 392)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(2, 3), (7, 2)])
    (fun p => if p = 2 then 1 else 3) 96 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_392

theorem perDelta_429 (Δ : Subgroup (ZMod 429)ˣ) (hs : (-1 : (ZMod 429)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(3, 1), (11, 1), (13, 1)])
    (fun _ => 3) 48 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_429

theorem perDelta_504 (Δ : Subgroup (ZMod 504)ˣ) (hs : (-1 : (ZMod 504)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(2, 3), (3, 2), (7, 1)])
    (fun p => if p = 2 then 0 else 3) 192 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_504

theorem perDelta_720 (Δ : Subgroup (ZMod 720)ˣ) (hs : (-1 : (ZMod 720)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(2, 4), (3, 2), (5, 1)])
    (fun p => if p = 2 then 1 else 3) 672 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_720

theorem perDelta_756 (Δ : Subgroup (ZMod 756)ˣ) (hs : (-1 : (ZMod 756)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_single (fs := [(2, 2), (3, 3), (7, 1)])
    (fun p => if p = 2 then 0 else 3) 264 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms perDelta_756

end Paper60.OggPort.Scan
