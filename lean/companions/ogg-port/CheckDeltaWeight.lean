import CheckScanPerDelta

/-! # Averaging the CM score over a subgroup of the character group

The lower bound for the genus from the covering of X₀ has a strict
consequence as soon as the sum of the signed errors is negative.
In particular, equality for one or more even characters is harmless
when every error is nonpositive and the trivial character is strict.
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

variable {N : ℕ} [NeZero N] {fs : List (ℕ × ℕ)}

def evalScore (n : ℕ) (fs : List (ℕ × ℕ)) (cs : List ℕ) : ℤ :=
  ((discGen n fs).map fun D => (ClassFast.hcl D : ℤ) *
    (List.zipWith (fun pe c => lwF pe.1 pe.2 D c false) fs cs).prod).sum

theorem evalScore_eq {n : ℕ} (hn : n ≤ 10^7) (h : FacOK n fs)
    (hnd : (discGen n fs).Nodup) (c : ℕ → ℕ) :
    paperScore n c = evalScore n fs (fs.map fun pe => c pe.1) := by
  rw [evalScore, paperScore, filter_eq h, List.sum_toFinset _ hnd]
  congr 1
  apply List.map_congr_left
  intro D hD
  obtain ⟨hd, hf⟩ := (disc_mem h D).mpr hD
  have hd₃ : 3 ≤ D := by
    have := hf.1
    have := Nat.pos_of_mem_divisors hd
    omega
  rw [ClassFast.primitive_card_eq_hcl D hd₃ ((Nat.le_of_dvd h.pos (Nat.mem_divisors.mp hd).1).trans hn) hf,
    fac_prod h (fun p e => localWeighted p e D (c p) false), zipWith_map_self]
  congr 2
  exact List.map_congr_left fun pe hpe => lwF_eq (h.prime pe hpe) _ _ _ _

noncomputable section

def weight (χ : (ZMod N)ˣ →* ℂˣ) : ℤ :=
  24 * paperScore N (EvenCharacterTypes.code N χ) - threshold12 N

def typesOf (fs : List (ℕ × ℕ)) (χ : (ZMod N)ˣ →* ℂˣ) : List ℕ :=
  fs.map fun pe => EvenCharacterTypes.code N χ pe.1

theorem typesOf_one : typesOf fs (1 : (ZMod N)ˣ →* ℂˣ) = fs.map (fun _ => 0) := by
  simp only [typesOf, CMScore504.code_one]

variable (Δ : Subgroup (ZMod N)ˣ)

theorem perDelta_of_weight (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N)
    (h : ∑ χ : deltaCharacters Δ, weight χ.val < 0) : perDelta Δ := by
  have hcard : Fintype.card (deltaCharacters Δ) = Δ.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index]
    exact CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ Δ
  have hg := two_le_genus_gamma0_of_gt_200 N hn
  have hl := genus_gammaDelta_ge_index N Δ hs (by omega)
  have he : (Δ.index : ℤ) * ((Analytic.genus (Gamma0 N) : ℤ) - 1) + 1 ≤
      Analytic.genus (gammaDelta N Δ) := by
    have hh := Int.ofNat_le.mpr hl
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ Analytic.genus (Gamma0 N) by omega),
      Nat.cast_one] using hh
  simp only [weight, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard] at h
  have hgen : threshold12 N = 12 * ((Analytic.genus (Gamma0 N) : ℤ) - 1) := by
    have := Genus69.twelve_genus N
    omega
  rw [hgen] at h
  rw [perDelta, excess_eq]
  linarith only [h, he]

end

def capCheck (n : ℕ) (fs : List (ℕ × ℕ)) (cap : List ℕ → ℤ) : Prop :=
  n ≤ 10^7 ∧ facB n fs = true ∧ (discGen n fs).Nodup ∧
  ∀ cs ∈ allSels fs, selEven fs cs = true → 24 * evalScore n fs cs - thrF n fs ≤ cap cs

instance (n : ℕ) (fs : List (ℕ × ℕ)) (cap : List ℕ → ℤ) : Decidable (capCheck n fs cap) := by
  unfold capCheck
  infer_instance

theorem weight_le_cap {cap : List ℕ → ℤ} (hc : capCheck N fs cap)
    (χ : (ZMod N)ˣ →* ℂˣ) (he : IsEvenChar χ) : weight χ ≤ cap (typesOf fs χ) := by
  obtain ⟨hn, hF, hnd, hall⟩ := hc
  have hf := facB_sound hF
  let c := EvenCharacterTypes.code N χ
  have hsel := (evenSel_iff hf c).mp (EvenCharacterTypes.evenSelection_code N χ he)
  have hmem := map_mem_allSels (fun pe => c pe.1) fs (by
    have := hsel.1
    unfold typesOK at this
    rw [zipWith_map_self] at this
    simpa using this)
  rw [weight, evalScore_eq hn hf hnd, thr_eq hf]
  exact hall _ hmem hsel.2

def weakCap (cs : List ℕ) : ℤ := if cs.all (· == 0) then -1 else 0

theorem perDelta_of_weak (hc : capCheck N fs weakCap)
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) : perDelta Δ := by
  apply perDelta_of_weight Δ hs hn
  have hb (χ : deltaCharacters Δ) : weight χ.val ≤ weakCap (typesOf fs χ.val) := by
    have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
    exact weight_le_cap hc χ.val (he _ hs)
  apply Finset.sum_neg' (fun χ _ => (hb χ).trans (by unfold weakCap; split <;> decide))
  exact ⟨1, Finset.mem_univ _, lt_of_le_of_lt (hb 1) (by
    change weakCap (typesOf fs (1 : (ZMod N)ˣ →* ℂˣ)) < 0
    rw [typesOf_one]
    simp [weakCap])⟩

#print axioms evalScore_eq
#print axioms perDelta_of_weight
#print axioms perDelta_of_weak

end Paper60.OggPort.Scan
