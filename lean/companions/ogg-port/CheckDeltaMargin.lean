import CheckDeltaWeak

/-! # Explicit uniform genus and CM bounds at 1080 and 1440 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec FullScanWork
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup TauCeti
open scoped Classical

variable {N : ℕ} [NeZero N] {fs : List (ℕ × ℕ)}

def slack (k : ℕ) (cs : List ℕ) : ℤ :=
  if cs.all (· == 0) then -24 * (k : ℤ) else 0

/-- All characters contribute at most b. The trivial character saves k,
independently of the index of the subgroup. -/
theorem bounds_of_slack (b k : ℕ) (hc : capCheck N fs (slack k))
    (ht : thrF N fs = 24 * (b : ℤ)) (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    2 * b * Δ.index + 1 ≤ Analytic.genus (gammaDelta N Δ) ∧
    Module.finrank ℂ (cmSubspaceDelta N Δ) + k ≤ b * Δ.index := by
  have hp := two_le_genus_gamma0_of_gt_200 N hn
  have he : threshold12 N = 24 * (b : ℤ) := (thr_eq (facB_sound hc.2.1)).trans ht
  constructor
  · have hg := genus_gammaDelta_ge_index N Δ hs (by omega)
    have h0 : Analytic.genus (Gamma0 N) - 1 = 2 * b := by
      have := Genus69.twelve_genus N
      omega
    rw [h0, mul_comm Δ.index] at hg
    exact hg
  have hcard : Fintype.card (deltaCharacters Δ) = Δ.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index]
    exact CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ Δ
  have bound (χ : deltaCharacters Δ) :
      Module.finrank ℂ (cmSubspace N χ.val) + (if χ = 1 then k else 0) ≤ b := by
    have hm := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
    have hu := EpsLocalId.finrank_cm_le_paperScore Ribet.count N χ.val (hm _ hs)
    have hw := weight_le_cap hc χ.val (hm _ hs)
    rw [weight, he] at hw
    split
    · next h =>
      subst χ
      rw [show (1 : deltaCharacters Δ).val = (1 : (ZMod N)ˣ →* ℂˣ) from rfl] at hw hu ⊢
      rw [typesOf_one] at hw
      simp only [slack, List.all_map, Function.comp_def, beq_self_eq_true,
        List.all_eq_true, implies_true, ite_true] at hw
      omega
    · unfold slack at hw
      split at hw <;> omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun χ _ => bound χ)
  rw [dimension_sum]
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm Δ.index] using total

theorem bounds_1080 (Δ : Subgroup (ZMod 1080)ˣ) (hs : (-1 : (ZMod 1080)ˣ) ∈ Δ) :
    192 * Δ.index + 1 ≤ Analytic.genus (gammaDelta 1080 Δ) ∧
    Module.finrank ℂ (cmSubspaceDelta 1080 Δ) + 32 ≤ 96 * Δ.index :=
  bounds_of_slack (fs := [(2, 3), (3, 3), (5, 1)]) 96 32
    (by decide +kernel) (by decide +kernel) Δ hs (by decide)

theorem bounds_1440 (Δ : Subgroup (ZMod 1440)ˣ) (hs : (-1 : (ZMod 1440)ˣ) ∈ Δ) :
    256 * Δ.index + 1 ≤ Analytic.genus (gammaDelta 1440 Δ) ∧
    Module.finrank ℂ (cmSubspaceDelta 1440 Δ) + 64 ≤ 128 * Δ.index :=
  bounds_of_slack (fs := [(2, 5), (3, 2), (5, 1)]) 128 64
    (by decide +kernel) (by decide +kernel) Δ hs (by decide)

#print axioms bounds_of_slack
#print axioms bounds_1080
#print axioms bounds_1440

end Paper60.OggPort.Scan
