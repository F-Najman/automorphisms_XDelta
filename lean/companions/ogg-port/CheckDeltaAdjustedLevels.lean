import CheckDeltaAdjusted
import CheckDeltaSingleLevels
import CheckScanTrivial216

/-! # Subgroup calculations using the unit correction

At level 216 the separate bound on the trivial character is needed.
At 252 and 360 the only potentially positive error has a unique type.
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

theorem cm_of_single_unit (c : ℕ → ℕ) (k : ℤ) (hk : 0 ≤ k)
    (hc : unitCheck N fs (singleCap (fs.map fun pe => c pe.1) k))
    (hu : ∀ pe ∈ fs, c pe.1 = 0 ∨ (pe.1 = 2 ∧ c pe.1 ≤ 3) ∨ (pe.1 ≠ 2 ∧ c pe.1 = 3))
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  apply cm_of_weight Δ hs hn
  refine sum_neg_of_singleCap c k hk (facB_sound hc.2.1) hu Δ cmWeight ?_
  intro χ
  have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  exact cmWeight_le hc χ.val (he _ hs)

theorem eq_one_of_types_zero (hf : FacOK N fs) (χ : (ZMod N)ˣ →* ℂˣ)
    (h : typesOf fs χ = fs.map (fun _ => 0)) : χ = 1 := by
  have hχ (p : ℕ) (hp : p ∈ N.primeFactors) : EvenCharacterTypes.code N χ p = 0 := by
    rw [hf.primeFactors, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pe, hpe, rfl⟩ := hp
    exact List.map_inj_left.mp h pe hpe
  exact unique_code χ 1 (fun p hp => by rw [hχ p hp, CMScore504.code_one])
    (fun p hp => Or.inl (hχ p hp))

theorem cm_with_trivial_bound (k : ℤ) (hc : unitCheck N fs
    (fun cs => if cs = fs.map (fun _ => 0) then k else 0))
    (ht : 2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N))
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  have hh : cmWeight (1 : (ZMod N)ˣ →* ℂˣ) < 0 := by
    rw [cmWeight]
    have := Genus69.twelve_genus N
    omega
  apply cm_of_weight Δ hs hn
  refine Finset.sum_neg' (fun χ _ => ?_) ⟨1, Finset.mem_univ _, hh⟩
  have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  have hb := cmWeight_le hc χ.val (he _ hs)
  split at hb
  · rename_i h
    rw [eq_one_of_types_zero (facB_sound hc.2.1) χ.val h]
    exact hh.le
  · exact hb

theorem cm_all_216 (Δ : Subgroup (ZMod 216)ˣ) (hs : (-1 : (ZMod 216)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 216 Δ) + 1 < Analytic.genus (gammaDelta 216 Δ) :=
  cm_with_trivial_bound 96 (fs := [(2, 3), (3, 3)]) (by decide +kernel) cm_trivial_216 Δ hs (by decide)

#print axioms cm_all_216

theorem cm_all_252 (Δ : Subgroup (ZMod 252)ˣ) (hs : (-1 : (ZMod 252)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 252 Δ) + 1 < Analytic.genus (gammaDelta 252 Δ) :=
  cm_of_single_unit (fs := [(2, 2), (3, 2), (7, 1)])
    (fun p => if p = 2 then 0 else 3) 96 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms cm_all_252

theorem cm_all_320 (Δ : Subgroup (ZMod 320)ˣ) (hs : (-1 : (ZMod 320)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 320 Δ) + 1 < Analytic.genus (gammaDelta 320 Δ) :=
  cm_of_unitCheck (fs := [(2, 6), (5, 1)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_320

theorem cm_all_324 (Δ : Subgroup (ZMod 324)ˣ) (hs : (-1 : (ZMod 324)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 324 Δ) + 1 < Analytic.genus (gammaDelta 324 Δ) :=
  cm_of_unitCheck (fs := [(2, 2), (3, 4)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_324

theorem cm_all_336 (Δ : Subgroup (ZMod 336)ˣ) (hs : (-1 : (ZMod 336)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 336 Δ) + 1 < Analytic.genus (gammaDelta 336 Δ) :=
  cm_of_unitCheck (fs := [(2, 4), (3, 1), (7, 1)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_336

theorem cm_all_360 (Δ : Subgroup (ZMod 360)ˣ) (hs : (-1 : (ZMod 360)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 360 Δ) + 1 < Analytic.genus (gammaDelta 360 Δ) :=
  cm_of_single_unit (fs := [(2, 3), (3, 2), (5, 1)])
    (fun p => if p = 2 then 1 else 3) 288 (by decide) (by decide +kernel) (by decide) Δ hs (by decide)

#print axioms cm_all_360

theorem cm_all_375 (Δ : Subgroup (ZMod 375)ˣ) (hs : (-1 : (ZMod 375)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 375 Δ) + 1 < Analytic.genus (gammaDelta 375 Δ) :=
  cm_of_unitCheck (fs := [(3, 1), (5, 3)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_375

theorem cm_all_400 (Δ : Subgroup (ZMod 400)ˣ) (hs : (-1 : (ZMod 400)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 400 Δ) + 1 < Analytic.genus (gammaDelta 400 Δ) :=
  cm_of_unitCheck (fs := [(2, 4), (5, 2)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_400

theorem cm_all_600 (Δ : Subgroup (ZMod 600)ˣ) (hs : (-1 : (ZMod 600)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 600 Δ) + 1 < Analytic.genus (gammaDelta 600 Δ) :=
  cm_of_unitCheck (fs := [(2, 3), (3, 1), (5, 2)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_600

theorem cm_all_300 (Δ : Subgroup (ZMod 300)ˣ) (hs : (-1 : (ZMod 300)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 300 Δ) + 1 < Analytic.genus (gammaDelta 300 Δ) :=
  cm_of_unitCheck (fs := [(2, 2), (3, 1), (5, 2)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_300

theorem cm_all_648 (Δ : Subgroup (ZMod 648)ˣ) (hs : (-1 : (ZMod 648)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 648 Δ) + 1 < Analytic.genus (gammaDelta 648 Δ) :=
  cm_of_unitCheck (fs := [(2, 3), (3, 4)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_648

theorem cm_all_675 (Δ : Subgroup (ZMod 675)ˣ) (hs : (-1 : (ZMod 675)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta 675 Δ) + 1 < Analytic.genus (gammaDelta 675 Δ) :=
  cm_of_unitCheck (fs := [(3, 3), (5, 2)]) (by decide +kernel) Δ hs (by decide)

#print axioms cm_all_675

end Paper60.OggPort.Scan
