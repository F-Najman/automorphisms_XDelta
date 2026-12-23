import CheckScanTrivialUnits
import CheckScanTrivialScore

/-! # Improved trivial-character bounds using the extra units -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort.Trivial
open CMBridgeWork CMBridgeWork.DimensionBridge CharacterHeckeWork CongruenceSubgroup
open FullScanSpec FullScanWork FullScanWork.Fac69 FullScanWork.Disc69
open FullScanWork.Local69 FullScanWork.Check69

variable {n : ℕ} [NeZero n] {D : ℕ} {fs : List (ℕ × ℕ)}

def term (fs : List (ℕ × ℕ)) (D : ℕ) : ℤ :=
  (ClassFast.hcl D : ℤ) * (fs.map fun pe => lwF pe.1 pe.2 D 0 false).prod

theorem term_eq (hn : n ≤ 10^7) (h : FacOK n fs) (hD : D ∈ discSet n) :
    (classNum D : ℤ) * ∏ p ∈ n.primeFactors, EFactor n D 1 p = term fs D := by
  obtain ⟨⟨hd, _⟩, hf⟩ := mem_discSet.mp hD
  have hd₃ : 3 ≤ D := by
    have := hf.1
    have := Nat.pos_of_dvd_of_pos hd h.pos
    omega
  have he (p : ℕ) (hp : p ∈ n.primeFactors) :
      EFactor n D 1 p = localWeighted p (n.factorization p) D 0 false := by
    rw [← BridgeAssembly.discSet_EC] at hD
    rw [← BridgeAssembly.EFactor_EC, EvenCharacterTypes.EFactor,
      EvenCharacterTypes.condExp_eq_sExp ConductorLocal.result n D 1 hp,
      EpsLocalId.sExp_eq' n 1 hD hp, CMScore504.code_one]
    exact EvenCharacterTypes.sum_eq_localWeighted (Nat.prime_of_mem_primeFactors hp) hf _ 0
  rw [classNum, ClassFast.primitive_card_eq_hcl D hd₃ ((Nat.le_of_dvd h.pos hd).trans hn) hf,
    Finset.prod_congr rfl he, fac_prod h (fun p e => localWeighted p e D 0 false), term]
  congr 2
  exact List.map_congr_left fun pe hpe => lwF_eq (h.prime pe hpe) _ _ _ _

def adjusted (fs : List (ℕ × ℕ)) (D : ℕ) : ℤ :=
  if D = 3 ∨ D = 4 then term fs D / 2 else term fs D

theorem adjusted_bound (hn : n ≤ 10^7) (h : FacOK n fs) (hD : D ∈ discSet n) :
    (Module.finrank ℂ (cmSubspaceBy n 1 D) : ℤ) ≤ adjusted fs D := by
  obtain ⟨⟨hd, _⟩, hf⟩ := mem_discSet.mp hD
  unfold adjusted
  split
  · rename_i hex
    have he := twice_by hex hf hd
    rw [term_eq hn h hD] at he
    omega
  · rw [← term_eq hn h hD]
    exact finrank_cmSubspaceBy_le Ribet.count (MonoidHom.one_apply _) hf hd

theorem by_sum_bound (w : ℕ → ℤ) (h : FacOK n fs) (hnd : (discGen n fs).Nodup)
    (hw : ∀ D ∈ discSet n, (Module.finrank ℂ (cmSubspaceBy n 1 D) : ℤ) ≤ w D) :
    (Module.finrank ℂ (cmSubspace n 1) : ℤ) ≤ ((discGen n fs).map w).sum := by
  have he : discSet n = (discGen n fs).toFinset := by
    ext D
    rw [mem_discSet, List.mem_toFinset, ← disc_mem h, Nat.mem_divisors]
  rw [← List.sum_toFinset _ hnd, ← he, finrank_cmSubspace]
  calc
    _ ≤ ∑ D ∈ discSet n, (Nat.card (cmIndexBy n 1 D) : ℤ) := by
      exact_mod_cast card_cmIndex_le Ribet.count (N := n) (χ := 1) (MonoidHom.one_apply _)
    _ ≤ _ := Finset.sum_le_sum fun D hD => by
      have ha := hw D hD
      rw [cmSubspaceBy, finrank_span_lrForm_image] at ha
      exact ha

def halfCheck (n : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  n ≤ 10^7 ∧ facB n fs = true ∧ (discGen n fs).Nodup ∧
    24 * ((discGen n fs).map (adjusted fs)).sum < thrF n fs

instance (n : ℕ) (fs : List (ℕ × ℕ)) : Decidable (halfCheck n fs) := by
  unfold halfCheck
  infer_instance

theorem half_bound (n : ℕ) [NeZero n] (fs : List (ℕ × ℕ)) (hc : halfCheck n fs) :
    2 * Module.finrank ℂ (cmSubspace n 1) + 1 < Analytic.genus (Gamma0 n) := by
  obtain ⟨hn, hF, hnd, hlt⟩ := hc
  have hf := facB_sound hF
  have hu := by_sum_bound (adjusted fs) hf hnd (fun _ => adjusted_bound hn hf)
  have hg := Genus69.twelve_genus n
  rw [thr_eq hf] at hg
  omega

#print axioms half_bound
end Paper60.OggPort.Trivial
