import CheckRibetComplete
import Paper60.CharacterHeckeWork.CMScore504.Result
import Paper60.FullScanWork.Check69

/-! # Computing the trivial-character CM upper bound

Evaluate the uncorrected formula in Proposition 6.3 directly. Use the
verified factorization and discriminant enumeration to compute both sides
of the comparison with the genus of the compact curve.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Trivial
open CMBridgeWork.DimensionBridge CharacterHeckeWork CongruenceSubgroup
open FullScanSpec FullScanWork FullScanWork.Fac69 FullScanWork.Disc69
open FullScanWork.Local69 FullScanWork.Check69

def trivialScore (n : ℕ) (fs : List (ℕ × ℕ)) : ℤ :=
  ((discGen n fs).map fun D => (ClassFast.hcl D : ℤ) *
    (fs.map fun pe => lwF pe.1 pe.2 D 0 false).prod).sum

theorem trivialScore_eq {n : ℕ} [NeZero n] {fs : List (ℕ × ℕ)}
    (hn : n ≤ 10^7) (h : FacOK n fs) (hnd : (discGen n fs).Nodup) :
    B n 1 = trivialScore n fs := by
  rw [EpsLocalId.DB_B_eq_paperScore, CMScore504.code_one, trivialScore, paperScore,
    filter_eq h, List.sum_toFinset _ hnd]
  congr 1
  apply List.map_congr_left
  intro D hD
  obtain ⟨hd, hf⟩ := (disc_mem h D).mpr hD
  have hd₃ : 3 ≤ D := by
    have := hf.1
    have := Nat.pos_of_mem_divisors hd
    omega
  rw [ClassFast.primitive_card_eq_hcl D hd₃ ((Nat.le_of_dvd h.pos (Nat.mem_divisors.mp hd).1).trans hn) hf,
    fac_prod h (fun p e => localWeighted p e D 0 false)]
  congr 2
  exact List.map_congr_left fun pe hpe => lwF_eq (h.prime pe hpe) _ _ _ _

def check (n : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  n ≤ 10^7 ∧ facB n fs = true ∧ (discGen n fs).Nodup ∧ 24 * trivialScore n fs < thrF n fs

instance (n : ℕ) (fs : List (ℕ × ℕ)) : Decidable (check n fs) := by
  unfold check
  infer_instance

theorem cm_bound (n : ℕ) [NeZero n] (fs : List (ℕ × ℕ)) (hc : check n fs) :
    2 * Module.finrank ℂ (cmSubspace n 1) + 1 < Analytic.genus (Gamma0 n) := by
  obtain ⟨hn, hF, hnd, hlt⟩ := hc
  have hf := facB_sound hF
  have hu := Ribet.cm_upper (N := n) (χ := 1) (MonoidHom.one_apply _)
  have hg := Genus69.twelve_genus n
  rw [thr_eq hf] at hg
  rw [trivialScore_eq hn hf hnd] at hu
  omega

#print axioms cm_bound
end Paper60.OggPort.Trivial
