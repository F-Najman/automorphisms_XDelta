import SFScanW128J0
import SFScanW128J1
import SFScanW128J2
import SFScanW128J3
import SFScanW128J4
import SFScanW128J5
import SFScanW128J6
import SFScanW128J7

/-! Main part of `SFScanW128` (split; see `SFScanW128Data`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Paper60.SFScan.W128

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.CMBridgeWork.DimensionBridge Paper60.RMScan TauCeti

noncomputable section

theorem jcert (j : Fin 8) : WJet1500.chkP (WJet1500.stepsFor ds (r j)) (WJet1500.mono (ord j)) (bs j) = true ∧
    WJet1500.runP (WJet1500.stepsFor ds (r j)) (WJet1500.mono (ord j)) (bs j) = jetLit j := by
  fin_cases j
  · exact jcert0
  · exact jcert1
  · exact jcert2
  · exact jcert3
  · exact jcert4
  · exact jcert5
  · exact jcert6
  · exact jcert7


theorem coeffE (j : Fin 8) (n : ℕ) (hn : n < 1500) :
    coeff (maskSub m valid) n (E j) = (((jetLit j).getD n 0 : ℤ) : ℂ) := by
  rw [E, coeff_form, WJet1500.coeff_etaJetP ds (r j) (ord j) (bs j) (by decide) (by decide)
    (jcert j).1 n hn, (jcert j).2]

theorem charValue_eq : ∀ (j : Fin 8) (d : Fin 128), Nat.Coprime d 128 →
    charValue 128 (r j) d.val = if m.testBit d.val then 1 else -1 := by decide +kernel

theorem signE (j : Fin 8) (d : (ZMod 128)ˣ) : diamond (maskSub m valid) d (E j) =
    (((if m.testBit (d : ZMod 128).val then 1 else -1 : ℤ)) : ℂ) • E j := by
  rw [E, diamond_form, charValue_eq j ⟨(d : ZMod 128).val, ZMod.val_lt _⟩
    (ZMod.val_coe_unit_coprime d)]

/-! ### The basis `F i = Σ_j C i j · E j` -/

def C : Fin 8 → Fin 8 → ℤ :=
  ![![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 4],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]]

def F (i : Fin 8) : Space (maskSub m valid) := ∑ j, ((C i j : ℤ) : ℂ) • E j

def q (i : Fin 8) (n : ℕ) : ℤ := ∑ j, C i j * (jetLit j).getD n 0

theorem hq (i : Fin 8) (n : ℕ) (hn : n < 1500) :
    coeff (maskSub m valid) n (F i) = (q i n : ℂ) := by
  simp only [F, q, map_sum, map_smul, smul_eq_mul, coeffE _ n hn]
  push_cast
  rfl

theorem sign (i : Fin 8) (d : (ZMod 128)ˣ) : diamond (maskSub m valid) d (F i) =
    (((if m.testBit (d : ZMod 128).val then 1 else -1 : ℤ)) : ℂ) • F i := by
  simp only [F, map_sum, map_smul, signE, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

def deg : Fin 8 → ℕ := ![1, 2, 3, 5, 6, 9, 11, 17]

def Wm : Fin 8 → Fin 8 → ℤ :=
  ![![-73728, -73728, -81920, -16384, 0, -16384, 0, 0],
    ![0, 0, -65536, 0, 65536, 0, 32768, -262144],
    ![0, 0, 0, 16384, 0, -16384, 0, -196608],
    ![32768, -32768, 0, 0, 0, 0, 0, 0],
    ![0, 0, 32768, 0, -32768, 0, 16384, -131072],
    ![-24576, -24576, 16384, 16384, 0, 16384, 0, 0],
    ![0, 0, 0, -16384, 0, 16384, 0, -65536],
    ![-8192, -8192, -16384, 16384, 0, 16384, 0, 0]]

theorem pivots : ∀ i j, ∑ l, q i (deg l) * Wm l j = if i = j then -262144 else 0 := by
  decide +kernel

def Q4 : List ℕ := [3, 7, 11, 19, 23, 31, 43, 47, 59]
def Q8 : List ℕ := [5, 7, 13, 23, 29, 31, 37, 47, 53]

theorem disc4 : 4 ∈ discSet 128 := by
  rw [mem_discSet]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [show (-((4 : ℕ) : ℤ)) = 4 * (-1) by norm_num, Int.isFundamentalDiscr_four_mul]
  refine ⟨?_, by decide⟩
  rw [← Int.squarefree_natAbs]
  exact squarefree_one
theorem inert4 (p : {q : ℕ // q.Prime ∧ Nat.Coprime q 128}) (hp : p ∈ inertPrimes 128 4) :
    p.val ∈ Q4 := by
  obtain ⟨hle, hk⟩ := mem_inertPrimes.mp hp
  have key : ∀ q : Fin 61, q.val.Prime → Nat.Coprime q.val 128 →
      kroneckerSym (-((4 : ℕ) : ℤ)) q.val = -1 → q.val ∈ Q4 := by
    decide +kernel
  exact key ⟨p.val, by omega⟩ p.property.1 p.property.2 hk
theorem disc8 : 8 ∈ discSet 128 := by
  rw [mem_discSet]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [show (-((8 : ℕ) : ℤ)) = 4 * (-2) by norm_num, Int.isFundamentalDiscr_four_mul]
  refine ⟨?_, by decide⟩
  rw [← Int.squarefree_natAbs]
  exact Nat.prime_two.squarefree
theorem inert8 (p : {q : ℕ // q.Prime ∧ Nat.Coprime q 128}) (hp : p ∈ inertPrimes 128 8) :
    p.val ∈ Q8 := by
  obtain ⟨hle, hk⟩ := mem_inertPrimes.mp hp
  have key : ∀ q : Fin 61, q.val.Prime → Nat.Coprime q.val 128 →
      kroneckerSym (-((8 : ℕ) : ℤ)) q.val = -1 → q.val ∈ Q8 := by
    decide +kernel
  exact key ⟨p.val, by omega⟩ p.property.1 p.property.2 hk

def D : Fin 8 → ℕ := ![4, 4, 8, 8, 8, 8, 8, 8]

def Q : Fin 8 → List ℕ := fun i ↦ if D i = 4 then Q4 else Q8

theorem hD (i : Fin 8) : D i ∈ discSet 128 := by
  fin_cases i <;> first | exact disc4 | exact disc8

theorem hQ (i : Fin 8) (p : {q : ℕ // q.Prime ∧ Nat.Coprime q 128}) (hp : p ∈ inertPrimes 128 (D i)) :
    p.val ∈ Q i := by
  fin_cases i <;> first | exact inert4 p hp | exact inert8 p hp

theorem hQp : ∀ i, ∀ p ∈ Q i, p.Prime ∧ p.Coprime 128 := by
  intro i p hp
  have key : ∀ i : Fin 8, ∀ p ∈ Q i, p < 61 ∧ p.Prime ∧ p.Coprime 128 := by decide +kernel
  exact (key i p hp).2

theorem hkill : ∀ i, ∀ p ∈ Q i, ∀ l, p * deg l < 1500 ∧
    q i (p * deg l) + (if p ∣ deg l then
      (p : ℤ) * ((if m.testBit (p % 128) then 1 else -1) * q i (deg l / p)) else 0) = 0 := by
  decide +kernel

/-- **The setup of `SFScanWIdx2M` for `(128, 0x82828282828282828282828282828282)`.** -/
def setup : WIdx2D.Setup 128 8 where
  m := m
  mF := mF
  hv := valid
  hvF := validF
  index := index_Δ
  allF := mem_ΔF
  g := 17
  g1 := 9
  genus := genus_Δ
  genusF := genus_ΔF
  hk := rfl
  hC := by norm_num
  F := F
  sign := sign
  B := 1500
  q := q
  hq := hq
  deg := deg
  Wm := Wm
  c := -262144
  hc := by norm_num
  hdegB := by decide
  hW := pivots
  D := D
  hD := hD
  Q := Q
  hQ := hQ
  hQp := hQp
  hkill := hkill

/-- **`C1` fails for `X_Δ(128)`**. -/
theorem not_C1 : ¬ C1 (maskSub m valid) := WIdx2D.not_C1 setup (by norm_num)

/-- **`S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(128))`** at every good prime `ℓ`. -/
theorem b_bound (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 128) :
    fullTrace (maskSub m valid) ℓ hg - 2 * cmTraceBound (maskSub m valid) ℓ hg ≤
      fullTrace (maskSub mF validF) ℓ hg :=
  WIdx2D.b_bound setup ℓ hg

theorem scan_fails_of_X0
    (hX0 : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 128), ℓ ≤ 37 →
      fullTrace (maskSub mF validF) ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2) :
    ¬ ScanOK 128 (maskSub m valid) :=
  WIdx2D.scan_fails_of_X0 setup (by norm_num) printed_mem hX0

end

end Paper60.SFScan.W128

#print axioms Paper60.SFScan.W128.not_C1
#print axioms Paper60.SFScan.W128.b_bound
#print axioms Paper60.SFScan.W128.scan_fails_of_X0
