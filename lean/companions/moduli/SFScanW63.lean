import SFScanWIdx2
import SFScanWJetL

/-! # SFScanW63 · `W_χ = S₂(63, χ)` and `¬ C1` for the printed curve `(63, 0x4c00ca6006530032)` (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Table 1, row 30: `Δ = ⟨−1, 59, 37⟩` of
index 2 in `(ℤ/63)ˣ`, genus 9; `X₀(63)` has genus 5, so `dim S₂(63, χ) = 4` for the nontrivial
`χ ∈ Δ^⊥` (`χ` of conductor 21).

* `S₂(63, χ)` is spanned by the eta products `η₉³η₂₁`, `η₃η₆₃³`, `η₃η₇³`, `η₁³η₂₁` (character
  checked on every unit), pivots at degrees `1, 2, 4, 8` (certificate constant `−6`).
* `D = 7`: the inert good primes `q ≤ 60` of `ℚ(√−7)` are `5, 13, 17, 19, 31, 41, 47, 59`, and
  `a_{q n}` vanishes for `n = 1, 2, 4, 8` on all four forms (jets through degree 472,
  `SFScanWJetL`). So `W_χ = S₂(63, χ)` (`SFScanWIdx2.actual_le_scan`).
* `setup : WIdx2.Setup 63 4`, hence `¬ C1` (`2·4 ≥ 9 − 1`) and `S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(63))`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Paper60.SFScan.W63

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.CMBridgeWork.DimensionBridge Paper60.RMScan TauCeti

noncomputable section

def m : ℕ := 5476599660654297138

theorem valid : validB 63 m = true := by decide +kernel

theorem printed_mem : (63, m) ∈ printed := by decide +kernel

/-- The full mask (`X₀(63)`, `0x6cb4db65a6db2d36`). -/
def mF : ℕ := 7833126881541696822

theorem validF : validB 63 mF = true := by decide +kernel

theorem genus_Δ : Analytic.genus (gammaDelta 63 (maskSub m valid)) = 9 := by
  have h := twelve_mul_genus_maskSub (N := 63) m valid
  rw [show sizeB 63 m = 18 by decide +kernel, show e2B 63 m = 0 by decide +kernel,
    show e3B 63 m = 0 by decide +kernel, show cuspB 63 m 18 = 16 by decide +kernel,
    show psiB 63 = 96 by decide +kernel, show Nat.totient 63 = 36 by decide +kernel] at h
  generalize Analytic.genus (gammaDelta 63 (maskSub m valid)) = x at h ⊢
  omega

theorem genus_ΔF : Analytic.genus (gammaDelta 63 (maskSub mF validF)) = 5 := by
  have h := twelve_mul_genus_maskSub (N := 63) mF validF
  rw [show sizeB 63 mF = 36 by decide +kernel, show e2B 63 mF = 0 by decide +kernel,
    show e3B 63 mF = 0 by decide +kernel, show cuspB 63 mF 36 = 8 by decide +kernel,
    show psiB 63 = 96 by decide +kernel, show Nat.totient 63 = 36 by decide +kernel] at h
  generalize Analytic.genus (gammaDelta 63 (maskSub mF validF)) = x at h ⊢
  omega

theorem index_Δ : (maskSub m valid).index = 2 := by
  rw [index_maskSub, show sizeB 63 m = 18 by decide +kernel,
    show Nat.totient 63 = 36 by decide +kernel]

theorem mem_ΔF (u : (ZMod 63)ˣ) : u ∈ maskSub mF validF := by
  rw [mem_maskSub]
  have key : ∀ a : ZMod 63, IsUnit a → (mF : ℕ).testBit a.val = true := by
    intro a ha
    have hc := (ZMod.isUnit_iff_coprime a.val 63).mp (by rwa [ZMod.natCast_zmod_val])
    revert hc
    revert a
    decide +kernel
  exact key _ u.isUnit

/-! ### The four eta products -/

/-- Exponents at the divisors `1, 3, 7, 9, 21, 63`. -/
def r (i : Fin 4) (d : ℕ) : ℤ :=
  match d with
  | 1 => ![0, 0, 0, 3] i
  | 3 => ![0, 1, 1, 0] i
  | 7 => ![0, 0, 3, 0] i
  | 9 => ![3, 0, 0, 0] i
  | 21 => ![1, 0, 0, 1] i
  | 63 => ![0, 3, 0, 0] i
  | _ => 0

def ord : Fin 4 → ℕ := ![2, 8, 1, 1]

theorem data (i : Fin 4) : Data 63 m (r i) (ord i) where
  weight := (show ∀ i : Fin 4, (∑ d ∈ (63 : ℕ).divisors, r i d) = 2 * 2 by decide +kernel) i
  first := (show ∀ i : Fin 4, (∑ d ∈ (63 : ℕ).divisors, (d : ℤ) * r i d) = 24 * (ord i : ℤ) by
    decide +kernel) i
  second := (show ∀ i : Fin 4, (24 : ℤ) ∣ ∑ d ∈ (63 : ℕ).divisors, ((63 / d : ℕ) : ℤ) * r i d by
    decide +kernel) i
  positive := fun d hd ↦ (show ∀ (i : Fin 4) (d : Fin (63 + 1)), d.val ∈ (63 : ℕ).divisors →
      0 < TauCeti.ModularForm.etaQuotientOrder 63 (r i) d.val by decide +kernel) i
    ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hd))⟩ hd
  character := (show ∀ i : Fin 4, ∀ d : Fin 63, Nat.Coprime d 63 → m.testBit d.val = true →
    (∏ δ ∈ (63 : ℕ).divisors, kroneckerSym (δ : ℤ) (d.val : ℤ) ^ (r i δ % 2).toNat) = 1 by
    decide +kernel) i

def F (i : Fin 4) : Space (maskSub m valid) := form valid (data i)

def ds : List ℕ := [1, 3, 7, 9, 21, 63]

def jet (i : Fin 4) : List ℤ := WJetL.etaJet ds (r i) (ord i)

theorem chk_all : ∀ i : Fin 4, WJetL.chk (WJetL.stepsFor ds (r i)) (WJetL.mono (ord i)) = true := by
  decide +kernel

def q (i : Fin 4) (n : ℕ) : ℤ := (jet i).getD n 0

theorem hq (i : Fin 4) (n : ℕ) (hn : n < 1000) :
    coeff (maskSub m valid) n (F i) = (q i n : ℂ) := by
  rw [F, coeff_form, WJetL.coeff_etaJet ds (r i) (ord i) (by decide) (by decide) (chk_all i) n hn]
  rfl

theorem charValue_eq : ∀ (i : Fin 4) (d : Fin 63), Nat.Coprime d 63 →
    charValue 63 (r i) d.val = if m.testBit d.val then 1 else -1 := by decide +kernel

theorem sign (i : Fin 4) (d : (ZMod 63)ˣ) : diamond (maskSub m valid) d (F i) =
    (((if m.testBit (d : ZMod 63).val then 1 else -1 : ℤ)) : ℂ) • F i := by
  rw [F, diamond_form, charValue_eq i ⟨(d : ZMod 63).val, ZMod.val_lt _⟩
    (ZMod.val_coe_unit_coprime d)]

def deg : Fin 4 → ℕ := ![1, 2, 4, 8]

def Wm : Fin 4 → Fin 4 → ℤ :=
  ![![-3, -15, -5, -1], ![-6, 0, 0, 0], ![-3, 3, 1, -1], ![0, -6, 0, 0]]

theorem pivots : ∀ i j, ∑ l, q i (deg l) * Wm l j = if i = j then -6 else 0 := by
  decide +kernel

def Q7 : List ℕ := [5, 13, 17, 19, 31, 41, 47, 59]

theorem seven_mem : 7 ∈ discSet 63 := by
  rw [mem_discSet]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [show (-((7 : ℕ) : ℤ)) = 4 * (-2) + 1 by norm_num, Int.isFundamentalDiscr_four_mul_add_one,
    ← Int.squarefree_natAbs]
  exact Nat.prime_seven.squarefree

theorem inert_mem (p : {q : ℕ // q.Prime ∧ Nat.Coprime q 63}) (hp : p ∈ inertPrimes 63 7) :
    p.val ∈ Q7 := by
  obtain ⟨hle, hk⟩ := mem_inertPrimes.mp hp
  have key : ∀ q : Fin 61, q.val.Prime → Nat.Coprime q.val 63 →
      kroneckerSym (-((7 : ℕ) : ℤ)) q.val = -1 → q.val ∈ Q7 := by
    decide +kernel
  exact key ⟨p.val, by omega⟩ p.property.1 p.property.2 hk

theorem Q7_prime : ∀ p ∈ Q7, p.Prime ∧ p.Coprime 63 := by
  intro p hp
  simp only [Q7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

theorem Q7_deg : ∀ p ∈ Q7, ∀ l, ¬ p ∣ deg l := by decide +kernel

theorem Q7_kill : ∀ p ∈ Q7, ∀ i l, p * deg l < 1000 ∧ q i (p * deg l) = 0 := by decide +kernel

/-- **The setup of `SFScanWIdx2` for `(63, 0x4c00ca6006530032)`.** -/
def setup : WIdx2.Setup 63 4 where
  m := m
  mF := mF
  hv := valid
  hvF := validF
  index := index_Δ
  allF := mem_ΔF
  g := 9
  g1 := 5
  genus := genus_Δ
  genusF := genus_ΔF
  hk := rfl
  hC := by norm_num
  F := F
  sign := sign
  B := 1000
  q := q
  hq := hq
  deg := deg
  Wm := Wm
  c := -6
  hc := by norm_num
  hdegB := by decide
  hW := pivots
  D := 7
  hD := seven_mem
  Q := Q7
  hQ := inert_mem
  hQp := Q7_prime
  hQdeg := Q7_deg
  hkill := Q7_kill

/-- **`C1` fails for `X_Δ(63)`**. -/
theorem not_C1 : ¬ C1 (maskSub m valid) := WIdx2.not_C1 setup (by norm_num)

/-- **`S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(63))`** at every good prime `ℓ`. -/
theorem b_bound (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 63) :
    fullTrace (maskSub m valid) ℓ hg - 2 * cmTraceBound (maskSub m valid) ℓ hg ≤
      fullTrace (maskSub mF validF) ℓ hg :=
  WIdx2.b_bound setup ℓ hg

theorem scan_fails_of_X0
    (hX0 : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 63), ℓ ≤ 37 →
      fullTrace (maskSub mF validF) ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2) :
    ¬ ScanOK 63 (maskSub m valid) :=
  WIdx2.scan_fails_of_X0 setup (by norm_num) printed_mem hX0

end

end Paper60.SFScan.W63

#print axioms Paper60.SFScan.W63.not_C1
#print axioms Paper60.SFScan.W63.b_bound
#print axioms Paper60.SFScan.W63.scan_fails_of_X0
