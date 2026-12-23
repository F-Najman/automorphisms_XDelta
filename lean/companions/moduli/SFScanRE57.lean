import SFScanRE57Data

/-! # SFScanRE57: the scan of §§7–8 finds no witness on `X₀(57)` (s2, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: `X₀(57)` is one of the 87 curves left by the scan.
We certify the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37`, with the exact traces `S_ℓ = tr(A_ℓ²)` from a basis of `S₂(Γ₀(57))` made of
differences of theta series of Eichler-order lattices (`OpusBases.X57.Data`; Eisenstein products do not
span the rank-one part). The basis is the saturated `ℤ`-span `F_i = (1/6) Σ_j M_ij (θ_{j+1} − θ₀)`, which is
Hecke-stable; its coefficients through `q^185` are certified, and `T_ℓ` is checked at the pivot degrees
`[1, 2, 3, 4, 5]`. Branch c) fails by `SFScanDef.not_condC_of_printed`. NOT `¬ Prop41`. -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SFScan.RE57
open Paper60.SectionSeven.Brandt Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta
open Paper60.IndependentWork.GenusEnumeration Paper60.IndependentWork.HeckeInclusion Paper60.RMScan
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open CongruenceSubgroup
open scoped Matrix

noncomputable section

theorem valid : validB 57 0x1b6db2db6d36db6 = true := by decide +kernel

abbrev Δ := maskSub (N := 57) 0x1b6db2db6d36db6 valid

theorem genus : Analytic.genus (gammaDelta 57 Δ) = 5 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem all_mem : ∀ u : (ZMod 57)ˣ, u ∈ Δ := by
  intro u
  rw [mem_maskSub]
  revert u
  decide +kernel

def theta (j : Fin 5) : SH (Gamma0 57) := thetaDiffL (grams j.succ) (grams 0) (isos j)

def M : Matrix (Fin 5) (Fin 5) ℤ := !![3, 0, 0, 0, 0; 0, 3, 0, 0, 0; 0, 0, 3, 0, 0; 0, 0, 0, 3, 0; -2, -1, -1, 0, 1]

def forms (i : Fin 5) : Space Δ :=
  R.toSpace Δ (((6 : ℂ))⁻¹ • ∑ j, (M i j : ℂ) • theta j)

def qlist : Fin 5 → List ℤ := ![[0, -1, 1, 3, 0, 0, -1, 3, 0, -4, -3, -2, -4, 1, -5, 6, 0, 2, 1, 0, 6, -5, 1, 2, 0, -4, 2, 0, 4, -2, 3, 5, -4, 8, -1, -6, 6, -1, -1, -9, 0, 3, 5, 1, 2, -9, -4, 6, 8, -6, 4, -8, -6, -11, -1, -3, 0, 2, -2, 7, -18, 1, -6, 6, 8, 9, -1, -2, -2, -2, 15, 3, 0, 9, 0, 12, 2, 4, -2, -12, -12, 11, 0, -12, 0, 3, -1, 14, 0, -3, -3, 3, 4, -13, -9, -3, 4, 1, 18, -11, 0, -4, 1, -6, 0, 0, 10, 6, 2, 6, -3, 5, -8, -4, 1, -6, 8, 13, -8, -4, 0, 6, -1, -15, 2, 0, -5, 0, 0, -3, -6, 4, -14, -2, 8, -3, 0, 6, 4, 13, -18, -12, -12, 5, -12, -12, -11, -6, 2, 0, -4, 5, 0, 11, -5, -3, 22, 2, 16, 35, 12, -10, 1, -10, -6, 21, 12, 4, 0, 3, 3, -3, 0, 6, 2, 12, -4, -19, -6, 18, 24, 6, -10, -3, 0, -3], [0, -1, 1, 1, 0, -1, 0, 1, 0, -1, -1, -1, -2, 3, -1, 2, 0, 1, 1, 0, 4, -3, -1, 0, 0, -2, -2, -2, 0, 0, 2, 3, -4, 4, 1, -3, 0, -3, -1, -2, 0, 5, 4, 1, 4, -1, 0, 3, 4, -2, 0, -4, -2, -7, 0, -3, 0, 1, -6, 5, -8, -1, -2, 1, 8, 9, -2, -2, -4, -2, 9, -3, 0, 9, 4, 6, 2, 5, -4, -8, -8, 5, -4, -10, -2, 3, -1, 8, 0, -7, -1, 5, 0, -6, -3, -2, 0, -1, 10, -1, 4, -4, 2, -10, 0, 0, 2, 8, 4, 2, -3, 0, 0, -2, 0, -4, 12, 3, -4, -5, 0, 4, 3, -4, -2, 3, -1, 0, 0, -1, -6, 9, -4, 0, 8, -7, 0, 3, 4, 11, -12, -6, 0, 1, 0, -8, -11, -2, -2, -9, -4, 7, 0, 1, -7, 1, 12, -2, 8, 16, 4, -8, 1, -6, -2, 9, 8, 2, 0, -5, 3, 0, 0, 4, -4, 10, -8, -8, 2, 16, 4, 2, -14, -3, 0, -5], [0, -1, 0, 1, 1, 0, -1, 2, 1, -1, -1, -2, -1, -1, -3, 3, -1, 4, 0, 0, 4, -2, 1, 0, 1, -3, 0, -2, 2, -4, 2, 1, -3, 3, 1, -2, 1, 3, 0, -6, -2, 3, 2, 2, 2, 0, -4, 0, 3, 1, 3, -1, -4, -7, -1, -4, 0, 1, 0, 9, -8, 2, -6, 2, 3, 11, 0, 2, -4, -2, 7, 1, 1, 2, 2, 5, 1, 2, -2, -8, -10, 5, 2, -14, 0, 0, 1, 4, 0, -3, -1, -1, 4, -8, -9, -3, 1, -5, 11, -2, 1, 0, 2, -8, 6, 1, 8, 6, 5, 12, -1, 6, -4, -6, 1, 0, 6, -1, 0, -2, -2, 7, -1, -6, 2, -4, -3, 2, 1, 0, 2, 2, -6, -1, 4, -6, -6, -2, 0, 8, -10, -9, -8, 7, -1, -10, -7, 1, 0, -6, -1, 7, -1, 4, -1, 7, 10, -2, 8, 16, 10, -4, 0, -10, -8, 8, 0, 0, 0, -5, -3, 0, -2, 16, 2, 6, -4, -4, -4, 14, 4, -2, -2, 0, 4, -9], [0, -1, 1, 0, -1, 2, -1, 2, 1, -1, -2, 0, 1, -2, -4, -1, 3, 2, 1, 1, 2, -3, 0, 0, 1, -1, -2, 0, 4, 2, 4, 0, -7, 1, 2, -8, -1, 2, -1, 0, -2, 2, 6, 2, 0, 2, -4, 0, -1, -7, 3, 1, 2, -2, -1, 2, 0, 0, -6, 8, -4, 0, -8, 2, 3, 8, -2, -4, -2, -4, 16, 4, 1, 4, 6, 3, 1, 4, -6, -8, -6, -1, -2, -12, -6, -6, 0, 0, 0, 2, -2, 8, 4, -6, -12, -2, 1, 2, 21, 0, -3, 2, 4, -4, 6, 7, 10, -4, 1, -2, -4, 2, -8, -2, 1, -4, 6, -2, -4, -4, -2, 9, 2, 2, 8, -4, -4, 4, 1, 1, -4, -4, 2, -2, 12, -1, -6, -2, 4, 6, -16, -9, -8, -4, 3, 0, -18, 11, -6, 6, -5, 4, -1, 2, -8, -4, 6, 10, 16, 8, 14, -12, 1, 4, 2, -1, 8, -16, 0, -7, 0, 1, 0, 2, -2, 12, 0, 0, -2, 12, 2, 2, -16, -1, 4, -8], [0, 1, -1, -2, 0, 0, 1, -3, 0, 2, 3, 2, 2, -1, 5, -3, 0, -2, -1, 0, -6, 4, -1, -2, 0, 4, -2, 1, -4, 2, -3, -5, 4, -5, 1, 6, -2, 1, 1, 5, 0, -3, -5, -1, -2, 3, 4, -6, -4, 6, -4, 5, 6, 11, 1, 3, 0, -1, 2, -7, 12, -1, 6, -4, -8, -9, 1, 2, 2, 2, -15, -3, 0, -9, 0, -8, -2, -4, 2, 12, 12, -7, 0, 12, 2, -3, 1, -8, 0, 3, 3, -3, -4, 9, 9, 3, -4, -1, -18, 5, 0, 4, -1, 6, 0, -3, -10, -6, -4, -6, 3, -3, 8, 4, -1, 6, -8, -5, 8, 4, 0, -6, 1, 9, -2, 0, 5, 0, 0, 2, 6, -4, 8, 2, -8, 6, 0, -6, -4, -13, 18, 9, 12, -5, 4, 12, 11, 0, -2, 0, 4, -5, 0, -5, 5, 3, -14, -2, -16, -23, -12, 10, -1, 10, 6, -12, -12, -4, 0, -3, -3, 1, 0, -6, -2, -12, 4, 13, 6, -18, -12, -6, 10, 2, 0, 3]]

def q (i : Fin 5) (n : ℕ) : ℤ := (qlist i).getD n 0

theorem sat : ∀ i : Fin 5, ∀ n : Fin (185 + 1),
    (6 : ℤ) * q i n = ∑ j, M i j * countDiffL (grams j.succ) (grams 0) n := by
  decide +kernel

theorem hq (i : Fin 5) (n : ℕ) (hn : n ≤ 185) : coeff Δ n (forms i) = (q i n : ℂ) := by
  rw [forms, R.coeff_toSpace, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, theta, coeffLin_thetaDiffL _ _ _ hn]
  have h := sat i ⟨n, by omega⟩
  have h' : ((6 : ℤ) : ℂ) * (q i n : ℂ) = ∑ j, ((M i j : ℤ) : ℂ) * (countDiffL (grams j.succ) (grams 0) n : ℂ) := by
    exact_mod_cast h
  rw [← h']
  push_cast
  field_simp

def degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]

def W : Matrix (Fin 5) (Fin 5) ℤ := !![-3, -5, 1, -4, -1; -2, -2, 0, -2, -1; -1, -1, 0, 0, 0; -1, -1, 0, -1, 0; -6, -9, 1, -7, -2]

theorem pivots : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then (1 : ℤ) else 0 := by
  decide +kernel

def A2 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 0, 1, 1, -1; 1, -1, 1, 0, -1; 1, 1, 1, 2, -1; -1, -1, 0, -1, 1; 3, 0, 3, 3, -3]

/-- `S_2 = 9 ≤ 9 = (2+1)²` on `X₀(57)` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 57) : fullTrace Δ 2 hg = 9 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 2 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A2 (by decide +kernel)
  rw [h]
  have : (A2 * A2).trace = 9 := by decide +kernel
  rw [this]
  norm_num

def A5 : Matrix (Fin 5) (Fin 5) ℤ := !![6, 1, 0, 1, -3; 3, 3, 2, 2, -3; 3, 2, 1, 0, -3; -3, -2, -3, -2, 3; 9, 3, 0, 3, -6]

/-- `S_5 = 32 ≤ 36 = (5+1)²` on `X₀(57)` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 57) : fullTrace Δ 5 hg = 32 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 5 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A5 (by decide +kernel)
  rw [h]
  have : (A5 * A5).trace = 32 := by decide +kernel
  rw [this]
  norm_num

def A7 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 2, 1, 3, -2; 2, 3, 0, 4, -2; 2, 0, 1, 2, -2; -2, 0, -1, -2, 2; 6, 6, 3, 9, -7]

/-- `S_7 = 36 ≤ 64 = (7+1)²` on `X₀(57)` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 57) : fullTrace Δ 7 hg = 36 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 7 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A7 (by decide +kernel)
  rw [h]
  have : (A7 * A7).trace = 36 := by decide +kernel
  rw [this]
  norm_num

def A11 : Matrix (Fin 5) (Fin 5) ℤ := !![4, -1, 0, -1, -1; 1, -1, 2, -2, -1; 1, 2, 1, 0, -1; -1, -2, -1, 0, 1; 3, -3, 0, -3, 0]

/-- `S_11 = 28 ≤ 144 = (11+1)²` on `X₀(57)` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 57) : fullTrace Δ 11 hg = 28 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 11 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A11 (by decide +kernel)
  rw [h]
  have : (A11 * A11).trace = 28 := by decide +kernel
  rw [this]
  norm_num

def A13 : Matrix (Fin 5) (Fin 5) ℤ := !![-7, -2, 2, 0, 3; -3, -7, -1, -4, 3; -3, -1, 1, 4, 3; 3, 1, 5, 2, -3; -9, -6, 6, 0, 5]

/-- `S_13 = 108 ≤ 196 = (13+1)²` on `X₀(57)` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 57) : fullTrace Δ 13 hg = 108 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 13 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A13 (by decide +kernel)
  rw [h]
  have : (A13 * A13).trace = 108 := by decide +kernel
  rw [this]
  norm_num

def A17 : Matrix (Fin 5) (Fin 5) ℤ := !![-4, 1, -2, -1, 1; -1, 1, -2, 2, 1; -1, -2, -5, -4, 1; 1, 2, -1, -2, -1; -3, 3, -6, -3, 0]

/-- `S_17 = 64 ≤ 324 = (17+1)²` on `X₀(57)` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 57) : fullTrace Δ 17 hg = 64 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 17 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A17 (by decide +kernel)
  rw [h]
  have : (A17 * A17).trace = 64 := by decide +kernel
  rw [this]
  norm_num

def A23 : Matrix (Fin 5) (Fin 5) ℤ := !![2, 2, 2, 4, -2; 2, 4, 0, 4, -2; 2, 0, 4, 4, -2; -2, 0, 0, 0, 2; 6, 6, 6, 12, -6]

/-- `S_23 = 48 ≤ 576 = (23+1)²` on `X₀(57)` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 57) : fullTrace Δ 23 hg = 48 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 23 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A23 (by decide +kernel)
  rw [h]
  have : (A23 * A23).trace = 48 := by decide +kernel
  rw [this]
  norm_num

def A29 : Matrix (Fin 5) (Fin 5) ℤ := !![10, -2, 2, 0, -4; 4, -4, 6, -4, -4; 4, 6, 4, 4, -4; -4, -6, -2, -2, 4; 12, -6, 6, 0, -6]

/-- `S_29 = 180 ≤ 900 = (29+1)²` on `X₀(57)` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 57) : fullTrace Δ 29 hg = 180 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 29 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A29 (by decide +kernel)
  rw [h]
  have : (A29 * A29).trace = 180 := by decide +kernel
  rw [this]
  norm_num

def A31 : Matrix (Fin 5) (Fin 5) ℤ := !![-3, 2, 4, 6, -1; 1, 1, -1, 4, -1; 1, -1, 5, 8, -1; -1, 1, 3, 0, 1; 3, 6, 12, 18, -7]

/-- `S_31 = 136 ≤ 1024 = (31+1)²` on `X₀(57)` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 57) : fullTrace Δ 31 hg = 136 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 31 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A31 (by decide +kernel)
  rw [h]
  have : (A31 * A31).trace = 136 := by decide +kernel
  rw [this]
  norm_num

def A37 : Matrix (Fin 5) (Fin 5) ℤ := !![3, 2, -4, -2, -1; 1, 7, -1, 4, -1; 1, -1, -5, -8, -1; -1, 1, -5, -2, 1; 3, 6, -12, -6, -1]

/-- `S_37 = 172 ≤ 1444 = (37+1)²` on `X₀(57)` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 57) : fullTrace Δ 37 hg = 172 := by
  have h := R.x0_fullTrace (K := 185) Δ all_mem 37 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A37 (by decide +kernel)
  rw [h]
  have : (A37 * A37).trace = 172 := by decide +kernel
  rw [this]
  norm_num

theorem printed_mem : (57, 0x1b6db2db6d36db6) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X₀(57)`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 57 Δ := by
  apply Paper60.SFScan.not_scanOK_of_trace_le printed_mem valid
  intro ℓ hℓ hg hl
  interval_cases ℓ
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace2 hg).le.trans (by norm_num)
  · exact absurd (by norm_num) hg
  · exact absurd hℓ.out (by norm_num)
  · exact (trace5 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace7 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace11 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace13 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace17 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd (by norm_num) hg
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace23 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace29 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace31 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace37 hg).le.trans (by norm_num)

end

end Paper60.SFScan.RE57

#print axioms Paper60.SFScan.RE57.scan_fails
