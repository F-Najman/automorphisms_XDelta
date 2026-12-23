import SFScanRP43Data

/-! # SFScanRP43: the scan of §§7–8 finds no witness on `X₀(43)` (s2, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: `X₀(43)` is one of the 87 curves left by the scan.
We certify the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37`, with the exact traces `S_ℓ = tr(A_ℓ²)` from a basis of `S₂(Γ₀(43))` made of
differences of quaternary theta series (Eichler's basis problem: Eisenstein products do not span the
rank-one part). The basis is the saturated `ℤ`-span `F_i = (1/4) Σ_j M_ij (θ_{j+1} − θ₀)`, which is
Hecke-stable; its coefficients through `q^111` are certified, and `T_ℓ` is checked at the pivot degrees
`[1, 2, 3]`. Branch c) fails by `SFScanDef.not_condC_of_printed`. NOT `¬ Prop41`. -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SFScan.RP43
open Paper60.SectionSeven.Brandt Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta
open Paper60.IndependentWork.GenusEnumeration Paper60.IndependentWork.HeckeInclusion Paper60.RMScan
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open CongruenceSubgroup
open scoped Matrix

noncomputable section

theorem valid : validB 43 0x7fffffffffe = true := by decide +kernel

abbrev Δ := maskSub (N := 43) 0x7fffffffffe valid

theorem genus : Analytic.genus (gammaDelta 43 Δ) = 3 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem all_mem : ∀ u : (ZMod 43)ˣ, u ∈ Δ := by
  intro u
  rw [mem_maskSub]
  revert u
  decide +kernel

def theta (j : Fin 3) : SH (Gamma0 43) := thetaDiff (grams j.succ) (grams 0)

def M : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, 2]

def forms (i : Fin 3) : Space Δ :=
  R.toSpace Δ (((4 : ℂ))⁻¹ • ∑ j, (M i j : ℂ) • theta j)

def qlist : Fin 3 → List ℤ := ![[0, -1, 0, 0, 0, -2, 2, 2, 0, 1, 2, 1, 0, -1, -2, -2, 4, -5, 0, 2, 0, 2, -4, -1, -4, -1, -4, 0, 0, 0, 4, 3, 0, 4, -4, 6, 0, 0, 4, 4, -4, 1, -4, -1, 0, 2, 8, -6, 0, 1, 8, 4, 0, -11, -8, 6, 4, -4, -6, 2, 0, -4, 0, -2, -8, 2, -2, -1, 0, -8, -8, 6, 0, 12, 12, -8, 0, -6, 2, -2, 8, 5, 4, -9, 0, -6, 0, 6, 8, 6, -2, -2, 0, 0, 0, 0, 0, 1, 8, -1, 0, -3, 10, -9, 8, 8, 4, 6, 0, 3, -10, -12], [0, -1, -1, 1, 0, -1, 2, 1, 2, 1, 0, -1, 0, -3, 0, 0, 4, -7, 1, 4, 0, 0, -3, 3, -4, 3, -5, -4, 0, -3, 2, 3, 0, 3, -9, 2, 0, 6, 6, 5, 0, 3, -2, -1, 0, 1, 7, -6, -4, 5, 7, 9, 0, -9, -8, 1, 0, -6, -6, 0, 0, -7, 3, -1, -8, -1, 2, -7, 0, -7, -2, 8, -2, 9, 12, -7, 0, -1, 6, 0, 4, 5, 5, -13, 0, -5, -1, 6, 6, 9, 0, 1, 0, -3, -6, 2, 0, 3, 9, 1, 0, -1, 14, -15, 10, 2, -7, 10, 0, -9, -4, -12], [0, -1, -2, 0, 1, -4, 5, 2, 2, 2, 5, 1, -2, -6, -1, 3, 4, -11, 0, 4, -4, 1, -8, 2, -6, 8, -2, -2, 0, -6, -4, 4, 4, 2, -8, 5, 1, 6, 10, 12, -2, 6, -4, -2, 3, 0, 12, -7, 0, 2, 0, 14, -5, -17, -16, -2, 2, -6, -3, -5, 8, -8, 4, -2, -16, 10, 7, -9, -3, -10, -6, 12, -2, 16, 18, -22, -2, -4, -3, -5, 16, 2, 2, -10, 0, -2, 0, 15, 10, 10, 3, 0, -1, -2, -10, 6, -8, 7, 20, 2, 11, -7, 13, -19, 14, 6, 0, 7, 4, -4, 3, -18]]

def q (i : Fin 3) (n : ℕ) : ℤ := (qlist i).getD n 0

theorem sat : ∀ i : Fin 3, ∀ n : Fin (111 + 1),
    (4 : ℤ) * q i n = ∑ j, M i j * countDiff (grams j.succ) (grams 0) n := by
  decide +kernel

theorem hq (i : Fin 3) (n : ℕ) (hn : n ≤ 111) : coeff Δ n (forms i) = (q i n : ℂ) := by
  rw [forms, R.coeff_toSpace, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, theta, coeffLin_thetaDiff _ _ hn]
  have h := sat i ⟨n, by omega⟩
  have h' : ((4 : ℤ) : ℂ) * (q i n : ℂ) = ∑ j, ((M i j : ℤ) : ℂ) * (countDiff (grams j.succ) (grams 0) n : ℂ) := by
    exact_mod_cast h
  rw [← h']
  push_cast
  field_simp

def degrees : Fin 3 → ℕ := ![1, 2, 3]

def W : Matrix (Fin 3) (Fin 3) ℤ := !![-2, 1, -1; 0, 0, 2; 0, -1, -1]

theorem pivots : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then (2 : ℤ) else 0 := by
  decide +kernel

def A2 : Matrix (Fin 3) (Fin 3) ℤ := !![-2, -1, -1; 2, 2, 5; 0, 0, -2]

/-- `S_2 = 8 ≤ 9 = (2+1)²` on `X₀(43)` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 43) : fullTrace Δ 2 hg = 8 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 2 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A2 (by decide +kernel)
  rw [h]
  have : (A2 * A2).trace = 8 := by decide +kernel
  rw [this]
  norm_num

def A3 : Matrix (Fin 3) (Fin 3) ℤ := !![2, 1, 3; -2, -2, -1; 0, 0, -2]

/-- `S_3 = 8 ≤ 16 = (3+1)²` on `X₀(43)` (exact). -/
theorem trace3 [Fact (Nat.Prime 3)] (hg : ¬ 3 ∣ 43) : fullTrace Δ 3 hg = 8 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 3 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A3 (by decide +kernel)
  rw [h]
  have : (A3 * A3).trace = 8 := by decide +kernel
  rw [this]
  norm_num

def A5 : Matrix (Fin 3) (Fin 3) ℤ := !![4, 1, 5; -2, 0, 3; 0, 0, -4]

/-- `S_5 = 28 ≤ 36 = (5+1)²` on `X₀(43)` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 43) : fullTrace Δ 5 hg = 28 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 5 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A5 (by decide +kernel)
  rw [h]
  have : (A5 * A5).trace = 28 := by decide +kernel
  rw [this]
  norm_num

def A7 : Matrix (Fin 3) (Fin 3) ℤ := !![-4, -1, -3; 2, 0, 1; 0, 0, 0]

/-- `S_7 = 12 ≤ 64 = (7+1)²` on `X₀(43)` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 43) : fullTrace Δ 7 hg = 12 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 7 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A7 (by decide +kernel)
  rw [h]
  have : (A7 * A7).trace = 12 := by decide +kernel
  rw [this]
  norm_num

def A11 : Matrix (Fin 3) (Fin 3) ℤ := !![-5, -2, -6; 4, 3, 2; 0, 0, 3]

/-- `S_11 = 27 ≤ 144 = (11+1)²` on `X₀(43)` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 43) : fullTrace Δ 11 hg = 27 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 11 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A11 (by decide +kernel)
  rw [h]
  have : (A11 * A11).trace = 27 := by decide +kernel
  rw [this]
  norm_num

def A13 : Matrix (Fin 3) (Fin 3) ℤ := !![-3, -2, -1; 4, 5, 12; 0, 0, -5]

/-- `S_13 = 43 ≤ 196 = (13+1)²` on `X₀(43)` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 43) : fullTrace Δ 13 hg = 43 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 13 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A13 (by decide +kernel)
  rw [h]
  have : (A13 * A13).trace = 43 := by decide +kernel
  rw [this]
  norm_num

def A17 : Matrix (Fin 3) (Fin 3) ℤ := !![1, -2, 0; 4, 9, 14; 0, 0, -3]

/-- `S_17 = 75 ≤ 324 = (17+1)²` on `X₀(43)` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 43) : fullTrace Δ 17 hg = 75 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 17 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A17 (by decide +kernel)
  rw [h]
  have : (A17 * A17).trace = 75 := by decide +kernel
  rw [this]
  norm_num

def A19 : Matrix (Fin 3) (Fin 3) ℤ := !![2, 2, 4; -4, -6, -6; 0, 0, -2]

/-- `S_19 = 28 ≤ 400 = (19+1)²` on `X₀(43)` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 43) : fullTrace Δ 19 hg = 28 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 19 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A19 (by decide +kernel)
  rw [h]
  have : (A19 * A19).trace = 28 := by decide +kernel
  rw [this]
  norm_num

def A23 : Matrix (Fin 3) (Fin 3) ℤ := !![9, 4, 9; -8, -7, -10; 0, 0, -1]

/-- `S_23 = 67 ≤ 576 = (23+1)²` on `X₀(43)` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 43) : fullTrace Δ 23 hg = 67 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 23 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A23 (by decide +kernel)
  rw [h]
  have : (A23 * A23).trace = 67 := by decide +kernel
  rw [this]
  norm_num

def A29 : Matrix (Fin 3) (Fin 3) ℤ := !![-6, -3, -3; 6, 6, 15; 0, 0, -6]

/-- `S_29 = 72 ≤ 900 = (29+1)²` on `X₀(43)` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 43) : fullTrace Δ 29 hg = 72 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 29 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A29 (by decide +kernel)
  rw [h]
  have : (A29 * A29).trace = 72 := by decide +kernel
  rw [this]
  norm_num

def A31 : Matrix (Fin 3) (Fin 3) ℤ := !![-3, 0, -1; 0, -3, -2; 0, 0, -1]

/-- `S_31 = 19 ≤ 1024 = (31+1)²` on `X₀(43)` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 43) : fullTrace Δ 31 hg = 19 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 31 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A31 (by decide +kernel)
  rw [h]
  have : (A31 * A31).trace = 19 := by decide +kernel
  rw [this]
  norm_num

def A37 : Matrix (Fin 3) (Fin 3) ℤ := !![12, 6, 12; -12, -12, -18; 0, 0, 0]

/-- `S_37 = 144 ≤ 1444 = (37+1)²` on `X₀(43)` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 43) : fullTrace Δ 37 hg = 144 := by
  have h := R.x0_fullTrace (K := 111) Δ all_mem 37 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (2 : ℤ) ≠ 0) pivots A37 (by decide +kernel)
  rw [h]
  have : (A37 * A37).trace = 144 := by decide +kernel
  rw [this]
  norm_num

theorem printed_mem : (43, 0x7fffffffffe) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X₀(43)`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 43 Δ := by
  apply Paper60.SFScan.not_scanOK_of_trace_le printed_mem valid
  intro ℓ hℓ hg hl
  interval_cases ℓ
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace2 hg).le.trans (by norm_num)
  · exact (trace3 hg).le.trans (by norm_num)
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
  · exact (trace19 hg).le.trans (by norm_num)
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

end Paper60.SFScan.RP43

#print axioms Paper60.SFScan.RP43.scan_fails
