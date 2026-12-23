import SFScanRP37Data

/-! # SFScanRP37: the scan of §§7–8 finds no witness on `X₀(37)` (s2, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: `X₀(37)` is one of the 87 curves left by the scan.
We certify the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37`, with the exact traces `S_ℓ = tr(A_ℓ²)` from a basis of `S₂(Γ₀(37))` made of
differences of quaternary theta series (Eichler's basis problem: Eisenstein products do not span the
rank-one part). The basis is the saturated `ℤ`-span `F_i = (1/2) Σ_j M_ij (θ_{j+1} − θ₀)`, which is
Hecke-stable; its coefficients through `q^62` are certified, and `T_ℓ` is checked at the pivot degrees
`[1, 2]`. Branch c) fails by `SFScanDef.not_condC_of_printed`. NOT `¬ Prop41`. -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SFScan.RP37
open Paper60.SectionSeven.Brandt Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta
open Paper60.IndependentWork.GenusEnumeration Paper60.IndependentWork.HeckeInclusion Paper60.RMScan
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open CongruenceSubgroup
open scoped Matrix

noncomputable section

theorem valid : validB 37 0x1ffffffffe = true := by decide +kernel

abbrev Δ := maskSub (N := 37) 0x1ffffffffe valid

theorem genus : Analytic.genus (gammaDelta 37 Δ) = 2 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem all_mem : ∀ u : (ZMod 37)ˣ, u ∈ Δ := by
  intro u
  rw [mem_maskSub]
  revert u
  decide +kernel

def theta (j : Fin 2) : SH (Gamma0 37) := thetaDiff (grams j.succ) (grams 0)

def M : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

def forms (i : Fin 2) : Space Δ :=
  R.toSpace Δ (((2 : ℂ))⁻¹ • ∑ j, (M i j : ℂ) • theta j)

def qlist : Fin 2 → List ℤ := ![[0, -1, 0, -1, 2, 0, 0, 1, 0, 2, 0, -3, 2, 4, 0, 0, -4, -6, 0, -2, 0, 1, 0, -6, 0, 5, 0, 5, -2, 6, 0, 4, 0, -3, 0, 0, -4, -1, 0, 4, 0, 9, 0, -8, 6, 0, 0, -3, -4, 6, 0, -6, -8, 3, 0, 0, 0, -2, 0, -12, 0, -8, 0], [0, 0, -1, -2, 2, -1, 3, 0, 0, 4, 2, -4, -2, 1, 1, 3, -4, -3, -6, -1, -2, 2, 5, -2, 0, 2, 2, -2, -2, 6, -6, 0, 4, 6, 0, 1, 4, -1, 0, 5, 0, 0, -3, -3, -2, -6, -2, -6, 4, 0, 1, -3, -6, 2, 9, 5, 0, -1, -6, -2, 6, -8, 4]]

def q (i : Fin 2) (n : ℕ) : ℤ := (qlist i).getD n 0

theorem sat : ∀ i : Fin 2, ∀ n : Fin (62 + 1),
    (2 : ℤ) * q i n = ∑ j, M i j * countDiff (grams j.succ) (grams 0) n := by
  decide +kernel

theorem hq (i : Fin 2) (n : ℕ) (hn : n ≤ 62) : coeff Δ n (forms i) = (q i n : ℂ) := by
  rw [forms, R.coeff_toSpace, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, theta, coeffLin_thetaDiff _ _ hn]
  have h := sat i ⟨n, by omega⟩
  have h' : ((2 : ℤ) : ℂ) * (q i n : ℂ) = ∑ j, ((M i j : ℤ) : ℂ) * (countDiff (grams j.succ) (grams 0) n : ℂ) := by
    exact_mod_cast h
  rw [← h']
  push_cast
  field_simp

def degrees : Fin 2 → ℕ := ![1, 2]

def W : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, -1]

theorem pivots : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then (1 : ℤ) else 0 := by
  decide +kernel

def A2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, -2]

/-- `S_2 = 4 ≤ 9 = (2+1)²` on `X₀(37)` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 37) : fullTrace Δ 2 hg = 4 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 2 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A2 (by decide +kernel)
  rw [h]
  have : (A2 * A2).trace = 4 := by decide +kernel
  rw [this]
  norm_num

def A3 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, -3]

/-- `S_3 = 10 ≤ 16 = (3+1)²` on `X₀(37)` (exact). -/
theorem trace3 [Fact (Nat.Prime 3)] (hg : ¬ 3 ∣ 37) : fullTrace Δ 3 hg = 10 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 3 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A3 (by decide +kernel)
  rw [h]
  have : (A3 * A3).trace = 10 := by decide +kernel
  rw [this]
  norm_num

def A5 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, -2]

/-- `S_5 = 4 ≤ 36 = (5+1)²` on `X₀(37)` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 37) : fullTrace Δ 5 hg = 4 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 5 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A5 (by decide +kernel)
  rw [h]
  have : (A5 * A5).trace = 4 := by decide +kernel
  rw [this]
  norm_num

def A7 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, -1]

/-- `S_7 = 2 ≤ 64 = (7+1)²` on `X₀(37)` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 37) : fullTrace Δ 7 hg = 2 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 7 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A7 (by decide +kernel)
  rw [h]
  have : (A7 * A7).trace = 2 := by decide +kernel
  rw [this]
  norm_num

def A11 : Matrix (Fin 2) (Fin 2) ℤ := !![3, 4; 0, -5]

/-- `S_11 = 34 ≤ 144 = (11+1)²` on `X₀(37)` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 37) : fullTrace Δ 11 hg = 34 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 11 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A11 (by decide +kernel)
  rw [h]
  have : (A11 * A11).trace = 34 := by decide +kernel
  rw [this]
  norm_num

def A13 : Matrix (Fin 2) (Fin 2) ℤ := !![-4, -1; 0, -2]

/-- `S_13 = 20 ≤ 196 = (13+1)²` on `X₀(37)` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 37) : fullTrace Δ 13 hg = 20 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 13 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A13 (by decide +kernel)
  rw [h]
  have : (A13 * A13).trace = 20 := by decide +kernel
  rw [this]
  norm_num

def A17 : Matrix (Fin 2) (Fin 2) ℤ := !![6, 3; 0, 0]

/-- `S_17 = 36 ≤ 324 = (17+1)²` on `X₀(37)` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 37) : fullTrace Δ 17 hg = 36 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 17 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A17 (by decide +kernel)
  rw [h]
  have : (A17 * A17).trace = 36 := by decide +kernel
  rw [this]
  norm_num

def A19 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 0]

/-- `S_19 = 4 ≤ 400 = (19+1)²` on `X₀(37)` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 37) : fullTrace Δ 19 hg = 4 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 19 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A19 (by decide +kernel)
  rw [h]
  have : (A19 * A19).trace = 4 := by decide +kernel
  rw [this]
  norm_num

def A23 : Matrix (Fin 2) (Fin 2) ℤ := !![6, 2; 0, 2]

/-- `S_23 = 40 ≤ 576 = (23+1)²` on `X₀(37)` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 37) : fullTrace Δ 23 hg = 40 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 23 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A23 (by decide +kernel)
  rw [h]
  have : (A23 * A23).trace = 40 := by decide +kernel
  rw [this]
  norm_num

def A29 : Matrix (Fin 2) (Fin 2) ℤ := !![-6, -6; 0, 6]

/-- `S_29 = 72 ≤ 900 = (29+1)²` on `X₀(37)` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 37) : fullTrace Δ 29 hg = 72 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 29 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A29 (by decide +kernel)
  rw [h]
  have : (A29 * A29).trace = 72 := by decide +kernel
  rw [this]
  norm_num

def A31 : Matrix (Fin 2) (Fin 2) ℤ := !![-4, 0; 0, -4]

/-- `S_31 = 32 ≤ 1024 = (31+1)²` on `X₀(37)` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 37) : fullTrace Δ 31 hg = 32 := by
  have h := R.x0_fullTrace (K := 62) Δ all_mem 31 hg forms (by rw [genus]) q hq degrees
    (by decide) W (by decide : (1 : ℤ) ≠ 0) pivots A31 (by decide +kernel)
  rw [h]
  have : (A31 * A31).trace = 32 := by decide +kernel
  rw [this]
  norm_num

theorem printed_mem : (37, 0x1ffffffffe) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X₀(37)`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 37 Δ := by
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
  · exact absurd (by norm_num) hg

end

end Paper60.SFScan.RP37

#print axioms Paper60.SFScan.RP37.scan_fails
