import SFScanDef
import SectionEightEta
import CheckScanPerDelta
import SFScanWJet

/-! # SFScanW45 · the bounded scan fails on `X_Δ(45)`, `Δ` of index 2, genus 5 (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Printed curve `(45, 0x1204a4094812)`
(Table 1, row 20; `Δ = ⟨−1, 34, 44⟩`, the units `≡ ±1 mod 5`), one of the 12 printed curves with
`C1` false. Δ^⊥ = {1, χ} with `χ = (·/5)`, `g = 5 = 3 + 2` (`X₀(45)` has genus 3).

* `S₂(45, χ)` is spanned by the eta products `u = η₃³η₁₅`, `v = η₃η₁₅³` (Row45): they have
  character `χ` (`diamond_form`), are independent, and `dim S₂(45, χ) ≤ 5 − 3` (`Scan.genus_sum`).
* For the eleven-prime-free field `ℚ(√−15)` (`15 ∈ discSet 45`), the inert good primes `q ≤ 60` are
  `7, 11, 13, 29, 37, 41, 43, 59`, and `T_q u = T_q v = 0`: `T_q` preserves the line pair and
  `a_q`, `a_{2q}` of `u, v` vanish (jets through degree 118, `SFScanWJet`). Hence
  `W_χ = S₂(45, χ)` (`actual_le_scan`).
* `¬ C1`: `gW ≥ dim W_χ = 2` and `2·2 ≥ 5 − 1`.
* For every good `ℓ`, `S_ℓ − 2 SW_ℓ ≤ tr(⟨ℓ⟩⁻¹T_ℓ² | S₂(Γ₀(45)))` (`b_bound`), the `S_ℓ` of
  `X₀(45)` (the full mask `0x1a65b4cb6996`).
* `scan_fails_of_X0`: if `S_ℓ(X₀(45)) ≤ (ℓ+1)²` at every good `ℓ ≤ 37` (s1's `X0L45`), the scan does
  not report OK for `X_Δ(45)` (bounded failure; NOT `¬ Prop41`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Paper60.SFScan.W45

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.IndependentWork.HeckeInclusion Paper60.CMBridgeWork.DimensionBridge Paper60.RMScan
open CongruenceSubgroup TauCeti HeckeRing.GL2 Paper60.SectionSeven
open scoped Classical

noncomputable section

instance : FiniteDimensional ℂ (S1 45) := finiteDimensional_SH

/-! ### The curve -/

/-- `Δ = ⟨−1, 34, 44⟩ ⊂ (ℤ/45)ˣ` as a residue mask (`0x1204a4094812`). -/
def m : ℕ := 19811141240850

theorem valid : validB 45 m = true := by decide +kernel

abbrev Δ : Subgroup (ZMod 45)ˣ := maskSub m valid

theorem printed_mem : (45, m) ∈ printed := by decide +kernel

/-- The full mask (`X₀(45)`, `0x1a65b4cb6996`). -/
def mF : ℕ := 29024127248790

theorem validF : validB 45 mF = true := by decide +kernel

abbrev ΔF : Subgroup (ZMod 45)ˣ := maskSub mF validF

theorem genus_Δ : Analytic.genus (gammaDelta 45 Δ) = 5 := by
  have h := twelve_mul_genus_maskSub (N := 45) m valid
  rw [show sizeB 45 m = 12 by decide +kernel, show e2B 45 m = 0 by decide +kernel,
    show e3B 45 m = 0 by decide +kernel, show cuspB 45 m 12 = 16 by decide +kernel,
    show psiB 45 = 72 by decide +kernel, show Nat.totient 45 = 24 by decide +kernel] at h
  generalize Analytic.genus (gammaDelta 45 Δ) = x at h ⊢
  omega

theorem genus_ΔF : Analytic.genus (gammaDelta 45 ΔF) = 3 := by
  have h := twelve_mul_genus_maskSub (N := 45) mF validF
  rw [show sizeB 45 mF = 24 by decide +kernel, show e2B 45 mF = 0 by decide +kernel,
    show e3B 45 mF = 0 by decide +kernel, show cuspB 45 mF 24 = 8 by decide +kernel,
    show psiB 45 = 72 by decide +kernel, show Nat.totient 45 = 24 by decide +kernel] at h
  generalize Analytic.genus (gammaDelta 45 ΔF) = x at h ⊢
  omega

theorem index_Δ : Δ.index = 2 := by
  rw [index_maskSub, show sizeB 45 m = 12 by decide +kernel,
    show Nat.totient 45 = 24 by decide +kernel]

theorem mem_ΔF (u : (ZMod 45)ˣ) : u ∈ ΔF := by
  rw [mem_maskSub]
  have key : ∀ a : ZMod 45, IsUnit a → (mF : ℕ).testBit a.val = true := by
    intro a ha
    have hc := (ZMod.isUnit_iff_coprime a.val 45).mp (by rwa [ZMod.natCast_zmod_val])
    revert hc
    revert a
    decide +kernel
  exact key _ u.isUnit

/-! ### Characters trivial on `Δ` -/

theorem trivial_on {χ : deltaCharacters Δ} {u : (ZMod 45)ˣ} (hu : u ∈ Δ) : χ.val u = 1 :=
  (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property u hu

/-- A nontrivial character trivial on `Δ` (index 2) is `−1` off `Δ`. -/
theorem off_Δ {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) {u : (ZMod 45)ˣ} (hu : u ∉ Δ) :
    ((χ.val u : ℂˣ) : ℂ) = -1 := by
  have hsq : ((χ.val u : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, trivial_on (Subgroup.sq_mem_of_index_two index_Δ u),
      Units.val_one]
  have hne : ((χ.val u : ℂˣ) : ℂ) ≠ 1 := by
    intro h1
    apply hχ
    ext e
    by_cases he : e ∈ Δ
    · rw [trivial_on he]; rfl
    · have hm : u⁻¹ * e ∈ Δ :=
        (Subgroup.mul_mem_iff_of_index_two index_Δ).mpr
          ⟨fun h ↦ absurd (inv_inv u ▸ Δ.inv_mem h) hu, fun h ↦ absurd h he⟩
      have h2 : χ.val e = χ.val u := by
        conv_lhs => rw [show e = u * (u⁻¹ * e) by group]
        rw [map_mul, trivial_on hm, mul_one]
      rw [h2, MonoidHom.one_apply, Units.val_one]
      exact h1
  have hmul : ((χ.val u : ℂˣ) : ℂ) * ((χ.val u : ℂˣ) : ℂ) = 1 := by rw [← sq]; exact hsq
  rcases mul_self_eq_one_iff.mp hmul with h | h
  · exact absurd h hne
  · exact h

theorem one_mem_delta : (1 : (ZMod 45)ˣ →* ℂˣ) ∈ deltaCharacters Δ := one_mem _

/-! ### The eta products `u = η₃³η₁₅`, `v = η₃η₁₅³` -/

def rU (d : ℕ) : ℤ :=
  match d with
  | 3 => 3
  | 15 => 1
  | _ => 0

def rV (d : ℕ) : ℤ :=
  match d with
  | 3 => 1
  | 15 => 3
  | _ => 0

theorem dataU : Data 45 m rU 1 where
  weight := by decide +kernel
  first := by decide +kernel
  second := by decide +kernel
  positive := fun d hd ↦ (show ∀ d : Fin (45 + 1), d.val ∈ (45 : ℕ).divisors →
      0 < TauCeti.ModularForm.etaQuotientOrder 45 rU d.val by decide +kernel)
    ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hd))⟩ hd
  character := by decide +kernel

theorem dataV : Data 45 m rV 2 where
  weight := by decide +kernel
  first := by decide +kernel
  second := by decide +kernel
  positive := fun d hd ↦ (show ∀ d : Fin (45 + 1), d.val ∈ (45 : ℕ).divisors →
      0 < TauCeti.ModularForm.etaQuotientOrder 45 rV d.val by decide +kernel)
    ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hd))⟩ hd
  character := by decide +kernel

/-- `u` and `v` as elements of `S₂(Γ_Δ(45))`. -/
def U : Space Δ := form valid dataU
def V : Space Δ := form valid dataV

def ds : List ℕ := [1, 3, 5, 9, 15, 45]

theorem ds_toFinset : ds.toFinset = (45 : ℕ).divisors := by decide
theorem ds_nodup : ds.Nodup := by decide

def jU : List ℤ := WJet.etaJet ds rU 1
def jV : List ℤ := WJet.etaJet ds rV 2

theorem chkU : Paper60.IndependentWork.Eta105Closure.chk (WJet.stepsFor ds rU)
    (Paper60.IndependentWork.Eta105Closure.mono 1) = true := by decide +kernel

theorem chkV : Paper60.IndependentWork.Eta105Closure.chk (WJet.stepsFor ds rV)
    (Paper60.IndependentWork.Eta105Closure.mono 2) = true := by decide +kernel

theorem coeffU (n : ℕ) (hn : n < 358) : coeff Δ n U = ((jU.getD n 0 : ℤ) : ℂ) := by
  rw [U, coeff_form, WJet.coeff_etaJet ds rU 1 ds_toFinset ds_nodup chkU n hn]
  rfl

theorem coeffV (n : ℕ) (hn : n < 358) : coeff Δ n V = ((jV.getD n 0 : ℤ) : ℂ) := by
  rw [V, coeff_form, WJet.coeff_etaJet ds rV 2 ds_toFinset ds_nodup chkV n hn]
  rfl

/-- The inert good primes `q ≤ 60` for `ℚ(√−15)` at level 45. -/
def Q15 : List ℕ := [7, 11, 13, 29, 37, 41, 43, 59]

/-- **The jets**: `u = q + …`, `v = q² + …`, and `a_q = a_{2q} = 0` for `q ∈ Q15`. -/
theorem jet_check :
    jU.getD 1 0 = 1 ∧ jU.getD 2 0 = 0 ∧ jV.getD 1 0 = 0 ∧ jV.getD 2 0 = 1 ∧
    ∀ q ∈ Q15, jU.getD q 0 = 0 ∧ jU.getD (q * 2) 0 = 0 ∧ jV.getD q 0 = 0 ∧
      jV.getD (q * 2) 0 = 0 := by
  decide +kernel

theorem inert_mem (q : {q : ℕ // q.Prime ∧ Nat.Coprime q 45}) (hq : q ∈ inertPrimes 45 15) :
    q.val ∈ Q15 := by
  obtain ⟨hle, hk⟩ := mem_inertPrimes.mp hq
  have key : ∀ q : Fin 61, q.val.Prime → Nat.Coprime q.val 45 →
      kroneckerSym (-((15 : ℕ) : ℤ)) q.val = -1 → q.val ∈ Q15 := by
    decide +kernel
  exact key ⟨q.val, by omega⟩ q.property.1 q.property.2 hk

theorem fifteen_mem : 15 ∈ discSet 45 := by
  rw [mem_discSet]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [show (-((15 : ℕ) : ℤ)) = 4 * (-4) + 1 by norm_num, Int.isFundamentalDiscr_four_mul_add_one,
    ← Int.squarefree_natAbs]
  exact (Nat.squarefree_mul_iff.mpr ⟨by norm_num, Nat.prime_three.squarefree,
    Nat.prime_five.squarefree⟩ : Squarefree (3 * 5))

/-! ### `S₂(45, χ)` for the nontrivial `χ ∈ Δ^⊥` -/

abbrev h1 : Gamma1 45 ≤ gammaDelta 45 Δ := gamma1_le_gammaDelta 45 Δ
abbrev h0 : gammaDelta 45 Δ ≤ Gamma0 45 := gammaDelta_le_gamma0 45 Δ

def RU : S1 45 := resH h1 U
def RV : S1 45 := resH h1 V

theorem charValue_U : ∀ d : Fin 45, Nat.Coprime d 45 →
    charValue 45 rU d.val = if m.testBit d.val then 1 else -1 := by decide +kernel

theorem charValue_V : ∀ d : Fin 45, Nat.Coprime d 45 →
    charValue 45 rV d.val = if m.testBit d.val then 1 else -1 := by decide +kernel

theorem char_eq {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) (d : (ZMod 45)ˣ) :
    ((if m.testBit (d : ZMod 45).val then 1 else -1 : ℤ) : ℂ) = ((χ.val d : ℂˣ) : ℂ) := by
  by_cases hd : d ∈ Δ
  · rw [if_pos (mem_maskSub.mp hd), trivial_on hd]; simp
  · rw [if_neg (fun h ↦ hd (mem_maskSub.mpr h)), off_Δ hχ hd]; simp

theorem diamond_RU {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) (d : (ZMod 45)ˣ) :
    diamondOpCusp 2 d RU = ((χ.val d : ℂˣ) : ℂ) • RU := by
  rw [RU, ← resH_diamondH h1 h0, show diamondH h1 h0 d U = diamond Δ d U from rfl, U,
    diamond_form, map_smul, ← char_eq hχ d,
    charValue_U ⟨(d : ZMod 45).val, ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime d)]

theorem diamond_RV {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) (d : (ZMod 45)ˣ) :
    diamondOpCusp 2 d RV = ((χ.val d : ℂˣ) : ℂ) • RV := by
  rw [RV, ← resH_diamondH h1 h0, show diamondH h1 h0 d V = diamond Δ d V from rfl, V,
    diamond_form, map_smul, ← char_eq hχ d,
    charValue_V ⟨(d : ZMod 45).val, ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime d)]

theorem RU_mem {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) : RU ∈ actualSpace 45 χ.val :=
  (mem_cuspFormCharSpace_iff 2 _ _).mpr fun d ↦ by
    rw [diamondOpCuspHom_apply]; exact diamond_RU hχ d

theorem RV_mem {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) : RV ∈ actualSpace 45 χ.val :=
  (mem_cuspFormCharSpace_iff 2 _ _).mpr fun d ↦ by
    rw [diamondOpCuspHom_apply]; exact diamond_RV hχ d

/-- `a • u + b • v` has coefficients `a`, `b` at `1`, `2`. -/
theorem coeff_comb (a b : ℂ) :
    coeff Δ 1 (a • U + b • V) = a ∧ coeff Δ 2 (a • U + b • V) = b := by
  obtain ⟨u1, u2, v1, v2, -⟩ := jet_check
  simp only [map_add, map_smul, smul_eq_mul, coeffU 1 (by norm_num), coeffU 2 (by norm_num),
    coeffV 1 (by norm_num), coeffV 2 (by norm_num), u1, u2, v1, v2]
  norm_num

theorem RUV_independent : LinearIndependent ℂ ![RU, RV] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h' : resH h1 (a • U + b • V) = resH h1 0 := by
    rw [map_add, map_smul, map_smul, map_zero]; exact h
  have hz := resH_injective h1 h'
  obtain ⟨ha, hb⟩ := coeff_comb a b
  rw [hz, map_zero] at ha hb
  exact ⟨ha.symm, hb.symm⟩

/-- The dimension count: `5 = dim S₂(Γ₀(45)) + Σ_{χ ≠ 1} dim S₂(45, χ)` with
`dim S₂(Γ₀(45)) = 3`. -/
theorem finrank_one : Module.finrank ℂ (actualSpace 45 (1 : (ZMod 45)ˣ →* ℂˣ)) = 3 := by
  have h := genus_sum ΔF
  rw [genus_ΔF] at h
  rw [Fintype.sum_eq_single ⟨1, one_mem _⟩] at h
  · exact h.symm
  · intro χ hχ
    exfalso
    apply hχ
    apply Subtype.ext
    ext u
    rw [(CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ ΔF χ.val).mp χ.property u
      (mem_ΔF u)]
    rfl

theorem finrank_le {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) :
    Module.finrank ℂ (actualSpace 45 χ.val) ≤ 2 := by
  have h := genus_sum Δ
  rw [genus_Δ] at h
  have hne : (⟨1, one_mem _⟩ : deltaCharacters Δ) ≠ χ := fun h ↦ hχ (congrArg Subtype.val h).symm
  have hsub : ({⟨1, one_mem _⟩, χ} : Finset (deltaCharacters Δ)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun χ : deltaCharacters Δ ↦ Module.finrank ℂ (actualSpace 45 χ.val))
    (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne, ← h] at hle
  simp only at hle
  rw [finrank_one] at hle
  omega

/-- **`S₂(45, χ) = span(u, v)`** for the nontrivial `χ ∈ Δ^⊥`. -/
theorem actual_eq_span {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) :
    actualSpace 45 χ.val = Submodule.span ℂ (Set.range ![RU, RV]) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact RU_mem hχ
    · exact RV_mem hχ
  · rw [finrank_span_eq_card RUV_independent, Fintype.card_fin]
    exact finrank_le hχ

theorem mem_pair {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) {f : S1 45}
    (hf : f ∈ actualSpace 45 χ.val) : ∃ a b : ℂ, f = resH h1 (a • U + b • V) := by
  rw [actual_eq_span hχ] at hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  refine ⟨c 0, c 1, ?_⟩
  rw [← hc, Fin.sum_univ_two, map_add, map_smul, map_smul]
  rfl

/-- **`T_q` kills `S₂(45, χ)` for the inert primes of `ℚ(√−15)`.** -/
theorem hecke_kill {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) (q : ℕ) (hq : q ∈ Q15) [NeZero q]
    (f : S1 45) (hf : f ∈ actualSpace 45 χ.val) : heckeTCuspNat 2 q f = 0 := by
  have hp : q.Prime := by
    simp only [Q15, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcop : q.Coprime 45 := by
    simp only [Q15, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hq2 : ¬ q ∣ 2 := fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) h
    simp only [Q15, List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hq1 : ¬ q ∣ 1 := fun h ↦ hp.one_lt.ne' (Nat.dvd_one.mp h)
  obtain ⟨-, -, -, -, hj⟩ := jet_check
  obtain ⟨jU1, jU2, jV1, jV2⟩ := hj q hq
  have hq60 : q * 2 < 358 := by
    simp only [Q15, List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  -- `T_q u = 0` and `T_q v = 0` in `S₂(Γ_Δ(45))`
  have kill (F : Space Δ) (hF : resH h1 F ∈ actualSpace 45 χ.val)
      (h1q : coeff Δ q F = 0) (h2q : coeff Δ (q * 2) F = 0) : hecke Δ q F = 0 := by
    have hm : resH h1 (hecke Δ q F) ∈ actualSpace 45 χ.val := by
      rw [show hecke Δ q F = heckeH h1 h0 q F from rfl, resH_heckeH]
      exact heckeTCuspNat_mem_cuspFormCharSpace 2 _ hp hF
    obtain ⟨a, b, hab⟩ := mem_pair hχ hm
    have he := resH_injective h1 hab
    obtain ⟨ha, hb⟩ := coeff_comb a b
    rw [← he, coeff_hecke hp hcop, if_neg hq1, add_zero, mul_one, h1q] at ha
    rw [← he, coeff_hecke hp hcop, if_neg hq2, add_zero, h2q] at hb
    rw [he, ← ha, ← hb, zero_smul, zero_smul, add_zero]
  have kU : hecke Δ q U = 0 := kill U (RU_mem hχ)
    (by rw [coeffU q (by omega), jU1]; simp) (by rw [coeffU _ hq60, jU2]; simp)
  have kV : hecke Δ q V = 0 := kill V (RV_mem hχ)
    (by rw [coeffV q (by omega), jV1]; simp) (by rw [coeffV _ hq60, jV2]; simp)
  obtain ⟨a, b, rfl⟩ := mem_pair hχ hf
  rw [← resH_heckeH h1 h0, map_add, map_smul, map_smul]
  change resH h1 (a • hecke Δ q U + b • hecke Δ q V) = 0
  rw [kU, kV, smul_zero, smul_zero, add_zero, map_zero]

/-- **`W_χ = S₂(45, χ)`** for the nontrivial `χ ∈ Δ^⊥`. -/
theorem actual_le_scan {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) :
    actualSpace 45 χ.val ≤ scanSpace 45 χ.val := by
  intro f hf
  apply Submodule.mem_iSup_of_mem 15
  apply Submodule.mem_iSup_of_mem fifteen_mem
  refine Submodule.mem_inf.mpr ⟨hf, ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro q hq
  have : NeZero q.val := ⟨q.property.1.ne_zero⟩
  exact hecke_kill hχ q.val (inert_mem q hq) f hf

/-! ### `¬ C1` -/

theorem exists_nontrivial : ∃ χ : deltaCharacters Δ, χ.val ≠ 1 := by
  by_contra h
  push Not at h
  have hs := genus_sum Δ
  rw [genus_Δ, Fintype.sum_eq_single ⟨1, one_mem _⟩
    (fun χ hχ ↦ absurd (Subtype.ext (h χ)) hχ)] at hs
  simp only at hs
  rw [finrank_one] at hs
  omega

theorem finrank_scan {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) :
    2 ≤ Module.finrank ℂ (scanSpace 45 χ.val) := by
  have h := Submodule.finrank_mono (actual_le_scan hχ)
  have h2 : Module.finrank ℂ (actualSpace 45 χ.val) = 2 := by
    rw [actual_eq_span hχ, finrank_span_eq_card RUV_independent, Fintype.card_fin]
  omega

/-- **`C1` fails**: `2·gW ≥ g − 1` with `gW ≥ dim W_χ = 2`, `g = 5`. -/
theorem not_C1 : ¬ C1 Δ := by
  obtain ⟨χ, hχ⟩ := exists_nontrivial
  have h2 := finrank_scan hχ
  have hd : Module.finrank ℂ (scanSpace 45 χ.val) ≤ dimensionBound Δ :=
    Finset.single_le_sum (f := fun χ : deltaCharacters Δ ↦ Module.finrank ℂ (scanSpace 45 χ.val))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ χ)
  unfold C1
  rw [genus_Δ]
  push_cast
  omega

/-! ### `S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(45))` -/

theorem trace_nonneg (χ : (ZMod 45)ˣ →* ℂˣ) (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45)
    (W : Submodule ℂ (S1 45)) (hcm : cmSubspace 45 χ ≤ W)
    (hW : ∀ x ∈ W, normOp 45 ℓ hg x ∈ W) :
    0 ≤ (LinearMap.trace ℂ W ((normOp 45 ℓ hg).restrict hW)).re :=
  le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (cm_trace_le 45 χ ℓ hg W hcm hW)

theorem trace_congr {W W' : Submodule ℂ (S1 45)} (h : W = W') (f : Module.End ℂ (S1 45))
    (hW : ∀ x ∈ W, f x ∈ W) (hW' : ∀ x ∈ W', f x ∈ W') :
    LinearMap.trace ℂ W (f.restrict hW) = LinearMap.trace ℂ W' (f.restrict hW') := by
  subst h
  rfl

/-- `t(χ) = Re tr(⟨ℓ⟩⁻¹T_ℓ² | S₂(45, χ))`. -/
abbrev tr (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45) (χ : (ZMod 45)ˣ →* ℂˣ) : ℝ :=
  (LinearMap.trace ℂ (actualSpace 45 χ) ((normOp 45 ℓ hg).restrict
    (normOp_preserves_actual 45 χ ℓ hg))).re

/-- `w(χ) = Re tr(⟨ℓ⟩⁻¹T_ℓ² | W_χ)`. -/
abbrev trW (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45) (χ : (ZMod 45)ˣ →* ℂˣ) : ℝ :=
  (LinearMap.trace ℂ (scanSpace 45 χ) ((normOp 45 ℓ hg).restrict
    (normOp_preserves_scan 45 χ ℓ hg))).re

theorem trW_nonneg (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45) (χ : (ZMod 45)ˣ →* ℂˣ) :
    0 ≤ trW ℓ hg χ :=
  trace_nonneg χ ℓ hg (scanSpace 45 χ) (cmSubspace_le_scanSpace 45 χ)
    (normOp_preserves_scan 45 χ ℓ hg)

theorem tr_nonneg (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45) (χ : (ZMod 45)ˣ →* ℂˣ) :
    0 ≤ tr ℓ hg χ :=
  trace_nonneg χ ℓ hg (actualSpace 45 χ)
    ((cmSubspace_le_scanSpace 45 χ).trans (scanSpace_le_actualSpace 45 χ))
    (normOp_preserves_actual 45 χ ℓ hg)

theorem trW_eq {χ : deltaCharacters Δ} (hχ : χ.val ≠ 1) (ℓ : ℕ) [Fact ℓ.Prime]
    (hg : ¬ ℓ ∣ 45) : trW ℓ hg χ.val = tr ℓ hg χ.val := by
  unfold trW tr
  rw [trace_congr (le_antisymm (scanSpace_le_actualSpace 45 χ.val) (actual_le_scan hχ))
    (normOp 45 ℓ hg) (normOp_preserves_scan 45 χ.val ℓ hg)
    (normOp_preserves_actual 45 χ.val ℓ hg)]

theorem fullTrace_F (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45) :
    fullTrace ΔF ℓ hg = tr ℓ hg 1 := by
  unfold fullTrace
  rw [Fintype.sum_eq_single ⟨1, one_mem _⟩]
  intro χ hχ
  exfalso
  apply hχ
  apply Subtype.ext
  ext u
  rw [(CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ ΔF χ.val).mp χ.property u
    (mem_ΔF u)]
  rfl

/-- **`S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(45))`** at every good prime `ℓ`. -/
theorem b_bound (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45) :
    fullTrace Δ ℓ hg - 2 * cmTraceBound Δ ℓ hg ≤ fullTrace ΔF ℓ hg := by
  rw [fullTrace_F]
  have e1 : fullTrace Δ ℓ hg = ∑ χ : deltaCharacters Δ, tr ℓ hg χ.val := rfl
  have e2 : cmTraceBound Δ ℓ hg = ∑ χ : deltaCharacters Δ, trW ℓ hg χ.val := rfl
  rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add_sum_compl ⟨1, one_mem _⟩]
  have hrest : ∑ χ ∈ ({⟨1, one_mem _⟩}ᶜ : Finset (deltaCharacters Δ)),
      (tr ℓ hg χ.val - 2 * trW ℓ hg χ.val) ≤ 0 := by
    apply Finset.sum_nonpos
    intro χ hχ
    have hne : χ.val ≠ 1 := fun h ↦ (Finset.mem_compl.mp hχ) (Finset.mem_singleton.mpr
      (Subtype.ext h))
    rw [trW_eq hne]
    linarith [tr_nonneg ℓ hg χ.val]
  have h1 := trW_nonneg ℓ hg 1
  simp only at hrest h1 ⊢
  linarith

/-! ### The bounded failure -/

/-- **The scan does not report OK for `X_Δ(45)`** (`Δ` mask `0x1204a4094812`, genus 5), given
`S_ℓ(X₀(45)) ≤ (ℓ+1)²` at the good primes `ℓ ≤ 37` (bounded failure; NOT `¬ Prop41`). -/
theorem scan_fails_of_X0
    (hX0 : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45), ℓ ≤ 37 →
      fullTrace ΔF ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2) :
    ¬ ScanOK 45 Δ :=
  not_scanOK_of_failsAt printed_mem valid fun ℓ _ hg hl ↦
    failsAt_of_not_C1 Δ ℓ hg not_C1 ((b_bound ℓ hg).trans (hX0 ℓ hg hl))

end

end Paper60.SFScan.W45

#print axioms Paper60.SFScan.W45.actual_le_scan
#print axioms Paper60.SFScan.W45.not_C1
#print axioms Paper60.SFScan.W45.b_bound
#print axioms Paper60.SFScan.W45.scan_fails_of_X0
