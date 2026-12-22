import RMTable2Exhaustive
import NormalizerDelta.StarUpper
import NormalizerDelta.SanityD
import NormalizerLean.CardB

/-! # Table 2: the column `i_Δ s_Δ` at six rows where `Nor(Γ₀(N)) ⊆ Nor(Γ_Δ(N))`

For the rows `81: 8`, `100: 9`, `162: 17`, `196: 13`, `200: 9, 11` and `200: 19` (Lean indices
4, 6, 15, 21, 24, 26) we prove `Nor(Γ₀(N)) ≤ Nor(Γ_Δ(N))`, so `s_Δ = #B(N) = #(Nor(Γ₀(N))/Γ̄₀(N))`,
and `i_Δ s_Δ` is the printed column. The argument:
`Nor(Γ₀(N)) ≤ D_{h(N)}⁻¹ Γ₀(N/h(N)²)⁺ D_{h(N)}` (`normG_le_MStar` for `Δ = (ℤ/N)ˣ`),
`≤ D_{h*}⁻¹ Γ₀(n*)⁺ D_{h*}` (`conjPlus_mono`, as `h(N) ∣ h*_Δ`), and the latter group lies in
`Nor(Γ_Δ(N))` when `ι*_Q(Δ̄) = Δ̄` for every `Q ∥ n*_Δ` (`mem_normG_GammaDeltaR_iff`), which follows
from `w*_Δ = #{Q ∥ n*_Δ}` (the normalizer index formula `card_BG_GammaDeltaR_hStar` and the
certified last column). `h*_Δ` is computed on the residue mask of the row.

Manuscript `main.tex` (fd7834f): Corollary 10.4 (`cor:order`), line 750 (definition of `s_Δ`),
and line 839 (the column `i_Δ s_Δ` of Table 2).
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open NormalizerLean NormalizerLean.Table2 NormalizerLean.IndexComputation
open Paper60.IndependentWork.GenusEnumeration

section HStar

variable {N : ℕ} [NeZero N]

theorem isHStar_of_admissibleB {m : ℕ} (hv : validB N m = true) {h : ℕ}
    (ha : admissibleB N m h = true) : IsHStar N (maskSub m hv) h := by
  simp only [admissibleB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at ha
  obtain ⟨⟨⟨h0, hsq⟩, hd⟩, hu⟩ := ha
  refine ⟨h0, ?_, fun d hdm => ?_, fun u hu1 => ?_⟩
  · rw [pow_two]; exact Nat.dvd_of_mod_eq_zero hsq
  · have hb := mem_maskSub.mp hdm
    rcases hd _ (ZMod.val_lt _) with h' | h'
    · rw [hb] at h'; exact absurd h' (by decide)
    · rw [ZMod.cast_eq_val, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', pow_two]
      exact h'
  · rw [ZMod.cast_eq_val, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at hu1
    rcases hu _ (ZMod.val_lt _) with h' | h'
    · have hc : Nat.gcd (u : ZMod N).val N = 1 := ZMod.val_coe_unit_coprime u
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h'
      rcases h' with h' | h' <;> contradiction
    · exact mem_maskSub.mpr h'

/-- `h*_Δ` on a mask: `h` satisfies `C(h)` and every `k ≤ N` satisfying `C(k)` divides `h`. -/
theorem hStar_maskSub {m : ℕ} (hv : validB N m = true) {h : ℕ}
    (ha : admissibleB N m h = true) (hall : ∀ k < N + 1, admissibleB N m k = false ∨ h % k = 0) :
    hStar N (maskSub m hv) = h := by
  apply Nat.dvd_antisymm
  · have hH := isHStar_hStar N (maskSub m hv)
    have hle : hStar N (maskSub m hv) ≤ N :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) (hStar_dvd N _)
    rcases hall _ (Nat.lt_succ_of_le hle) with h' | h'
    · rw [admissibleB_of_isHStar hv hH] at h'; exact absurd h' (by decide)
    · exact Nat.dvd_of_mod_eq_zero h'
  · exact dvd_hStar _ (isHStar_of_admissibleB hv ha)

end HStar

section Stable

variable {N : ℕ} [NeZero N]

/-- If `w*_Δ` is the number of all `Q ∥ n*_Δ`, every such `Q` is stable. -/
theorem iotaStable_of_wStar (Δ : Subgroup (ZMod N)ˣ)
    (hw : wStar N Δ = (exactDivisors (nStar N Δ)).card) {Q : ℕ} (hQ : Q ∣ nStar N Δ)
    (hc : Nat.Coprime Q (nStar N Δ / Q)) : IsIotaStable N Δ Q := by
  classical
  have hn : 0 < nStar N Δ := by
    rcases Nat.eq_zero_or_pos (nStar N Δ) with h0 | h0
    · have hm : nStar N Δ * hStar N Δ ^ 2 = N := by
        rw [nStar]; exact Nat.div_mul_cancel (isHStar_hStar N Δ).2.1
      rw [h0, zero_mul] at hm; exact absurd hm.symm (NeZero.ne N)
    · exact h0
  set S := exactDivisors (nStar N Δ)
  have hmemS : ∀ q, q ∈ S ↔ q ∣ nStar N Δ ∧ Nat.Coprime q (nStar N Δ / q) := by
    intro q
    simp only [S, exactDivisors, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.1), h⟩⟩
  have hcard : Nat.card {q : ℕ // q ∣ nStar N Δ ∧ Nat.Coprime q (nStar N Δ / q) ∧
      IsIotaStable N Δ q} = (S.filter (IsIotaStable N Δ)).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun q => by
      rw [Finset.mem_filter, hmemS, and_assoc])
  have hfull : (S.filter (IsIotaStable N Δ)).card = S.card := by
    rw [← hcard]; exact hw
  exact Finset.filter_card_eq hfull Q ((hmemS Q).mpr ⟨hQ, hc⟩)

/-- `D*⁻¹ Γ₀(n*)⁺ D* ≤ Nor(Γ_Δ(N))` when every `Q ∥ n*_Δ` is stable. -/
theorem MStar_le_normG (Δ : Subgroup (ZMod N)ˣ)
    (hst : ∀ Q, Q ∣ nStar N Δ → Nat.Coprime Q (nStar N Δ / Q) → IsIotaStable N Δ Q) :
    MStar N Δ ≤ NormG (GammaDeltaR N Δ) := by
  intro g hg
  have hsq := (isHStar_hStar N Δ).2.1
  haveI := div_sq_neZero (N := N) hsq
  rw [MStar_eq, mem_conjPlus_iff (hStar_pos N Δ) hsq] at hg
  obtain ⟨Q, hQ, hal⟩ := hg
  rw [mem_normG_GammaDeltaR_iff]
  have hc := coprime_of_isAtkinLehner hQ hal
  rw [MulAut.conj_apply] at hal
  exact ⟨Q, hQ, hc, hst Q hQ hc, hal⟩

omit [NeZero N] in
theorem gammaDeltaR_top : GammaDeltaR N ⊤ = Gamma0R N := by
  rw [GammaDeltaR, GammaDelta_top']; rfl

/-- `Nor(Γ₀(N)) ≤ Nor(Γ_Δ(N))` when `h(N) ∣ h*_Δ` and every `Q ∥ n*_Δ` is stable. -/
theorem norm0_le_normG (Δ : Subgroup (ZMod N)ˣ) (hdvd : hPart N ∣ hStar N Δ)
    (hst : ∀ Q, Q ∣ nStar N Δ → Nat.Coprime Q (nStar N Δ / Q) → IsIotaStable N Δ Q) :
    Norm0 N ≤ NormG (GammaDeltaR N Δ) := by
  have h1 : Norm0 N ≤ conjPlus N (hPart N) := by
    have := normG_le_MStar N (⊤ : Subgroup (ZMod N)ˣ)
    rw [gammaDeltaR_top, MStar_eq, hStar_top] at this
    exact this
  exact h1.trans ((conjPlus_mono (hPart_pos N) hdvd (isHStar_hStar N Δ).2.1).trans
    (MStar_le_normG Δ hst))

omit [NeZero N] in
/-- If `Nor(Γ₀(N)) ≤ Nor(Γ_Δ(N))`, then `s_Δ = #B(N)`. -/
theorem sDelta_eq_card_B (Δ : Subgroup (ZMod N)ˣ) (hle : Norm0 N ≤ NormG (GammaDeltaR N Δ)) :
    sDelta N Δ = Nat.card (B N) := by
  rw [sDelta]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x => by
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, ⟨hg, rfl⟩, hle hg⟩)

end Stable

/-- The six rows with `Nor(Γ₀(N)) ⊆ Nor(Γ_Δ(N))` among those with `4 ∣ N` or `9 ∣ N`. -/
def allBRows : Finset (Fin 28) := {4, 6, 15, 21, 24, 26}

/-- `h(N)` at the level of each row (only used at `allBRows`). -/
def hPartColumn (i : Fin 28) : ℕ :=
  if (entries i).level = 81 ∨ (entries i).level = 162 then 3 else 2

/-- The finite checks for a row of `allBRows`. -/
def allBCheck (i : Fin 28) : Bool :=
  let r := entries i
  let N := r.level
  let h := r.h
  let v := hPartColumn i
  let n := N / h ^ 2
  -- h*_Δ = h on the mask
  (admissibleB N (rowMask r) h &&
    (List.range (N + 1)).all (fun k => !admissibleB N (rowMask r) k || h % k == 0)) &&
  -- h(N) = v, and v ∣ h
  (24 % v == 0 && N % (v * v) == 0 &&
    (List.range 25).all (fun d => !(d != 0 && 24 % d == 0 && N % (d * d) == 0) || v % d == 0)) &&
  h % v == 0 &&
  -- the normalizer index is the full Newman count at level n*
  decide ((r.diamondIndex : ℚ) * (psi N / psi n) * (exactDivisors n).card = r.normalizerIndex) &&
  -- i_Δ #B(N) is the printed column
  decide ((r.diamondIndex : ℚ) * (2 ^ (N / v ^ 2).primeFactors.card * psi N / psi (N / v ^ 2)) =
    isColumn i) &&
  decide (psi N ≠ 0) && decide (r.diamondIndex ≠ 0) && decide (psi n ≠ 0)

set_option maxHeartbeats 0 in
theorem allBCheck_rows : ∀ i ∈ allBRows, allBCheck i = true := by decide +kernel

theorem hPart_eq_of_check {N v : ℕ} [NeZero N] (h24 : 24 % v = 0) (hsq : N % (v * v) = 0)
    (hmax : ∀ d < 25, d ≠ 0 → 24 % d = 0 → N % (d * d) = 0 → v % d = 0) : hPart N = v := by
  apply Nat.dvd_antisymm
  · have h1 := hPart_dvd_24 N
    have h2 := hPart_sq_dvd (NeZero.ne N)
    have hpos := hPart_pos N
    refine Nat.dvd_of_mod_eq_zero (hmax _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) h1))
      hpos.ne' (Nat.mod_eq_zero_of_dvd h1) ?_)
    rw [← pow_two]; exact Nat.mod_eq_zero_of_dvd h2
  · exact dvd_hPart_iff (NeZero.ne N) (Nat.dvd_of_mod_eq_zero h24)
      (by rw [pow_two]; exact Nat.dvd_of_mod_eq_zero hsq)

/-- **The column `i_Δ s_Δ` of Table 2** for the six rows of `allBRows`, where moreover
`Nor(Γ₀(N)) ⊆ Nor(Γ_Δ(N))` and `s_Δ = #B(N)`. -/
theorem index_mul_sDelta_allB (i : Fin 28) (hi : i ∈ allBRows) :
    Norm0 (entries i).level ≤ NormG (GammaDeltaR (entries i).level (entries i).subgroup) ∧
    (entries i).subgroup.index * sDelta (entries i).level (entries i).subgroup = isColumn i := by
  letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
  have hc := allBCheck_rows i hi
  simp only [allBCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', ne_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hstarc, ⟨⟨h24, hsq⟩, hmax⟩⟩, hvh⟩, hform⟩, hB⟩, hpsi⟩, hi0⟩, hpsin⟩ := hc
  set r := entries i with hr
  -- h*_Δ
  have hstar : hStar r.level r.subgroup = r.h := by
    rw [← maskSub_eq i]
    exact hStar_maskSub (mask_valid i) hstarc.1 hstarc.2
  -- h(N)
  have hpart : hPart r.level = hPartColumn i := by
    refine hPart_eq_of_check h24 hsq fun d hd hd0 h24d hNd => ?_
    rcases hmax d hd with h' | h'
    · exact absurd h' (by simp only [Bool.and_eq_false_iff,
        bne_eq_false_iff_eq, beq_eq_false_iff_ne, ne_eq]; omega)
    · exact h'
  -- w*_Δ is the full count
  have hidx := (NormalizerLean.Table2.indices i).1
  have hBG := (NormalizerLean.Table2.indices i).2.1
  have hwq : (wStar r.level r.subgroup : ℚ) = (exactDivisors (nStar r.level r.subgroup)).card := by
    have h1 := card_BG_GammaDeltaR_hStar r.level r.subgroup
    rw [hBG, hidx, nStar, hstar, ← hform] at h1
    have hne : (r.diamondIndex : ℚ) * (psi r.level / psi (r.level / r.h ^ 2)) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hi0) (div_ne_zero hpsi hpsin)
    rw [nStar, hstar]
    exact (mul_left_cancel₀ hne h1).symm
  have hw : wStar r.level r.subgroup = (exactDivisors (nStar r.level r.subgroup)).card := by
    exact_mod_cast hwq
  have hle := norm0_le_normG r.subgroup (by rw [hpart, hstar]; exact Nat.dvd_of_mod_eq_zero hvh)
    (fun Q hQ hcQ => iotaStable_of_wStar r.subgroup hw hQ hcQ)
  refine ⟨hle, ?_⟩
  rw [sDelta_eq_card_B _ hle, hidx]
  have hcB := card_B' r.level
  rw [nPart, hpart] at hcB
  have : ((r.diamondIndex * Nat.card (B r.level) : ℕ) : ℚ) = isColumn i := by
    push_cast; rw [hcB]; exact hB
  exact_mod_cast this

end Paper60.RMTable2

#print axioms Paper60.RMTable2.index_mul_sDelta_allB
