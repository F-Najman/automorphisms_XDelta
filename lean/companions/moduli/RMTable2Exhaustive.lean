import RMTable2Main
import NormalizerDelta.HDeltaCases

/-! # Table 2 is complete: the curves with `N ≤ 200`, `g_Δ ≥ 2` and `Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))`

Manuscript `main.tex` (fd7834f), line 796 (end) and line 839:
"Among the 1449 curves with N ≤ 200 there are 58 with h_Δ ≠ h(N), and for 28 of them
Nor(Γ_Δ(N)) is not contained in Nor(Γ₀(N)). We list these 28 curves in Table 2."
"In Table 2 we list the 28 curves X_Δ(N) with N ≤ 200 and g_Δ ≥ 2 for which Nor(Γ_Δ(N)) is not
contained in the normalizer of Γ₀(N)."

Proof. `Nor(Γ_Δ(N)) ≤ Nor(Γ₀(N)) ↔ h*_Δ ∣ h(N)` (`normG_GammaDeltaR_le_Norm0_iff`), and
`h*_Δ ∣ h_Δ` (`hStar_dvd_hDelta`). If no prime `p ≥ 5` has `p² ∣ N`, `3⁴ ∤ N` and `2⁸ ∤ N`, then
`h_Δ = h(N)` (`hDelta_eq_hPart_iff'`), so the normalizer is contained. This leaves the 16 levels
`25, 49, 50, 75, 81, 98, 100, 121, 125, 147, 150, 162, 169, 175, 196, 200`. At these levels the
certified list of all signed subgroups (`GenusEnumeration.enumL`, complete by `checkB_complete`
and `levelOK_of_mem`) is checked in the kernel: every entry of genus `≥ 2` is a row of Table 2,
or every `h ≤ N` satisfying the conditions defining `h*_Δ` divides `24` (then `h*_Δ ∣ h(N)`
by `dvd_hPart_iff`).
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open NormalizerLean NormalizerLean.Table2 Paper60.IndependentWork.GenusEnumeration

/-- The conditions `C(h)` defining `h*_Δ` (`IsHStar`), on a residue mask. -/
def admissibleB (N m h : ℕ) : Bool :=
  decide (0 < h) && N % (h * h) == 0 &&
    (List.range N).all (fun d => !m.testBit d || d * d % h == 1 % h) &&
    (List.range N).all (fun u => !(Nat.gcd u N == 1 && u % (N / h) == 1 % (N / h)) || m.testBit u)

/-- Some row of Table 2 has level `N` and mask `m`. -/
def isRowB (N m : ℕ) : Bool :=
  (List.finRange 28).any fun i => (entries i).level == N && rowMask (entries i) == m

/-- The kernel check at one level. -/
def exhCheck (N : ℕ) : Bool :=
  (enumL N).all fun e => !genusTwoB N e.1 e.2 || isRowB N e.1 ||
    (List.range (N + 1)).all fun h => !admissibleB N e.1 h || 24 % h == 0

/-- The sixteen levels `N ≤ 200` divisible by `25`, `49`, `121`, `169` or `81`. -/
def specialLevels : List ℕ :=
  [25, 49, 50, 75, 81, 98, 100, 121, 125, 147, 150, 162, 169, 175, 196, 200]

set_option maxHeartbeats 0 in
theorem exhCheck_special : specialLevels.all exhCheck = true := by decide +kernel

theorem not_special {N : ℕ} (hN : N ≤ 200) (hN0 : 0 < N) (hs : N ∉ specialLevels) :
    ¬ ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ^ 2 ∣ N) ∨ 3 ^ 4 ∣ N ∨ 2 ^ 8 ∣ N) := by
  have key : (List.range 201).all (fun n => n == 0 || specialLevels.contains n ||
      (n % 25 != 0 && n % 49 != 0 && n % 121 != 0 && n % 169 != 0 && n % 81 != 0 &&
        n % 256 != 0)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    bne_iff_ne, ne_eq, List.contains_iff_mem] at key
  rcases key N (by omega) with (h0 | h0) | ⟨⟨⟨⟨⟨h5', h7'⟩, h11'⟩, h13'⟩, h2⟩, h3⟩
  · omega
  · exact absurd h0 hs
  replace h5' : ¬ 5 ^ 2 ∣ N := fun h => h5' (Nat.mod_eq_zero_of_dvd h)
  replace h7' : ¬ 7 ^ 2 ∣ N := fun h => h7' (Nat.mod_eq_zero_of_dvd h)
  replace h11' : ¬ 11 ^ 2 ∣ N := fun h => h11' (Nat.mod_eq_zero_of_dvd h)
  replace h13' : ¬ 13 ^ 2 ∣ N := fun h => h13' (Nat.mod_eq_zero_of_dvd h)
  replace h2 : ¬ 3 ^ 4 ∣ N := fun h => h2 (Nat.mod_eq_zero_of_dvd h)
  replace h3 : ¬ 2 ^ 8 ∣ N := fun h => h3 (Nat.mod_eq_zero_of_dvd h)
  rintro (⟨p, hp, h5, hpN⟩ | h | h)
  · have hle : p ^ 2 ≤ N := Nat.le_of_dvd hN0 hpN
    have hp15 : p < 15 := by nlinarith
    interval_cases p
    all_goals first | omega | exact h5' hpN | exact h7' hpN | exact h11' hpN | exact h13' hpN | norm_num at hp
  · exact h2 h
  · exact h3 h

/-- Outside the special levels the normalizer is contained in that of `Γ₀(N)`. -/
theorem normG_le_of_not_special {N : ℕ} [NeZero N] (hN : N ≤ 200) (hs : N ∉ specialLevels)
    (Δ : Subgroup (ZMod N)ˣ) : NormG (GammaDeltaR N Δ) ≤ Norm0 N := by
  rw [normG_GammaDeltaR_le_Norm0_iff]
  have hd : hDelta N Δ = hPart N := by
    rw [hDelta_eq_hPart_iff']
    rintro (⟨p, hp, h5, hpN, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact not_special hN (Nat.pos_of_ne_zero (NeZero.ne N)) hs (Or.inl ⟨p, hp, h5, hpN⟩)
    · exact not_special hN (Nat.pos_of_ne_zero (NeZero.ne N)) hs (Or.inr (Or.inl h))
    · exact not_special hN (Nat.pos_of_ne_zero (NeZero.ne N)) hs (Or.inr (Or.inr h))
  exact hd ▸ hStar_dvd_hDelta N Δ

private theorem cast_val_eq {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (k : ℕ) :
    (ZMod.cast (u : ZMod N) : ZMod k) = ((u : ZMod N).val : ZMod k) := ZMod.cast_eq_val _

/-- `C(h)` for a mask subgroup implies the Boolean check. -/
theorem admissibleB_of_isHStar {N m : ℕ} [NeZero N] (hv : validB N m = true) {h : ℕ}
    (hh : IsHStar N (maskSub m hv) h) : admissibleB N m h = true := by
  obtain ⟨h0, hsq, hd, hu⟩ := hh
  simp only [admissibleB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨h0, ?_⟩, ?_⟩, ?_⟩
  · rw [← pow_two]; exact Nat.mod_eq_zero_of_dvd hsq
  · intro d hdN
    by_cases hb : m.testBit d = true
    · right
      have hc := validB_cop hv hdN hb
      have hmem : ZMod.unitOfCoprime d hc ∈ maskSub m hv := by
        rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hdN]
        exact hb
      have h2 := hd _ hmem
      rw [cast_val_eq, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hdN,
        ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h2
      rw [← pow_two]; exact h2
    · left; simpa using hb
  · intro u huN
    by_cases hc : Nat.gcd u N = 1 ∧ u % (N / h) = 1 % (N / h)
    · right
      have hmem := hu (ZMod.unitOfCoprime u hc.1) (by
        rw [cast_val_eq, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt huN,
          ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
        exact hc.2)
      rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt huN] at hmem
      exact hmem
    · left
      rw [Bool.eq_false_iff]
      intro hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      exact hc hx

theorem exhCheck_spec {N : ℕ} (hc : exhCheck N = true) {e : ℕ × ℕ} (he : e ∈ enumL N)
    (hg : genusTwoB N e.1 e.2 = true) :
    (∃ i : Fin 28, (entries i).level = N ∧ rowMask (entries i) = e.1) ∨
      ∀ h ≤ N, admissibleB N e.1 h = true → h ∣ 24 := by
  simp only [exhCheck, List.all_eq_true] at hc
  have h := hc e he
  simp only [hg, Bool.not_true, Bool.false_or, Bool.or_eq_true, isRowB, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    intro k hk hadm
    rcases h k (by omega) with h' | h'
    · rw [hadm] at h'; exact absurd h' (by decide)
    · exact Nat.dvd_of_mod_eq_zero h'

/-- The pair `(N, Δ)` of a row. -/
def rowSigma (i : Fin 28) : Σ n : ℕ, Subgroup (ZMod n)ˣ := ⟨(entries i).level, (entries i).subgroup⟩

/-- **Exhaustiveness of Table 2.** Every signed subgroup `-1 ∈ Δ ≤ (ℤ/N)ˣ` with `N ≤ 200`,
`g_Δ ≥ 2` and `Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))` is the subgroup of a row of Table 2. -/
theorem exhaustive {N : ℕ} [NeZero N] (hN : N ≤ 200) (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (hnor : ¬ NormG (GammaDeltaR N Δ) ≤ Norm0 N) :
    ∃ i : Fin 28, (⟨N, Δ⟩ : Σ n : ℕ, Subgroup (ZMod n)ˣ) = rowSigma i := by
  by_cases hsp : N ∈ specialLevels
  swap
  · exact absurd (normG_le_of_not_special hN hsp Δ) hnor
  have h13 : 13 ≤ N := by
    simp only [specialLevels, List.mem_cons, List.not_mem_nil, or_false] at hsp
    omega
  have hcB := checkB_of_levelOK (levelOK_of_mem h13 hN)
  obtain ⟨e, he, hv, rfl⟩ := checkB_complete hcB (by omega) Δ hs
  have hgB : genusTwoB N e.1 e.2 = true := by
    rw [two_le_genus_maskSub_iff, ← checkB_size hcB he] at hg
    exact hg
  have hcheck : exhCheck N = true := by
    have := exhCheck_special
    simp only [List.all_eq_true] at this
    exact this N hsp
  rcases exhCheck_spec hcheck he hgB with ⟨i, hl, hm⟩ | hall
  · refine ⟨i, ?_⟩
    subst hl
    have heq := maskSub_eq i
    simp only [hm] at heq
    rw [rowSigma, ← heq]
  · exfalso
    apply hnor
    rw [normG_GammaDeltaR_le_Norm0_iff]
    have hH := isHStar_hStar N (maskSub e.1 hv)
    have h24 := hall _ (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) (hStar_dvd N _))
      (admissibleB_of_isHStar hv hH)
    exact dvd_hPart_iff (NeZero.ne N) h24 hH.2.1

end Paper60.RMTable2

#print axioms Paper60.RMTable2.exhCheck_special
#print axioms Paper60.RMTable2.exhaustive
