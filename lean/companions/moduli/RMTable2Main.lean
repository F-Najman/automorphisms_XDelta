import RMTable2Genus
import MarkedTheorem11

/-! # Table 2: genus, orders and modularity of all 28 rows

For every row of Table 2 (`NormalizerLean.Table2.entries i`, Lean order; see
`Paper60.RMTable2.printedIndex` for the printed order) we prove, unconditionally:
the exact genus of the printed column (so `g_Δ ≥ 2`), that the curve is not one of the five
exceptional curves of Theorem 1.1 (its level is not `37`, `63` or `108`), that the diamond index
is `i_Δ`, that `#Aut(X_Δ(N)_Q̄)` is the last column and that all automorphisms are modular, and
that `Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))`. This is stated on the arithmetic Fourier field
`F_Δ = xHFunctionFieldBar N Δ` and on every marked rational curve
`Arithmetic.RationalCurve N Δ κ`.

Manuscript `main.tex` (fd7834f), §10 first display (lines 682–684):
"If g_Δ ≥ 2 and X_Δ(N) is not one of the five curves of Theorem 1.1, then all the automorphisms
of X_Δ(N) are modular by Theorem 1.1, so #Aut(X_Δ(N)_Q̄) = [Nor(Γ_Δ(N)) : Γ̄_Δ(N)]",
and Table 2 (`table:order`, lines 839–860).
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.OggPort NormalizerLean
open NormalizerLean.Table2

local notation "Qb" => AlgebraicClosure ℚ

theorem level_not_exceptional (i : Fin 28) :
    (entries i).level ≠ 37 ∧ (entries i).level ≠ 63 ∧ (entries i).level ≠ 108 := by
  fin_cases i <;> decide

theorem not_isExceptionalLevel (i : Fin 28) :
    ¬ IsExceptionalLevel (entries i).level (entries i).subgroup := by
  rw [isExceptionalLevel_iff]
  obtain ⟨h1, h2, h3⟩ := level_not_exceptional i
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> contradiction

theorem genusFF_eq (i : Fin 28) :
    letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
    genusFF Qb (xHFunctionFieldBar (entries i).level (entries i).subgroup) = genusColumn i := by
  letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
  rw [genusFF_eq_analyticGenus]
  exact genus_eq i

/-- **Table 2 on the arithmetic Fourier field.** For each of the 28 rows: `-1 ∈ Δ`, the exact
genus, `g_Δ ≥ 2`, the level is not `37, 63, 108` (so `X_Δ(N)` is not exceptional), `i_Δ` is the
diamond index, `#Aut = [Nor(Γ_Δ(N)) : Γ̄_Δ(N)] =` last column, every automorphism is modular, and
`Nor(Γ_Δ(N)) ⊄ Nor(Γ₀(N))`. -/
theorem table2_fourier (ι : Qb →ₐ[ℚ] ℂ) (i : Fin 28) :
    let r := entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let L := xHFunctionFieldBar r.level r.subgroup
    (-1 : (ZMod r.level)ˣ) ∈ r.subgroup ∧
    genusFF Qb L = genusColumn i ∧ 2 ≤ genusFF Qb L ∧
    (r.level ≠ 37 ∧ r.level ≠ 63 ∧ r.level ≠ 108) ∧
    ¬ IsExceptionalLevel r.level r.subgroup ∧
    r.subgroup.index = r.diamondIndex ∧
    Nat.card (BG (GammaDeltaR r.level r.subgroup)) = r.normalizerIndex ∧
    Nat.card (L ≃ₐ[Qb] L) = r.normalizerIndex ∧
    (∀ a : L ≃ₐ[Qb] L, IsFourierModular r.level r.subgroup ι a) ∧
    ¬ NormG (GammaDeltaR r.level r.subgroup) ≤ Norm0 r.level := by
  intro r
  letI : NeZero r.level := ⟨r.level_ne_zero⟩
  have hs := neg_one_mem i
  have hgen := genusFF_eq i
  have hg : 2 ≤ genusFF Qb (xHFunctionFieldBar r.level r.subgroup) :=
    hgen ▸ two_le_genusColumn i
  have hex := not_isExceptionalLevel i
  obtain ⟨hi, hBG, hnor⟩ := NormalizerLean.Table2.indices i
  have h106 := Corollaries.corollary106 r.subgroup hs hg hex
  have hstar := card_BG_GammaDeltaR_hStar r.level r.subgroup
  have hcard : Nat.card (xHFunctionFieldBar r.level r.subgroup ≃ₐ[Qb]
      xHFunctionFieldBar r.level r.subgroup) = r.normalizerIndex := by
    rw [← hBG]
    exact_mod_cast h106.trans hstar.symm
  have hmod := ((Corollaries.arithmetic ι).1 r.level r.subgroup hs hg).not.mpr hex
  push_neg at hmod
  exact ⟨hs, hgen, hg, level_not_exceptional i, hex, hi, hBG, hcard, hmod, hnor⟩

/-- **Table 2 on the marked rational curves.** For each row and every rational model `R` of
`X_Δ(N)` (`Arithmetic.RationalCurve`), the geometric fibre has genus `g_Δ` (the genus of its
function field `F_Δ`), exactly `r.normalizerIndex` automorphisms, and all of them are modular. -/
theorem table2_marked (ι : Qb →ₐ[ℚ] ℂ) (i : Fin 28) :
    let r := entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    ∀ (κ : CyclotomicField r.level ℚ →ₐ[ℚ] Qb) (R : Arithmetic.RationalCurve r.level r.subgroup κ),
      genusFF Qb (xHFunctionFieldBar r.level r.subgroup) = genusColumn i ∧
      Nat.card (SectionThree.CurveAut R) = r.normalizerIndex ∧
      ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  intro r
  letI : NeZero r.level := ⟨r.level_ne_zero⟩
  intro κ R
  obtain ⟨hs, hgen, hg, -, hex, -, -, hcard, -, -⟩ := table2_fourier ι i
  refine ⟨hgen, (MarkedCurve.card_aut R).trans hcard, ?_⟩
  have h := ((MarkedCurve.theorem11 ι).1 r.level r.subgroup κ R hs hg).not.mpr hex
  push_neg at h
  exact h

end Paper60.RMTable2

#print axioms Paper60.RMTable2.table2_fourier
#print axioms Paper60.RMTable2.table2_marked
