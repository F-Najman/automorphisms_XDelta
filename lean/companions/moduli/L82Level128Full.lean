import L82Cusp128

/-! # Lemma 8.2(b) at N = 128 — UNCONDITIONAL (Worker 1, with Worker 3's reduction)

Table 1 entry 39: `Δ = L128.D128 = ⟨−1, 25, 127⟩`, genus 17, `Δ' = (ℤ/128)ˣ`. Worker 3's frozen
`descent_128_of_min` / `modular_128_of_min` reduce Lemma 8.2(b) (and modularity, via the downstairs
classification of `X₀(128)`) to `Cusp128min`, which `Cusp128.cusp128min` certifies from a basis of
17 eta quotients (9 trivial character, 8 χ₈). -/

set_option autoImplicit false

namespace Paper60.Lemma82.Level128Full

open Paper60.Lemma82 Paper60.Arithmetic Paper60.Forget Paper60.NearHurwitzWork

local notation "Qb" => AlgebraicClosure ℚ

/-- **Row 128**: Lemma 8.2(b)'s conclusion and modularity of every automorphism of `X_Δ(128)`. -/
theorem row128 {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 128 L128.D128 κ)
    (S : RationalCurve 128 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion D128_lt_top.le R S ι ∧
      ∀ u : Paper60.SectionThree.CurveAut R, Paper60.MarkedCurve.IsModular ι R u :=
  ⟨descent_128_of_min R S ι Cusp128.cusp128min, modular_128_of_min κ R ι Cusp128.cusp128min⟩

theorem descent_128 {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 128 L128.D128 κ)
    (S : RationalCurve 128 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) : DescentConclusion D128_lt_top.le R S ι :=
  descent_128_of_min R S ι Cusp128.cusp128min

theorem modular_128 (κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 128 L128.D128 κ)
    (ι : Qb →ₐ[ℚ] ℂ) : ∀ u : Paper60.SectionThree.CurveAut R, Paper60.MarkedCurve.IsModular ι R u :=
  modular_128_of_min κ R ι Cusp128.cusp128min

end Paper60.Lemma82.Level128Full

#print axioms Paper60.Lemma82.Level128Full.row128
#print axioms Paper60.Lemma82.Level128Full.descent_128
#print axioms Paper60.Lemma82.Level128Full.modular_128
