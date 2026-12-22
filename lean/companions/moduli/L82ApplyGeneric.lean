import L82Bridge
import MFLemma82
import CheckSpecializationInjective

/-! # Lemma 8.2(a) over `X₀(N)` from a separated index-two diamond (Worker 2)

For `Δ ≤ (ℤ/N)ˣ` of index two containing `−1`, `d ∉ Δ` with `PowerSeparates N Δ d`, Worker 1's
bridge gives `CrossVanishes R ⊤`, and `Forget.lemma82a` (with `g(X₀(N)) ≥ 2`, stated on the
analytic genus and transported by `Specialization.genusFF_eq_analyticGenus`) gives the descent
conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget ModularCurve AlgebraicCurve

local notation "Qb" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

omit [NeZero N] in
theorem lt_top_of_not_mem {d : (ZMod N)ˣ} (hd' : d ∉ Δ) : Δ < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦ by
    have hm := Subgroup.mem_top d
    rw [← h] at hm
    exact hd' hm

/-- `CrossVanishes R ⊤` from a power-separated diamond, for `Δ` of index two. -/
theorem crossVanishes_top_of_powerSeparates (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) (hidx : Δ.index = 2)
    {d : (ZMod N)ˣ} (hd' : d ∉ Δ) (hsep : PowerSeparates N Δ d)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] Qb) (R : RationalCurve N Δ κ) :
    CrossVanishes R ⊤ :=
  crossVanishes_of_powerSeparates R le_top hneg (by rw [Subgroup.relIndex_top_right]; exact hidx)
    (Subgroup.mem_top _) hd' hsep

/-- **Lemma 8.2(a) over `X₀(N)`** from a power-separated diamond, for `Δ` of index two. -/
theorem lemma82_top_of_powerSeparates (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) (hidx : Δ.index = 2)
    {d : (ZMod N)ˣ} (hd' : d ∉ Δ) (hsep : PowerSeparates N Δ d)
    (hg : 2 ≤ Analytic.genus (gammaDelta N ⊤))
    (κ : CyclotomicField N ℚ →ₐ[ℚ] Qb) (R : RationalCurve N Δ κ) (S : RationalCurve N ⊤ κ)
    (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : Δ ≤ ⊤) R S ι :=
  lemma82a (lt_top_of_not_mem hd') R S hneg ι
    (by rw [Paper60.Specialization.genusFF_eq_analyticGenus]; exact hg)
    (crossVanishes_top_of_powerSeparates hneg hidx hd' hsep κ R)

end Paper60.Lemma82

#print axioms Paper60.Lemma82.lt_top_of_not_mem
#print axioms Paper60.Lemma82.crossVanishes_top_of_powerSeparates
#print axioms Paper60.Lemma82.lemma82_top_of_powerSeparates
