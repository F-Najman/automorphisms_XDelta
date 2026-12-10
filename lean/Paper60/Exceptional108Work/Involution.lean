import Paper60.Exceptional108Work.CuspGens

/-! # Harrison's involution `σ` on the canonical model: linear structure and the cusp invariant

* `sigmaLE`: `σ` as a linear automorphism of `ℂ¹⁰` (it is an involution, `sigma_sigma`);
* the hyperplane `x₆ = 0` (the coordinate `e₆ = f₂₇|δ₂`) contains the cusp `∞`
  (`cuspInfty 5 = 0`) and is preserved by the four generators of `B₀(108)` of Lemma 4.3, hence
  contains every point of the `B₀(108)`-orbit of `∞`, i.e. all 18 cusps
  (`InCuspOrbit.coord_five`; the orbit search in `OrbitSearch.lean` finds exactly 18 points);
* `σ ∞` has `x₆ = c²/z ≠ 0` (`sigma_infty_coord_five_ne`), so `σ ∞` is not in the orbit,
  even projectively (`sigma_infty_not_in_orbit`). -/

namespace Paper60.Exceptional108

noncomputable section

section Linear

variable {z c : ℂ} (hz : z ^ 2 = -3) (hc : c ^ 3 = 2)

include hz hc

/-- `σ` as a linear automorphism of `ℂ¹⁰`. -/
def sigmaLE : (Fin 10 → ℂ) ≃ₗ[ℂ] (Fin 10 → ℂ) where
  toFun := sigma z c
  invFun := sigma z c
  map_add' x y := by
    funext i; fin_cases i <;> simp [sigma] <;> ring
  map_smul' a x := by
    funext i; fin_cases i <;> simp [sigma] <;> ring
  left_inv := sigma_sigma hz hc
  right_inv := sigma_sigma hz hc

theorem sigmaLE_apply (x : Fin 10 → ℂ) : sigmaLE hz hc x = sigma z c x := rfl

end Linear

/-- The projective orbit closure of the cusp `∞` under the four generators of Lemma 4.3. -/
inductive InCuspOrbit (z : ℂ) : (Fin 10 → ℂ) → Prop
  | infty : InCuspOrbit z cuspInfty
  | w4 {x} : InCuspOrbit z x → InCuspOrbit z (gw4 x)
  | w27 {x} : InCuspOrbit z x → InCuspOrbit z (gw27 x)
  | S2 {x} : InCuspOrbit z x → InCuspOrbit z (gS2 x)
  | S3 {x} : InCuspOrbit z x → InCuspOrbit z (gS3 z x)
  | smul {x} (a : ℂ) : InCuspOrbit z x → InCuspOrbit z (a • x)

/-- The coordinate `x₆` vanishes on the whole `B₀(108)`-orbit of `∞`. -/
theorem InCuspOrbit.coord_five {z : ℂ} {x : Fin 10 → ℂ} (h : InCuspOrbit z x) : x 5 = 0 := by
  induction h with
  | infty => simp [cuspInfty]
  | w4 _ ih => simp [gw4, ih]
  | w27 _ ih => simp [gw27, ih]
  | S2 _ ih => simp [gS2, ih]
  | S3 _ ih => simp [gS3, ih]
  | smul a _ ih => simp [ih]

theorem sigma_infty_coord_five_ne {z c : ℂ} (hz : z ≠ 0) (hc : c ≠ 0) :
    sigma z c cuspInfty 5 ≠ 0 := by
  simp [sigma, cuspInfty, hz, hc]

/-- `σ ∞` is not a cusp of the model: it is not in the orbit, even up to scalars. -/
theorem sigma_infty_not_in_orbit {z c : ℂ} (hz : z ≠ 0) (hc : c ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    ¬ InCuspOrbit z (a • sigma z c cuspInfty) := by
  intro h
  have := h.coord_five
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact ha h1
  · exact sigma_infty_coord_five_ne hz hc h1

end

end Paper60.Exceptional108
