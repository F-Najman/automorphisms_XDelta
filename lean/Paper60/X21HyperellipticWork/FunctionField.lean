import Paper60.X21HyperellipticWork.ModularCount
import Paper60.X21HyperellipticWork.OcticModel
import Paper60.X13ModelWork.SexticExtension.Result

/-! The meromorphic function field of the compact analytic curve `X_Δ(21)`, `Δ = ⟨-1, 8⟩`.

The coordinates are those of `NextCountsWork/L21Curve.lean`. Let `A` and `B` be the weight-two
forms on `Γ_Δ(21)` built there from products of weight-one Eisenstein series on `Γ₁(21)` with
the characters of conductor `7` and odd order dividing `6`, let `W = B·DA - A·DB` and let `Δ₁`
be the discriminant. Then `x = κ (A B⁵/Δ₁) / (B⁶/Δ₁) = κ A / B` and
`y = μ (W A B²/Δ₁) / (B⁶/Δ₁)` (with `κ³ = c`, `μ² = λκc` for explicit `λ, c`) are meromorphic
functions on the compact curve with `y² = x⁷ + 69x⁴ + 1008x`; the relation is a weight-`14`
identity proved by the Sturm bound. Here the paper's octic is obtained by the Möbius change of
`OcticModel.lean`, and both pairs generate the meromorphic function field. -/

namespace Paper60.X21HyperellipticWork.FunctionField

open Polynomial CongruenceSubgroup Paper60.Analytic OcticModel TauCeti.RiemannSurface
open scoped IntermediateField

noncomputable section

local instance : CharZero L21.K21 := Algebra.charZero_of_charZero ℂ L21.K21

private theorem aeval_octPoly (x : L21.K21) : aeval x L21.octPoly = g21 x := by
  simp only [L21.octPoly, g21, map_add, map_mul, map_pow, aeval_X, map_ofNat]

/-- The septic model of `NextCountsWork/L21Curve.lean` generates the function field. -/
theorem k21_septic_model :
    ∃ x y : L21.K21, Transcendental ℂ x ∧ y ^ 2 = g21 x ∧ ℂ⟮x, y⟯ = ⊤ := by
  obtain ⟨x, y, hx, hy⟩ := L21.model21
  have ht := L21.transcendental_of_not_mem_range hx
  have hgen := L21.adjoin_eq_top_of_model L21.k21_isFunctionField
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed L21.k21_genus ht hy
  refine ⟨x, y, ht, hy.trans (aeval_octPoly x), ?_⟩
  rw [Set.pair_comm]
  exact hgen

/-- Complex constants for the change of coordinates in `OcticModel.lean`. -/
theorem exists_constants : ∃ a c μ : ℂ, a ^ 2 - a + 1 = 0 ∧ c ^ 3 = 24 - 36 * a ∧
    μ ^ 2 * (24 - 36 * a) = c ^ 7 ∧ c ≠ 0 ∧ μ ≠ 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 2)
  let a : ℂ := (1 + s) / 2
  have ha : a ^ 2 - a + 1 = 0 := by
    unfold a
    linear_combination hs / 4
  have hκ : (24 - 36 * a : ℂ) ≠ 0 := by
    intro h
    have : a = 2 / 3 := by linear_combination -h / 36
    rw [this] at ha
    norm_num at ha
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (24 - 36 * a : ℂ) (by decide : 0 < 3)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hκ (by rw [← hc]; ring)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 7 / (24 - 36 * a) : ℂ) (by decide : 0 < 2)
  have hμ' : μ ^ 2 * (24 - 36 * a) = c ^ 7 := by rw [hμ, div_mul_cancel₀ _ hκ]
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 7 hc0 (by rw [← hμ']; ring)
  exact ⟨a, c, μ, ha, hc, hμ', hc0, hμ0⟩

/-- **The paper's octic on the compact curve** (Table 1, row 0 form of the subgroup). -/
theorem k21_octic_generators :
    ∃ X Y : L21.K21, Transcendental ℂ X ∧ Y ^ 2 = f21 X ∧ ℂ⟮X, Y⟯ = ⊤ := by
  obtain ⟨x, y, hx, hy, hgen⟩ := k21_septic_model
  obtain ⟨a₀, c₀, μ₀, ha₀, hc₀, hμ₀, hc₀0, hμ₀0⟩ := exists_constants
  let ι := algebraMap ℂ L21.K21
  have ha : ι a₀ ^ 2 - ι a₀ + 1 = 0 := by simpa [ι] using congrArg ι ha₀
  have hc : ι c₀ ^ 3 = 24 - 36 * ι a₀ := by
    have h := congrArg ι hc₀
    simp only [ι, map_pow, map_sub, map_mul, map_ofNat] at h
    exact h
  have hμ : ι μ₀ ^ 2 * (24 - 36 * ι a₀) = ι c₀ ^ 7 := by
    have h := congrArg ι hμ₀
    simp only [ι, map_pow, map_sub, map_mul, map_ofNat] at h
    exact h
  have hc0 : ι c₀ ≠ 0 := (map_ne_zero ι).mpr hc₀0
  have hμ0 : ι μ₀ ≠ 0 := (map_ne_zero ι).mpr hμ₀0
  have h1 : 1 - x / ι c₀ ≠ 0 := by
    intro h
    have hxc : x = ι c₀ := by
      have : x / ι c₀ = 1 := by linear_combination -h
      rwa [div_eq_one_iff_eq hc0] at this
    exact hx (by rw [hxc]; exact isAlgebraic_algebraMap c₀)
  let X := octicX (ι a₀) (ι c₀) x
  let Y := octicY (ι c₀) (ι μ₀) x y
  have hrel : Y ^ 2 = f21 X := octic_relation ha hc hμ hc0 hμ0 h1 hy
  obtain ⟨hne, hrec⟩ := recover_x (c := ι c₀) (x := x) ha h1
  have hxX : x = ι c₀ * ((X - ι a₀) / (X - (1 - ι a₀))) := by
    rw [← hrec]
    field_simp
  refine ⟨X, Y, ?_, hrel, ?_⟩
  · apply X13ModelWork.SexticExtension.transcendental_of_notMem_range
    rintro ⟨k, hk⟩
    apply hx
    have : x = ι (c₀ * ((k - a₀) / (k - (1 - a₀)))) := by
      rw [hxX, ← hk]
      simp [ι, map_div₀]
    rw [this]
    exact isAlgebraic_algebraMap _
  · let E := ℂ⟮X, Y⟯
    have hX : X ∈ E := IntermediateField.mem_adjoin_pair_left ℂ X Y
    have hY : Y ∈ E := IntermediateField.mem_adjoin_pair_right ℂ X Y
    have hι (z : ℂ) : ι z ∈ E := E.algebraMap_mem z
    have hxE : x ∈ E := by
      rw [hxX]
      exact E.mul_mem (hι _) (E.div_mem (E.sub_mem hX (hι _))
        (E.sub_mem hX (E.sub_mem E.one_mem (hι _))))
    have hyE : y ∈ E := by
      have hy' : y = Y * (ι μ₀ * (1 - x / ι c₀) ^ 4) := by
        change y = y / (ι μ₀ * (1 - x / ι c₀) ^ 4) * _
        rw [div_mul_cancel₀ _ (mul_ne_zero hμ0 (pow_ne_zero _ h1))]
      rw [hy']
      exact E.mul_mem hY (E.mul_mem (hι _)
        (pow_mem (E.sub_mem E.one_mem (E.div_mem hxE (hι c₀))) 4))
    have hle : ℂ⟮x, y⟯ ≤ E := IntermediateField.adjoin_le_iff.mpr (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hxE
      · exact hyE)
    rw [hgen] at hle
    exact top_unique hle

/-- The paper's octic is nonsquare in the rational function field. -/
theorem f21_not_isSquare_ratFunc :
    ¬ IsSquare (algebraMap (Polynomial ℂ) (RatFunc ℂ) (f21Poly ℂ)) := by
  have hdeg : 0 < (f21Poly ℂ).degree := by
    rw [degree_eq_natDegree (f21Poly_separable (K := ℂ)).ne_zero, f21Poly_natDegree]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ (ne_of_gt hdeg)
  exact X13ModelWork.SexticExtension.not_isSquare_ratFunc_of_separable
    (f21Poly_separable (K := ℂ)) hr

/-- **Coordinates on `X_Δ(21)`.** Two meromorphic functions on the compact analytic curve
satisfy the paper's octic `Y² = X⁸ - 8X⁷ + 22X⁶ - 24X⁵ + 11X⁴ + 4X³ - 6X² + 1` and generate the
meromorphic function field. -/
theorem exists_octic_generators :
    ∃ X Y : MeromorphicFunction (Analytic.Curve (gammaDelta 21 delta21)),
      Transcendental ℂ X ∧ Y ^ 2 = f21 X ∧ ℂ⟮X, Y⟯ = ⊤ := by
  rw [delta21_eq_table]
  exact k21_octic_generators

/-- The septic model `y² = x⁷ + 69x⁴ + 1008x` on `X_Δ(21)`, with the same conclusions. -/
theorem exists_septic_generators :
    ∃ x y : MeromorphicFunction (Analytic.Curve (gammaDelta 21 delta21)),
      Transcendental ℂ x ∧ y ^ 2 = g21 x ∧ ℂ⟮x, y⟯ = ⊤ := by
  rw [delta21_eq_table]
  exact k21_septic_model

set_option maxHeartbeats 800000 in
/-- **The function field of `X_Δ(21)` is the quadratic extension of `ℂ(X)` given by the paper's
octic**, with the explicit minimal polynomial of `Y`. -/
theorem exists_quadratic_model :
    ∃ X Y : MeromorphicFunction (Analytic.Curve (gammaDelta 21 delta21)),
      Transcendental ℂ X ∧ Y ^ 2 = f21 X ∧ ℂ⟮X, Y⟯ = ⊤ ∧
      minpoly ℂ⟮X⟯ Y = Polynomial.X ^ 2 - Polynomial.C
        (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ X) (f21Poly ℂ)) ∧
      Module.finrank ℂ⟮X⟯ ℂ⟮X⟯⟮Y⟯ = 2 := by
  obtain ⟨X, Y, hX, hXY, hgen⟩ := exists_octic_generators
  have hs : Y ^ 2 = Polynomial.aeval X (f21Poly ℂ) := hXY.trans (aeval_f21Poly X).symm
  exact ⟨X, Y, hX, hXY, hgen, X13ModelWork.SexticExtension.minpoly_eq_of_sq_eq
    f21_not_isSquare_ratFunc hX hs, X13ModelWork.SexticExtension.finrank_adjoin_of_sq_eq
    f21_not_isSquare_ratFunc hX hs⟩

end

end Paper60.X21HyperellipticWork.FunctionField
