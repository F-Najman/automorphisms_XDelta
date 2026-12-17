import Mathlib
import Paper60.OpusBases.W2.Vendor.EllipticAutomorphy

/-! # Weight-two forms at elliptic points

Let `Γ ≤ PSL(2, ℝ)` and let `Γ' ≤ SL(2, ℝ)` be a group of lifts of exactly the elements of `Γ`.
If `f` is holomorphic on the upper half-plane and satisfies the weight-two transformation law for
`Γ'`, then at a point `z` with stabilizer of order `m` in `Γ` the order of vanishing `n` of `f`
satisfies `m ∣ n + 1` (`dvd_order_add_one`): a weight-two form vanishes to order `≡ −1` modulo
the elliptic order, as the coefficient of the invariant differential `f(τ) dτ`.

The proof reads `f` in the disc coordinate `u = (τ − z)/(τ − z̄)`. TauCeti's local theory of the
weight-`k` automorphy sheaf (`Subgroup.LinearizingCoordinate.analyticOrderAt_automorphyUntwist`)
shows that the untwisted section `u ↦ (τ − z̄)² f(τ)` has order `r + m·(…)`, where the exponent
`r < m` is the same for every weight-two section; the differential `dw/dτ` of the quotient
coordinate `w = u^m` is such a section of order `m − 1`, which forces `r = m − 1`.
-/

namespace Paper60.OpusBases.W2

open Subgroup UpperHalfPlane Metric MulAction
open scoped MatrixGroups ComplexConjugate Manifold Topology

noncomputable section

variable {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} [Finite (stabilizer Γ z)]

/-- The exponent of the weight-two frame is `m − 1`. -/
theorem frame_exponent_two {Γ' : Subgroup SL(2, ℝ)}
    (hΓ : Γ'.map (QuotientGroup.mk' (center SL(2, ℝ))) = Γ) {r : ℕ}
    (hr : r < Nat.card (stabilizer Γ z))
    (hk : ∀ g ∈ Γ', g • z = z →
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ (2 * (r : ℤ) + 2 * ((1 : ℕ) : ℤ)) = 1) :
    r + 1 = Nat.card (stabilizer Γ z) := by
  set m := Nat.card (stabilizer Γ z)
  let ψ : Γ.LinearizingCoordinate z 1 := LinearizingCoordinate.discCoordinate one_pos
  have hf : ∀ g ∈ Γ', g • z = z → ∀ τ ∈ ball z 1, ψ.differentialFrame 1 (g • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (2 * ((1 : ℕ) : ℤ)) *
        ψ.differentialFrame 1 τ := by
    intro g hg hgz τ hτ
    have hgΓ : (g : PSL(2, ℝ)) ∈ Γ := hΓ ▸ mem_map_of_mem _ hg
    exact ψ.differentialFrame_smul 1 ⟨⟨g, hgΓ⟩, by
      rw [mem_stabilizer_iff, Subgroup.mk_smul, pslMk_smul, hgz]⟩ rfl hτ
  have h := ψ.analyticOrderAt_automorphyUntwist hΓ.ge hk hf
    (ψ.mdifferentiableOn_differentialFrame 1) hr
  rw [ψ.analyticOrderAt_automorphyUntwist_differentialFrame 1] at h
  have hm : 0 < m := Nat.card_pos
  generalize analyticOrderAt (ψ.automorphyDescent (2 * ((1 : ℕ) : ℤ)) r
    (ψ.differentialFrame 1)) 0 = n at h
  induction n using ENat.recTopCoe with
  | top =>
    rw [ENat.top_mul (Nat.cast_ne_zero.mpr hm.ne'), add_top] at h
    exact absurd h (ENat.natCast_ne_top _)
  | coe n =>
    have h' : 1 * (m - 1) = r + n * m := by exact_mod_cast h
    rcases n with _ | n
    · omega
    · have : m ≤ (n + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos n)
      omega

set_option maxHeartbeats 2000000 in
/-- **Weight-two forms at elliptic points.** If `f` satisfies the weight-two law for a group
`Γ'` of lifts of `Γ` and is holomorphic, then its order of vanishing at `z` is `≡ −1` modulo the
order of the stabilizer of `z` in `Γ`. -/
theorem dvd_order_add_one {Γ' : Subgroup SL(2, ℝ)}
    (hΓ : Γ'.map (QuotientGroup.mk' (center SL(2, ℝ))) = Γ) {f : ℍ → ℂ}
    (hf : ∀ g ∈ Γ', ∀ τ : ℍ, f (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (2 : ℤ) * f τ)
    (hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {n : ℕ}
    (hn : analyticOrderAt (f ∘ ofComplex) (z : ℂ) = n) :
    Nat.card (stabilizer Γ z) ∣ n + 1 := by
  obtain ⟨r, hr, hk⟩ := exists_lt_forall_denom_zpow_eq_one (z := z) (k := 2) hΓ.le
    (fun _ => even_two)
  have hk' : ∀ g ∈ Γ', g • z = z →
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ (2 * (r : ℤ) + 2 * ((1 : ℕ) : ℤ)) = 1 := by
    intro g hg hgz
    have h := hk g hg hgz
    rwa [show (2 : ℤ) * (r : ℤ) + 2 * ((1 : ℕ) : ℤ) = 2 * (r : ℤ) + 2 by push_cast; ring]
  have hr1 := frame_exponent_two hΓ hr hk'
  let ψ : Γ.LinearizingCoordinate z 1 := LinearizingCoordinate.discCoordinate one_pos
  have hfo := ψ.analyticOrderAt_automorphyUntwist hΓ.ge hk
    (fun g hg _ τ _ => hf g hg τ) hfd.mdifferentiableOn hr
  -- the order of the untwisted section is the order of `f` at `z`
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ → ℂ, c = fun t => (t - z) / (t - conj (z : ℂ)) := ⟨_, rfl⟩
  have hzc : (z : ℂ) - conj (z : ℂ) ≠ 0 := coe_sub_conj_ne_zero z z
  have hcan : AnalyticAt ℂ c z := by
    rw [hcdef]
    exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) hzc
  have hcz : c z = 0 := by simp [hcdef]
  have hc' : deriv c z ≠ 0 := by
    have hd : HasDerivAt c (((1 : ℂ) * ((z : ℂ) - conj (z : ℂ)) - ((z : ℂ) - z) * 1) /
        ((z : ℂ) - conj (z : ℂ)) ^ 2) z :=
      hcdef ▸ ((hasDerivAt_id (z : ℂ)).sub_const _).div ((hasDerivAt_id (z : ℂ)).sub_const _) hzc
    rw [hd.deriv]
    simp only [sub_self, zero_mul, sub_zero, one_mul]
    exact div_ne_zero hzc (pow_ne_zero 2 hzc)
  have heq : ψ.automorphyUntwist 2 f ∘ c =ᶠ[𝓝 (z : ℂ)]
      fun t => (t - conj (z : ℂ)) ^ (2 : ℤ) * f (ofComplex t) := by
    have hopen : ∀ᶠ t in 𝓝 (z : ℂ), 0 < t.im ∧ dist (ofComplex t) z < 1 := by
      have h1 : ∀ᶠ t in 𝓝 (z : ℂ), 0 < t.im :=
        (Complex.continuous_im.tendsto (z : ℂ)).eventually (lt_mem_nhds z.im_pos)
      have h2 : ∀ᶠ t in 𝓝 (z : ℂ), dist (ofComplex t) z < 1 := by
        filter_upwards [(isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
          (Set.mem_image_of_mem ((↑) : ℍ → ℂ) (mem_ball_self (x := z) one_pos))] with t ht
        obtain ⟨σ, hσ, rfl⟩ := ht
        rw [ofComplex_apply]
        exact mem_ball.mp hσ
      exact h1.and h2
    filter_upwards [hopen] with t ⟨ht, hdist⟩
    let τ : stabilizerBall Γ z 1 := ⟨ofComplex t, (mem_stabilizerBall Γ z 1).2 hdist⟩
    have hτ := ψ.automorphyUntwist_coordinate 2 f τ
    rw [LinearizingCoordinate.coordinate_discCoordinate] at hτ
    have hct : c t = UpperHalfPlane.discCoordinate z (ofComplex t) := by
      simp [hcdef, UpperHalfPlane.discCoordinate_def, ofComplex_apply_of_im_pos ht]
    have htc : ((ofComplex t : ℍ) : ℂ) = t := by simp [ofComplex_apply_of_im_pos ht]
    simp only [Function.comp_apply, hct]
    rw [hτ]
    simp only [τ, htc]
  have hord : analyticOrderAt (ψ.automorphyUntwist 2 f) 0 = n := by
    have h1 := analyticOrderAt_comp_of_deriv_ne_zero (f := ψ.automorphyUntwist 2 f) hcan hc'
    rw [hcz] at h1
    rw [← h1, analyticOrderAt_congr heq]
    have hunit : AnalyticAt ℂ (fun t : ℂ => (t - conj (z : ℂ)) ^ (2 : ℤ)) z := by
      apply AnalyticAt.zpow (by fun_prop)
      simpa using hzc
    have hF : AnalyticAt ℂ (f ∘ ofComplex) z := by
      apply DifferentiableOn.analyticAt (s := {t : ℂ | 0 < t.im})
      · intro t ht
        exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hfd (⟨t, ht⟩ : ℍ))).differentiableWithinAt
      · exact (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
    rw [show (fun t : ℂ => (t - conj (z : ℂ)) ^ (2 : ℤ) * f (ofComplex t)) =
        (fun t : ℂ => (t - conj (z : ℂ)) ^ (2 : ℤ)) * (f ∘ ofComplex) from rfl,
      analyticOrderAt_mul hunit hF]
    rw [hunit.analyticOrderAt_eq_zero.mpr (by simpa using zpow_ne_zero 2 hzc), zero_add, hn]
  rw [hord] at hfo
  generalize analyticOrderAt (ψ.automorphyDescent 2 r f) 0 = d at hfo
  induction d using ENat.recTopCoe with
  | top =>
    rw [ENat.top_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), add_top] at hfo
    exact absurd hfo (ENat.natCast_ne_top _)
  | coe d =>
    have h' : n = r + d * Nat.card (stabilizer Γ z) := by exact_mod_cast hfo
    refine ⟨d + 1, ?_⟩
    rw [h', ← hr1]
    ring

end

end Paper60.OpusBases.W2
