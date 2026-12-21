import NormalizerDelta.IndexDelta
import NormalizerDelta.SIota
import NormalizerDelta.StarCount
import Paper60.ClaudeWork.DescentCorollaries

/-!
# Corollary 10.4 (`cor:order`) on the compact analytic curves

Corollary 10.4 of the manuscript revision `71261d1` (Corollary 10.5 of Hexagon 2611.00443v1; the
module and declaration names keep the older number): if `h_Δ = h(N)`, then `Nor(Γ_Δ(N))` is
contained in the normalizer of `Γ₀(N)`, and, when `g_Δ ≥ 2` and `X_Δ(N)` is not one of the curves of
Theorem 1.1, `#Aut(X_Δ(N)) = i_Δ · s_Δ`; if moreover `4 ∤ N` and `9 ∤ N`, then
`s_Δ = #{Q ∥ N : ι_Q(Δ) = Δ}`.

The normalizer statements and the index are those of the normalizer library in `SL₂(ℝ)`
(`NormalizerLean.normG_GammaDeltaR_le_Norm0'`, `NormalizerLean.card_BG_GammaDeltaR'`,
`NormalizerLean.card_BG_GammaDeltaR_of_not_dvd'`, `NormalizerLean.normG_GammaDeltaR_le_Norm0_iff'`).
They are transported here to the projective normalizers in `PSL₂(ℝ)`, which define the modular
automorphisms (`Analytic.IsModular`) of the compact analytic curves, as in
`DescentCorollaries.projective_normalizer_pmOne_le_top`.

* `projective_normalizer_le_top_iff_real`: for `-1 ∈ Δ`, the projective and the real inclusions
  `Nor(Γ_Δ(N)) ≤ Nor(Γ₀(N))` are equivalent.
* `projective_normalizer_le_top_of_hDelta`, `projective_normalizer_le_top_iff`: the inclusion
  holds if `h_Δ = h(N)`, and it holds iff `h'_Δ ∣ h(N)`.
* `modular_descends_of_hDelta`: every modular automorphism of `X_Δ(N)` lies over a modular
  automorphism of `X₀(N)` if `h_Δ = h(N)`; `modular_descends_iff` for the iff with `h'_Δ ∣ h(N)`.
* `card_modularAut_of_hDelta`, `card_modularAut_of_hDelta_of_not_dvd`: the number of modular
  automorphisms is `i_Δ · s_Δ`, resp. `i_Δ · #{Q ∥ N : ι_Q(Δ) = Δ}`.
* `corollary_10_5`, `corollary_10_5_of_not_dvd`: the corollary, conditional on the analytic
  classification (Theorem 1.1).
-/

noncomputable section

open scoped MatrixGroups
open TauCeti

namespace Paper60.ClaudeWork.Corollary105

open Paper60 Paper60.Analytic Paper60.ClaudeWork.DescentModular
  Paper60.ClaudeWork.DescentCorollaries

/-! ## 1. Transport of the normalizer inclusion to `PSL₂(ℝ)` -/

/-- For `Δ = (ℤ/N)ˣ` the real group is the library's `Γ₀(N)`. -/
theorem gammaDeltaReal_top (N : ℕ) : gammaDeltaReal N ⊤ = NormalizerLean.Gamma0R N := by
  rw [gammaDeltaReal, gammaDelta_top']
  rfl

/-- For `-1 ∈ Δ`, the normalizer of `Γ_Δ(N)` in `PSL₂(ℝ)` is contained in that of `Γ₀(N)` iff the
normalizer of `Γ_Δ(N)` in `SL₂(ℝ)` is contained in that of `Γ₀(N)`. -/
theorem projective_normalizer_le_top_iff_real (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) :
    Subgroup.normalizer (projectiveGroup (gammaDelta N Δ) : Set PSL(2, ℝ)) ≤
        Subgroup.normalizer (projectiveGroup (gammaDelta N ⊤) : Set PSL(2, ℝ)) ↔
      NormalizerLean.NormG (NormalizerLean.GammaDeltaR N Δ) ≤ NormalizerLean.Norm0 N := by
  constructor
  · intro hle s hs
    rw [← gammaDeltaReal_eq_normalizerLean] at hs
    have h1 := hle (proj_mem_normalizer N Δ s hs)
    have h2 := mem_normalizer_of_proj_mem N ⊤ (Subgroup.mem_top _) s h1
    rwa [gammaDeltaReal_top] at h2
  · intro hle g hg
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)) g
    have hs := mem_normalizer_of_proj_mem N Δ hΔ s hg
    rw [gammaDeltaReal_eq_normalizerLean] at hs
    have h0 : s ∈ NormalizerLean.Norm0 N := hle hs
    apply proj_mem_normalizer
    rwa [gammaDeltaReal_top]

/-- **Corollary 10.4, first claim.** If `h_Δ = h(N)` (and `-1 ∈ Δ`), the normalizer of `Γ_Δ(N)` in
`PSL₂(ℝ)` is contained in the normalizer of `Γ₀(N)`. -/
theorem projective_normalizer_le_top_of_hDelta (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) (h : NormalizerLean.hDelta N Δ = NormalizerLean.hPart N) :
    Subgroup.normalizer (projectiveGroup (gammaDelta N Δ) : Set PSL(2, ℝ)) ≤
      Subgroup.normalizer (projectiveGroup (gammaDelta N ⊤) : Set PSL(2, ℝ)) :=
  (projective_normalizer_le_top_iff_real N Δ hΔ).mpr
    (NormalizerLean.normG_GammaDeltaR_le_Norm0' Δ h)

/-- The normalizer of `Γ_Δ(N)` in `PSL₂(ℝ)` is contained in the normalizer of `Γ₀(N)` iff
`h'_Δ ∣ h(N)` (`hStar` is `h'_Δ` of §10). -/
theorem projective_normalizer_le_top_iff (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) :
    Subgroup.normalizer (projectiveGroup (gammaDelta N Δ) : Set PSL(2, ℝ)) ≤
        Subgroup.normalizer (projectiveGroup (gammaDelta N ⊤) : Set PSL(2, ℝ)) ↔
      NormalizerLean.hStar N Δ ∣ NormalizerLean.hPart N :=
  (projective_normalizer_le_top_iff_real N Δ hΔ).trans
    (NormalizerLean.normG_GammaDeltaR_le_Norm0_iff' N Δ)

/-! ## 2. Descent of the modular automorphisms -/

/-- **Corollary 10.4, first claim, on the curves.** If `h_Δ = h(N)`, every modular automorphism of
`X_Δ(N)` lies over a modular automorphism of `X₀(N)` under the natural map. -/
theorem modular_descends_of_hDelta (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) (h : NormalizerLean.hDelta N Δ = NormalizerLean.hPart N)
    (u : Analytic.Aut (gammaDelta N Δ)) (hu : Analytic.IsModular u) :
    ∃ v : Analytic.Aut (gammaDelta N ⊤), Analytic.IsModular v ∧
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x) :=
  exists_modular_descent le_top (projective_normalizer_le_top_of_hDelta N Δ hΔ h) u hu

/-- Every element of the normalizer of `Γ_Δ(N)` in `PSL₂(ℝ)` induces an automorphism of `X_Δ(N)`
lying over the automorphism of `X₀(N)` induced by the same element iff `h'_Δ ∣ h(N)`: the left
side says that every such element also normalizes `Γ₀(N)`, and then the two induced
automorphisms are compatible with the natural map (`normalizerAut_descends`). -/
theorem modular_descends_iff (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (∀ g : Subgroup.normalizer (projectiveGroup (gammaDelta N Δ) : Set PSL(2, ℝ)),
      ∃ hg : (g : PSL(2, ℝ)) ∈
          Subgroup.normalizer (projectiveGroup (gammaDelta N ⊤) : Set PSL(2, ℝ)),
        ∀ x, DescentModular.forget le_top (normalizerAut g x) =
          normalizerAut ⟨g, hg⟩ (DescentModular.forget le_top x)) ↔
      NormalizerLean.hStar N Δ ∣ NormalizerLean.hPart N := by
  rw [← projective_normalizer_le_top_iff N Δ hΔ]
  constructor
  · intro H g hg
    exact (H ⟨g, hg⟩).1
  · intro hle g
    exact ⟨hle g.2, normalizerAut_descends le_top g (hle g.2)⟩

/-! ## 3. The number of modular automorphisms -/

/-- **Corollary 10.4, the count of modular automorphisms.** If `h_Δ = h(N)`, `X_Δ(N)` has exactly
`i_Δ · s_Δ` modular automorphisms. -/
theorem card_modularAut_of_hDelta (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) (h : NormalizerLean.hDelta N Δ = NormalizerLean.hPart N) :
    Nat.card {u : Analytic.Aut (gammaDelta N Δ) // Analytic.IsModular u} =
      Δ.index * NormalizerLean.sDelta N Δ := by
  refine (card_modularAut_eq_real_normalizer_relIndex N Δ hΔ).trans ?_
  rw [gammaDeltaReal_eq_normalizerLean]
  exact NormalizerLean.card_BG_GammaDeltaR' Δ h

/-- **Corollary 10.4, the count for `4 ∤ N`, `9 ∤ N`.** If `h_Δ = h(N)`, `4 ∤ N` and `9 ∤ N`, then
`X_Δ(N)` has exactly `i_Δ · #{Q ∥ N : ι_Q(Δ) = Δ}` modular automorphisms. -/
theorem card_modularAut_of_hDelta_of_not_dvd (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) (h : NormalizerLean.hDelta N Δ = NormalizerLean.hPart N)
    (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N) :
    Nat.card {u : Analytic.Aut (gammaDelta N Δ) // Analytic.IsModular u} =
      Δ.index * NormalizerLean.sIota N Δ := by
  rw [card_modularAut_of_hDelta N Δ hΔ h, NormalizerLean.sDelta_eq_sIota' Δ h4 h9]

/-! ## 4. Corollary 10.4 -/

/-- Under the analytic classification, at a nonexceptional pair of genus at least two every
automorphism is modular. -/
theorem all_modular (classification : Paper60.AnalyticClassification) (N : ℕ) [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) (hex : ¬ IsExceptionalLevel N Δ)
    (u : Analytic.Aut (gammaDelta N Δ)) : Analytic.IsModular u := by
  by_contra hu
  exact hex ((classification N Δ hΔ hg).mp ⟨u, hu⟩)

/-- **Corollary 10.4** on the compact analytic curves, conditional on the analytic
classification (Theorem 1.1): if `g_Δ ≥ 2`, `X_Δ(N)` is not exceptional and `h_Δ = h(N)`, then
every automorphism of `X_Δ(N)` lies over an automorphism of `X₀(N)`, and
`#Aut(X_Δ(N)) = i_Δ · s_Δ`. -/
theorem corollary_10_5 (classification : Paper60.AnalyticClassification) (N : ℕ) [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) (hex : ¬ IsExceptionalLevel N Δ)
    (h : NormalizerLean.hDelta N Δ = NormalizerLean.hPart N) :
    (∀ u : Analytic.Aut (gammaDelta N Δ), ∃ v : Analytic.Aut (gammaDelta N ⊤),
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x)) ∧
      Nat.card (Analytic.Aut (gammaDelta N Δ)) = Δ.index * NormalizerLean.sDelta N Δ := by
  have hall := all_modular classification N Δ hΔ hg hex
  refine ⟨fun u => ?_, ?_⟩
  · obtain ⟨v, -, hv⟩ := modular_descends_of_hDelta N Δ hΔ h u (hall u)
    exact ⟨v, hv⟩
  · rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
    exact card_modularAut_of_hDelta N Δ hΔ h

/-- The descent in `corollary_10_5` with the extra information that `v` is modular. -/
theorem corollary_10_5_descends_modular (classification : Paper60.AnalyticClassification)
    (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) (hex : ¬ IsExceptionalLevel N Δ)
    (h : NormalizerLean.hDelta N Δ = NormalizerLean.hPart N)
    (u : Analytic.Aut (gammaDelta N Δ)) :
    ∃ v : Analytic.Aut (gammaDelta N ⊤), Analytic.IsModular v ∧
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x) :=
  modular_descends_of_hDelta N Δ hΔ h u (all_modular classification N Δ hΔ hg hex u)

/-- **Corollary 10.4 for `4 ∤ N`, `9 ∤ N`** (conditional on the analytic classification):
every automorphism of `X_Δ(N)` lies over an automorphism of `X₀(N)`, and
`#Aut(X_Δ(N)) = i_Δ · #{Q ∥ N : ι_Q(Δ) = Δ}`. -/
theorem corollary_10_5_of_not_dvd (classification : Paper60.AnalyticClassification) (N : ℕ)
    [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) (hex : ¬ IsExceptionalLevel N Δ)
    (h : NormalizerLean.hDelta N Δ = NormalizerLean.hPart N) (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N) :
    (∀ u : Analytic.Aut (gammaDelta N Δ), ∃ v : Analytic.Aut (gammaDelta N ⊤),
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x)) ∧
      Nat.card (Analytic.Aut (gammaDelta N Δ)) = Δ.index * NormalizerLean.sIota N Δ := by
  obtain ⟨hdesc, hcard⟩ := corollary_10_5 classification N Δ hΔ hg hex h
  exact ⟨hdesc, hcard.trans (by rw [NormalizerLean.sDelta_eq_sIota' Δ h4 h9])⟩

end Paper60.ClaudeWork.Corollary105
