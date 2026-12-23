import SFTrace25Field
import CheckScanCriterion

/-! # SFTrace25Scan · the N = 25 example in the library's own scan objects (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026.

The library formalizes the scan of §8 (main.tex l. 513–520) in `companions/ogg-port`
(`Paper60.OggPort.Scan`): on each character space `actualSpace N χ = cuspFormCharSpace 2 χ` it
takes the trace of `normOp N ℓ hg = diamondOpCusp 2 (primeDiamond hg)⁻¹ * heckeTCuspNat 2 ℓ *
heckeTCuspNat 2 ℓ` (that is, `⟨ℓ⟩⁻¹T_ℓ²`), and `fullTrace Δ ℓ hg` is the sum of the real parts
over `χ ∈ Δ^⊥`, equal to `Re tr(sumSqOp | S₂(Γ_Δ(N)))` (`trace_comparison`).

* `traceChi_eq_scan`: `traceChi 25 2 … χ` is, by definition, the scan's per-character trace
  (`rfl`).
* `trace_example_25_scan`: the endpoint `trace_example_25_pm` in these terms.
* `fullTrace_25`: `fullTrace Δ 2 = 6` for `Δ = {1, 7, 18, 24}` (Table 1 row 3), i.e. the exact
  `S₂` of `X_Δ(25)`.
-/

set_option autoImplicit false

namespace Paper60.SFTrace25

open Paper60.OggPort.Scan Paper60.CMBridgeWork.DimensionBridge
open Paper60.OpusBases.T1R3 Paper60.IndependentWork.HeckeInclusion

noncomputable section

theorem hg2 : ¬ 2 ∣ 25 := by norm_num

/-- **`traceChi` is the scan's per-character trace** (`normOp` on `actualSpace`). -/
theorem traceChi_eq_scan (χ : DirichletCharacter ℂ 25) :
    traceChi 25 2 Nat.prime_two cop χ =
      LinearMap.trace ℂ (actualSpace 25 χ.toUnitHom)
        ((normOp 25 2 hg2).restrict (normOp_preserves_actual 25 χ.toUnitHom 2 hg2)) :=
  rfl

/-- **l. 517 in the scan's terms**: for every Dirichlet character `χ` mod `25` of order 5,
`dim S₂(25, χ) = 1` and the scan's trace of `⟨2⟩⁻¹T₂²` on `S₂(25, χ)` is `(3 ± √5)/2`. -/
theorem trace_example_25_scan (χ : DirichletCharacter ℂ 25) (hχ : orderOf χ = 5) :
    Module.finrank ℂ (actualSpace 25 χ.toUnitHom) = 1 ∧
    (LinearMap.trace ℂ (actualSpace 25 χ.toUnitHom)
        ((normOp 25 2 hg2).restrict (normOp_preserves_actual 25 χ.toUnitHom 2 hg2)) =
          (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) ∨
      LinearMap.trace ℂ (actualSpace 25 χ.toUnitHom)
        ((normOp 25 2 hg2).restrict (normOp_preserves_actual 25 χ.toUnitHom 2 hg2)) =
          (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)) := by
  rw [← traceChi_eq_scan]
  exact ⟨finrank_eq χ hχ, trace_example_25_pm χ hχ⟩

/-- **The scan's `S₂` for `N = 25`, `Δ = {1, 7, 18, 24}`**: `fullTrace Δ 2 = 6`. -/
theorem fullTrace_25 : fullTrace Da 2 hg2 = 6 := by
  rw [trace_comparison]
  have h := scan_trace_25
  rw [h]
  norm_num

end

end Paper60.SFTrace25

#print axioms Paper60.SFTrace25.traceChi_eq_scan
#print axioms Paper60.SFTrace25.trace_example_25_scan
#print axioms Paper60.SFTrace25.fullTrace_25
