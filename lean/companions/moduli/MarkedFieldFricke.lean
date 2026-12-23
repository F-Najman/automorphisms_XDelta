import MarkedField
import CheckFrickeCyclotomicDescent

/-!
# The marked field through the Fricke identification

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), step 4 of Codex's
`Paper60-Claude-marked-field.md`. A Fricke intertwiner `w` (as produced by the companion's
`exists_fricke_intertwines_cyclotomicDiamondGalois`) carries the coefficient Galois action to the
twisted action, so the twisted invariants `F^tw` are `w` of the Fourier functions with rational
coefficients (`cyclotomicDiamond_fixed_iff_mem_fricke_rational_range`). Composed with
`generic_marked_field`, the marked field is `L_s = Φ_s (w (F_ℚ))`. Fricke need not fix `j`: the
rational source of the marked `j` is `w⁻¹ (j)`, which `exists_fricke_preimage_j` shows to have
rational coefficients, and `Φ_s (w (w⁻¹ j)) = X`.
-/

set_option autoImplicit false

open ModularCurve AlgebraicCurve Paper60.OggPort

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
  (w : xHFunctionFieldBar M H ≃ₐ[ℚbar] xHFunctionFieldBar M H)
  (hw : ∀ (s : Gal) (x : xHFunctionFieldBar M H),
    w (arithmeticGalois (xHFunctionField M H) s • x) = cyclotomicDiamondGalois M H κ s • w x)

include hw in
/-- `F^tw = w (F_ℚ)`. -/
theorem mem_twistedInvariants_iff_fricke (y : xHFunctionFieldBar M H) :
    y ∈ twistedInvariants M H κ ↔ ∃ (x : xHFunctionFieldBar M H) (f : xHFunctionField M H),
      w x = y ∧ (x : LaurentSeries ℚbar) = coeffEmb ℚbar (f : LaurentSeries ℚ) :=
  cyclotomicDiamond_fixed_iff_mem_fricke_rational_range M H κ w hw y

include hw in
/-- The image of `F^tw` under any `φ` is the image of the rational Fourier functions under
`φ ∘ w`. -/
theorem mem_map_twistedInvariants_iff_fricke {Ω : Type*} [Field Ω] [Algebra ℚbar Ω]
    (φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ω) (z : Ω) :
    z ∈ (twistedInvariants M H κ).map (φ : xHFunctionFieldBar M H →+* Ω) ↔
      ∃ (x : xHFunctionFieldBar M H) (f : xHFunctionField M H),
        (x : LaurentSeries ℚbar) = coeffEmb ℚbar (f : LaurentSeries ℚ) ∧ φ (w x) = z := by
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hz
    obtain ⟨x, f, rfl, hxf⟩ := (mem_twistedInvariants_iff_fricke M H κ w hw y).1 hy
    exact ⟨x, f, hxf, rfl⟩
  · rintro ⟨x, f, hxf, rfl⟩
    exact Subfield.mem_map.2
      ⟨w x, (mem_twistedInvariants_iff_fricke M H κ w hw _).2 ⟨x, f, rfl, hxf⟩, rfl⟩

include hw in
/-- The rational source of the marked `j`: `w⁻¹ (j)` has rational coefficients. -/
theorem exists_fricke_preimage_j (hM2 : 2 ≤ M) :
    ∃ (x : xHFunctionFieldBar M H) (f : xHFunctionField M H),
      (x : LaurentSeries ℚbar) = coeffEmb ℚbar (f : LaurentSeries ℚ) ∧
        ((w x : xHFunctionFieldBar M H) : LaurentSeries ℚbar) = jqModC ℚbar := by
  have hxΔmem : jqModC ℚbar ∈ xHFunctionFieldBar M H := by
    rw [xHFunctionFieldBar_eq]
    exact IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
  obtain ⟨-, -, -, -, -, hjtw⟩ := exists_twisted_orbit_coeff M H κ hM2
  obtain ⟨x, f, hx, hxf⟩ :=
    (mem_twistedInvariants_iff_fricke M H κ w hw ⟨_, hxΔmem⟩).1 (hjtw _ rfl)
  exact ⟨x, f, hxf, by rw [hx]⟩

end Paper60.Descent

#print axioms Paper60.Descent.mem_twistedInvariants_iff_fricke
#print axioms Paper60.Descent.mem_map_twistedInvariants_iff_fricke
#print axioms Paper60.Descent.exists_fricke_preimage_j
