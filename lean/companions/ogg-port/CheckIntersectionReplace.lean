import CheckIntersectionCauchyKernel

/-! # Changing one point of the evaluation frame -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F]
local notation "Reg" => ↥(regularDifferentials K F)
local notation "ΩF" => Ω[F⁄K]

variable {n : ℕ} (f : Frame K F n)

/-- An auxiliary frame avoiding w may be arranged to agree with f
except at w. Choose a replacement where the dual differential is nonzero. -/
theorem Frame.replace (g : Frame K F n) (j : Fin n) (s : Finset (Place K F))
    (hs : ∀ i, g.point i ∉ s) (h : ∀ i, f.point i ∈ s) :
    ∃ r : Frame K F n, r.point j ∉ s ∧ ∀ i, i ≠ j → r.point i = f.point i := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, g.eval (f.basis j) k ≠ 0 := by
    by_contra! h0
    exact f.basis.ne_zero j (g.eval.injective (by rw [map_zero]; exact funext h0))
  let p := Function.update f.point j (g.point k)
  let L : Reg →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i => if i = j then (LinearMap.proj k).comp g.eval.toLinearMap
      else (LinearMap.proj i).comp f.eval.toLinearMap
  have he (ω : Reg) (i : Fin n) : L ω i = if i = j then g.eval ω k else f.eval ω i := by
    by_cases hi : i = j <;> simp [L, hi]
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro ω hω
    let c := f.eval ω j
    have hc : ω = c • f.basis j := by
      apply f.eval.injective
      ext i
      rw [map_smul, Pi.smul_apply, f.eval_apply (f.basis j), f.value_basis]
      by_cases hi : i = j
      · simp [c, hi]
      · have hv := congrFun hω i
        rw [he, ite_eq_right hi] at hv
        simpa [Ne.symm hi] using hv
    have hv := congrFun hω j
    rw [he, ite_eq_left rfl, hc, map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
    rw [hc, (mul_eq_zero.mp hv).resolve_right hk, zero_smul]
  have : FiniteDimensional K Reg := Module.Finite.of_injective f.eval.toLinearMap f.eval.injective
  have hbij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) f.eval.finrank_eq).mp hinj
  have hp : Function.Injective p := by
    intro i l hel
    by_cases hi : i = j <;> by_cases hl : l = j
    · exact hi.trans hl.symm
    · simp [p, hi, hl] at hel
      exact False.elim (hs k (hel.symm ▸ h l))
    · simp [p, hi, hl] at hel
      exact False.elim (hs k (hel ▸ h i))
    · exact f.injective (by simpa [p, hi, hl] using hel)
  have he' (ω : Reg) (i : Fin n) : L ω i = value (p i) ω := by
    rw [he]
    by_cases hi : i = j <;> simp [p, hi, f.eval_apply, g.eval_apply]
  refine ⟨⟨p, hp, LinearEquiv.ofBijective L ⟨hinj, hbij⟩, he'⟩, ?_, ?_⟩
  · simpa [p] using hs k
  · intro i hi
    exact Function.update_of_ne hi _ _

variable [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
variable (hfg : ∃ x : F, Transcendental K x ∧
  FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)

theorem Frame.kernel_replace (g : Frame K F n) (j : Fin n)
    (he : ∀ i, i ≠ j → g.point i = f.point i) {o w : Place K F}
    (ho : ∀ i, f.point i ≠ o) (hw : ∀ i, f.point i ≠ w)
    (ho' : ∀ i, g.point i ≠ o) (hw' : ∀ i, g.point i ≠ w) :
    f.kernel hfg o w = g.kernel hfg o w -
      value (f.point j) (g.kernel hfg o w) • (f.basis j : ΩF) := by
  rw [f.kernel_change hfg g ho hw ho' hw']
  congr 1
  change _ = (↑(value (f.point j) (g.kernel hfg o w) • f.basis j) : ΩF)
  apply congrArg (fun η : Reg => (η : ΩF))
  apply f.eval.injective
  ext i
  rw [f.eval.apply_symm_apply, map_smul, Pi.smul_apply, f.eval_apply, f.value_basis]
  by_cases hi : i = j
  · simp [hi]
  · rw [ite_eq_right (Ne.symm hi), smul_zero, ← he i hi]
    exact (g.kernel_spec hfg ho' hw').2.2 i

#print axioms Frame.replace
#print axioms Frame.kernel_replace

end
end Paper60.OggPort.Cauchy
