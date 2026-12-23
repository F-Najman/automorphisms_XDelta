import Paper60.Row33.SturmData

/-! # Three identities on the upper half-plane by the weight-twelve Sturm bound -/
namespace Paper60.Row33
open ModularForm UpperHalfPlane
open scoped UpperHalfPlane
noncomputable section

theorem rel_mf {f : Fin 5 → MF} (hf : HasJets f) (q : Fin 3) :
    rel (fun i j => (f i).mul (f j)) q = (0 : MF12) := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  change n < sturmLength G33 12 at hn
  rw [sturm33] at hn
  let k : Fin 97 := ⟨n,hn⟩
  change PowerSeries.coeff k.val (Q12 (rel (fun i j => (f i).mul (f j)) q)) = PowerSeries.coeff k.val (Q12 0)
  have h := congrArg (Int.cast : ℤ → ℂ) (rel_jet q k)
  fin_cases q <;> simp only [rel, Fin.reduceFinMk, Matrix.cons_val, map_zero, map_sub,
    map_add, coeff_prod hf, Int.cast_add, Int.cast_sub, Int.cast_zero,
    map_nsmul] at h ⊢ <;>
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] at h ⊢ <;> exact h

theorem eval_relations {f : Fin 5 → MF} (hf : HasJets f) (τ : ℍ) :
    quadrics (fun i => f i τ) := by
  let ev : MF12 →+ ℂ :=
    (Pi.evalAddMonoidHom (fun _ : ℍ => ℂ) τ).comp (FunLike.coeAddMonoidHom _ _ _)
  have h (q : Fin 3) := congrArg ev (rel_mf hf q)
  have H (i j : Fin 5) : ev ((f i).mul (f j)) = f i τ * f j τ := rfl
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [rel, Matrix.cons_val, map_add, map_sub, map_zero, H, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat] at h₀ h₁ h₂
  exact ⟨by linear_combination h₀, by linear_combination h₁, by linear_combination h₂⟩

end
end Paper60.Row33
