import Paper60.Row40Hecke.MinusCoeffs
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # Hecke operators on the explicit −1 forms

On S₂(Γ_Δ(40)) the operators `heckeH … p` are restrictions of Tau Ceti's T_p on S₂(Γ₁(40)).
At p = 2, which divides the level, T₂ = U₂ and a_m(U₂f) = a_{2m}(f). At p = 7,
a_m(T₇f) = a_{7m}(f) for 7 ∤ m. Diamond operators commute with them.

The four forms b = (P(ψ₅), U₂P(ψ₅), P(ψ̄₅), U₂P(ψ̄₅)) lie in the −1 eigenspace of δ. Their
coefficients at m = 1, 2, 4, 5 form a Gaussian-integer matrix of determinant −32, and their
coefficients at 7m vanish. -/

namespace Paper60.Row40Hecke.Minus

open UpperHalfPlane TauCeti HeckeRing.GL2 DirichletCharacter ModularForm
open Paper60.IndependentWork.HeckeInclusion PowerSeries

noncomputable section

/-- The coefficient of q^m, as a linear functional on S₂(Γ_Δ(40)). -/
def coeffX (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 40) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH gamma1_le_row16)))

theorem coeffX_apply (m : ℕ) (f : SX) :
    coeffX m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

/-- U₂ = T₂ on S₂(Γ_Δ(40)). -/
def U2X : Module.End ℂ SX := heckeH gamma1_le_row16 row16_le_gamma0 2

/-- The coefficient formula for T_p on S₂(Γ_Δ(40)). -/
theorem coeffX_heckeH (p : ℕ) [NeZero p] (hp : p.Prime) (f : SX) (m : ℕ) :
    coeffX m (heckeH gamma1_le_row16 row16_le_gamma0 p f) = coeffX (p * m) f +
      if p ∣ m then (p : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 p (resH gamma1_le_row16 f) : ℍ → ℂ)).coeff (m / p) else 0 := by
  rw [coeffX_apply, coeffX_apply]
  change (qExpansion 1 (resH gamma1_le_row16 (heckeH gamma1_le_row16 row16_le_gamma0 p f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_row16 f : ℍ → ℂ)).coeff (p * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH gamma1_le_row16 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

theorem coeffX_U2X (f : SX) (m : ℕ) : coeffX m (U2X f) = coeffX (2 * m) f := by
  rw [U2X, coeffX_heckeH 2 Nat.prime_two,
    diamondOpCuspNat_of_not_coprime 2 (by decide : ¬ Nat.Coprime 2 40)]
  simp [qExpansion_zero]

theorem coeffX_T7X (f : SX) {m : ℕ} (hm : ¬ 7 ∣ m) : coeffX m (T7X f) = coeffX (7 * m) f := by
  rw [T7X, coeffX_heckeH 7 (by norm_num)]
  simp [hm]

/-- Diamond operators commute with the Hecke operators on S₂(Γ_Δ(40)). -/
theorem diamondH_heckeH (d : (ZMod 40)ˣ) (p : ℕ) [NeZero p] (f : SX) :
    diamondH gamma1_le_row16 row16_le_gamma0 d (heckeH gamma1_le_row16 row16_le_gamma0 p f) =
      heckeH gamma1_le_row16 row16_le_gamma0 p (diamondH gamma1_le_row16 row16_le_gamma0 d f) := by
  apply resH_injective gamma1_le_row16
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 p d).eq _).symm

theorem delta_heckeH_of_minus (p : ℕ) [NeZero p] {f : SX} (hf : delta f = -f) :
    delta (heckeH gamma1_le_row16 row16_le_gamma0 p f) =
      -heckeH gamma1_le_row16 row16_le_gamma0 p f := by
  rw [delta, diamondH_heckeH, ← delta, hf, map_neg]

/-! ### The four −1 forms -/

private theorem hpsi5 : psi5Z = psi5Z ∨ psi5Z = psi5barZ := Or.inl rfl
private theorem hpsi5bar : psi5barZ = psi5Z ∨ psi5barZ = psi5barZ := Or.inr rfl

private theorem hprim1 : IsPrimitive (psi5Z.ringHomComp GaussianInt.toComplex :
    DirichletCharacter ℂ 5) := psi5_isPrimitive
private theorem hprim2 : IsPrimitive (psi5barZ.ringHomComp GaussianInt.toComplex :
    DirichletCharacter ℂ 5) := psi5bar_isPrimitive

/-- P(ψ₅) on X. -/
def P1 : SX := PX psi5Z hpsi5 hprim1
/-- P(ψ̄₅) on X. -/
def P2 : SX := PX psi5barZ hpsi5bar hprim2

/-- The four −1 forms. -/
def minusBasis : Fin 4 → SX := ![P1, U2X P1, P2, U2X P2]

theorem delta_minusBasis (j : Fin 4) : delta (minusBasis j) = -minusBasis j := by
  have h1 : delta P1 = -P1 := delta_PX _ _ _
  have h2 : delta P2 = -P2 := delta_PX _ _ _
  fin_cases j
  · exact h1
  · exact delta_heckeH_of_minus 2 h1
  · exact h2
  · exact delta_heckeH_of_minus 2 h2

theorem coeffX_P1 (n : ℕ) : coeffX n P1 = GaussianInt.toComplex (coeffPZ psi5Z n) := by
  rw [coeffX_apply, P1, coe_PX, coeff_Pc psi5Z hpsi5]

theorem coeffX_P2 (n : ℕ) : coeffX n P2 = GaussianInt.toComplex (coeffPZ psi5barZ n) := by
  rw [coeffX_apply, P2, coe_PX, coeff_Pc psi5barZ hpsi5bar]

/-- The pivots. -/
def pivotsM : Fin 4 → ℕ := ![1, 2, 4, 5]

/-- The coefficient matrix of the four forms at the pivots, in ℤ[i]. -/
def pivotMatrix : Matrix (Fin 4) (Fin 4) GaussianInt :=
  Matrix.of fun j m ↦
    ![coeffPZ psi5Z (pivotsM m), coeffPZ psi5Z (2 * pivotsM m),
      coeffPZ psi5barZ (pivotsM m), coeffPZ psi5barZ (2 * pivotsM m)] j

theorem coeffX_minusBasis (j m : Fin 4) :
    coeffX (pivotsM m) (minusBasis j) = GaussianInt.toComplex (pivotMatrix j m) := by
  fin_cases j
  · exact coeffX_P1 _
  · exact (coeffX_U2X P1 _).trans (coeffX_P1 _)
  · exact coeffX_P2 _
  · exact (coeffX_U2X P2 _).trans (coeffX_P2 _)

/-- The adjugate of the pivot matrix. -/
def pivotAdj : Matrix (Fin 4) (Fin 4) GaussianInt := !![
  ⟨-24, -8⟩, ⟨-8, -16⟩, ⟨-24, 8⟩, ⟨-8, 16⟩;
  ⟨-8, 8⟩, ⟨0, -8⟩, ⟨-8, -8⟩, ⟨0, 8⟩;
  ⟨0, 8⟩, ⟨-4, -4⟩, ⟨0, -8⟩, ⟨-4, 4⟩;
  ⟨-8, -8⟩, ⟨0, -8⟩, ⟨-8, 8⟩, ⟨0, 8⟩]

theorem pivotMatrix_mul_adj : pivotMatrix * pivotAdj = (-32 : GaussianInt) • 1 := by
  have h : ∀ i j, (pivotMatrix * pivotAdj) i j = ((-32 : GaussianInt) • (1 : Matrix (Fin 4) (Fin 4)
      GaussianInt)) i j := by
    decide +kernel
  exact Matrix.ext h

/-- Vanishing at the pivots forces vanishing of the coefficients. -/
theorem eq_zero_of_pivots (c : Fin 4 → ℂ)
    (h : ∀ m : Fin 4, ∑ j, c j * GaussianInt.toComplex (pivotMatrix j m) = 0) : c = 0 := by
  funext k
  have hMA (j : Fin 4) : ∑ m, GaussianInt.toComplex (pivotMatrix j m) *
      GaussianInt.toComplex (pivotAdj m k) = GaussianInt.toComplex ((pivotMatrix * pivotAdj) j k) := by
    simp [Matrix.mul_apply, map_sum, map_mul]
  have hk : ∑ j, c j * GaussianInt.toComplex ((pivotMatrix * pivotAdj) j k) = 0 := by
    calc ∑ j, c j * GaussianInt.toComplex ((pivotMatrix * pivotAdj) j k)
        = ∑ m, (∑ j, c j * GaussianInt.toComplex (pivotMatrix j m)) *
            GaussianInt.toComplex (pivotAdj m k) := by
          simp_rw [← hMA, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = 0 := by simp [h]
  rw [pivotMatrix_mul_adj, Finset.sum_eq_single k] at hk
  · have h32 : GaussianInt.toComplex (((-32 : GaussianInt) • (1 : Matrix (Fin 4) (Fin 4)
        GaussianInt)) k k) = -32 := by
      simp [Matrix.smul_apply, map_ofNat]
    rw [h32] at hk
    simpa using hk
  · intro j _ hjk
    simp [Matrix.smul_apply, hjk]
  · simp

end
end Paper60.Row40Hecke.Minus
