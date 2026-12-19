import Paper60.OpusBases.DP6.LieData

/-! # The Lie algebra of the binomial quadrics and its normalizer

* `diagAff_of_lie`: if `Xᵀ B_l + B_l X` lies in the span `QS` of the binomials for every `l`, then
  `X` is diagonal with affine diagonal `X i i = X 0 0 + (X 1 1 − X 0 0) w1 i + (X 3 3 − X 0 0) w2 i`,
  i.e. `X ∈ ⟨1, D1, D2⟩`. The proof combines the torus-restriction equations with the kernel-checked
  sparse certificates of `DP6.LieData`.
* `lie_conj`: an invertible `A` transporting `QS` normalizes this Lie algebra: `A⁻¹ D A` satisfies
  the hypothesis of `diagAff_of_lie` for `D = D1, D2`.
-/

namespace Paper60.OpusBases.DP6

open Matrix Finset

/-- `X` is diagonal, with diagonal an affine function of the weights. -/
def DiagAff (X : Matrix (Fin 7) (Fin 7) ℂ) : Prop :=
  (∀ a b, a ≠ b → X a b = 0) ∧
    ∀ i, X i i = X 0 0 + (X 1 1 - X 0 0) * (w1 i : ℂ) + (X 3 3 - X 0 0) * (w2 i : ℂ)

theorem off_ok (a b : Fin 7) (h : a ≠ b) : certOK (lamOff a b) (dOff a b) (offT a b) = true := by
  have := off_check
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq] at this
  exact (this a b).resolve_left h

theorem diag_ok (i : Fin 7) : certOK (lamDiag i) (dDiag i) (diagT i) = true := by
  have := diag_check
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at this
  exact this i

theorem sum_offT (X : Matrix (Fin 7) (Fin 7) ℂ) (a b : Fin 7) :
    ∑ a', ∑ b', ((offT a b a' b' : ℤ) : ℂ) * X a' b' = X a b := by
  simp [offT, ite_and]

theorem sum_diagT (X : Matrix (Fin 7) (Fin 7) ℂ) (i : Fin 7) :
    ∑ a, ∑ b, ((diagT i a b : ℤ) : ℂ) * X a b =
      X i i - X 0 0 - (w1 i : ℂ) * (X 1 1 - X 0 0) - (w2 i : ℂ) * (X 3 3 - X 0 0) := by
  fin_cases i <;> simp [diagT, Fin.sum_univ_seven, w1, w2] <;> ring

/-- **The Lie algebra of the binomials** is `⟨1, D1, D2⟩`. -/
theorem diagAff_of_lie {X : Matrix (Fin 7) (Fin 7) ℂ} (hX : ∀ l, Xᵀ * B l + B l * X ∈ QS) :
    DiagAff X := by
  refine ⟨fun a b h => ?_, fun i => ?_⟩
  · have := of_cert hX (off_ok a b h)
    rwa [sum_offT] at this
  · have := of_cert hX (diag_ok i)
    rw [sum_diagT] at this
    linear_combination this

/-- **Normalizer.** If `A` is invertible and transports `QS`, then `A⁻¹ D A` satisfies the Lie
hypothesis for every `D` preserving `QS` infinitesimally. -/
theorem lie_conj {A D : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres QS A) (hdet : A.det ≠ 0)
    (hD : ∀ E ∈ QS, Dᵀ * E + E * D ∈ QS) (l : Fin 9) :
    (A⁻¹ * D * A)ᵀ * B l + B l * (A⁻¹ * D * A) ∈ QS := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have h1 : (A⁻¹)ᵀ * Aᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hu, transpose_one]
  have h2 : A * A⁻¹ = 1 := mul_nonsing_inv _ hu
  have h3 : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hu, transpose_one]
  have h4 : A⁻¹ * A = 1 := nonsing_inv_mul _ hu
  obtain ⟨E', hE'def⟩ : ∃ E', E' = (A⁻¹)ᵀ * B l * A⁻¹ := ⟨_, rfl⟩
  have hE' : E' ∈ QS := hE'def ▸ (hA.inv hdet) _ (B_mem_QS l)
  have hB : B l = Aᵀ * E' * A := by
    rw [hE'def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h4,
      Matrix.mul_one]
  have p1 : Aᵀ * (Dᵀ * (A⁻¹)ᵀ) * (Aᵀ * E' * A) = Aᵀ * (Dᵀ * E') * A := by
    calc Aᵀ * (Dᵀ * (A⁻¹)ᵀ) * (Aᵀ * E' * A) = Aᵀ * Dᵀ * ((A⁻¹)ᵀ * Aᵀ) * E' * A := by
          simp only [Matrix.mul_assoc]
      _ = Aᵀ * (Dᵀ * E') * A := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have p2 : Aᵀ * E' * A * (A⁻¹ * D * A) = Aᵀ * (E' * D) * A := by
    calc Aᵀ * E' * A * (A⁻¹ * D * A) = Aᵀ * E' * (A * A⁻¹) * D * A := by
          simp only [Matrix.mul_assoc]
      _ = Aᵀ * (E' * D) * A := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have key : (A⁻¹ * D * A)ᵀ * B l + B l * (A⁻¹ * D * A) = Aᵀ * (Dᵀ * E' + E' * D) * A := by
    rw [hB, transpose_mul, transpose_mul, p1, p2, Matrix.mul_add, Matrix.add_mul]
  rw [key]
  exact hA _ (hD _ hE')

/-- `A⁻¹ D1 A` and `A⁻¹ D2 A` are diagonal-affine. -/
theorem diagAff_conj {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres QS A) (hdet : A.det ≠ 0) :
    DiagAff (A⁻¹ * D1 * A) ∧ DiagAff (A⁻¹ * D2 * A) :=
  ⟨diagAff_of_lie (lie_conj hA hdet fun _ hE => D1_lie_QS hE),
    diagAff_of_lie (lie_conj hA hdet fun _ hE => D2_lie_QS hE)⟩

end Paper60.OpusBases.DP6
