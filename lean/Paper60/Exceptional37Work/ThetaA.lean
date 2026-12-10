import Paper60.Exceptional37Work.ThetaGeneric

/-!
# Lattice `A`: the reduced norm form of a maximal order of `B_{37,∞}`

`GA` is an LLL-type reduction of the trace form `Trd(x ȳ)` on the maximal order
`ℤ⟨1, (1+j+k)/2, (i+2j+k)/4, k⟩` of `(−2, −37)_ℚ` (scratch: `ScratchTheta.lean`).  In Lean
only the Gram matrix is used: it is even, of determinant `37²` and level `37`, and positive
definite with `2 vᵀGv ≥ 3 |v|²` (explicit sum of squares), so all vectors of norm `≤ 50` lie in
the box `|vᵢ| ≤ 5`, where they are counted by the kernel.
-/

namespace Paper60.Theta37

open Matrix

def GA : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, -1, -1; 0, 4, -2, 1; -1, -2, 20, 0; -1, 1, 0, 10]

theorem GA_symm : GA.IsSymm := by decide

def adjA : Matrix (Fin 4) (Fin 4) ℤ :=
  !![740, 0, 37, 74; 0, 370, 37, -37; 37, 37, 74, 0; 74, -37, 0, 148]

def MA : Matrix (Fin 4) (Fin 4) ℤ := !![20, 0, 1, 2; 0, 10, 1, -1; 1, 1, 2, 0; 2, -1, 0, 4]

def qA (v : Fin 4 → ℤ) : ℤ :=
  2 * v 0 ^ 2 + 4 * v 1 ^ 2 + 20 * v 2 ^ 2 + 10 * v 3 ^ 2
    - 2 * v 0 * v 2 - 2 * v 0 * v 3 - 4 * v 1 * v 2 + 2 * v 1 * v 3

theorem qf_GA (v : Fin 4 → ℤ) : qf GA v = qA v := by
  simp only [qf, GA, vecMul, dotProduct, Fin.sum_univ_four, qA]
  simp
  ring

theorem qA_lower (v : Fin 4 → ℤ) :
    3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤ 2 * qA v := by
  unfold qA
  nlinarith [sq_nonneg (v 0 - 2 * v 2 - 2 * v 3), sq_nonneg (5 * v 1 - 4 * v 2 + 2 * v 3),
    sq_nonneg (149 * v 2 - 12 * v 3), sq_nonneg (v 3)]

theorem qA_pos (v : Fin 4 → ℤ) (hv : v ≠ 0) : 0 < qf GA v := by
  rw [qf_GA]
  have h := qA_lower v
  have : 1 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hc
    apply hv
    funext i
    have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1)
    have h2 := sq_nonneg (v 2); have h3 := sq_nonneg (v 3)
    fin_cases i <;> simp <;> nlinarith
  linarith

def box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-5 : ℤ) 5

theorem mem_box_of {q : (Fin 4 → ℤ) → ℤ}
    (hq : ∀ v, 3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤ 2 * q v)
    (v : Fin 4 → ℤ) (hv : q v ≤ 50) : v ∈ box := by
  have h := hq v
  rw [box, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1)
  have h2 := sq_nonneg (v 2); have h3 := sq_nonneg (v 3)
  fin_cases i <;> simp <;> constructor <;> nlinarith

def tblA : Fin 26 → ℕ := ![1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16, 4, 16, 16, 26, 20, 26, 16,
  28, 20, 24, 24, 40, 14]

set_option maxRecDepth 100000 in
theorem countA : ∀ m : Fin 26, (box.filter fun v ↦ qA v = 2 * (m : ℤ)).card = tblA m := by
  decide +kernel

theorem dataA : Data GA GA_symm where
  posDef := isPosDef_of GA GA_symm qA_pos
  even := isEven_of GA GA_symm (by decide)
  level := level_eq_37 GA GA_symm adjA (by decide) (by decide) MA
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide) 0 (by decide)
  det := by decide

theorem thetaA_coeff (m : Fin 26) :
    (UpperHalfPlane.qExpansion 1 (thetaForm dataA)).coeff m = (tblA m : ℂ) := by
  rw [thetaForm_coeff]
  have h := representationNumber_eq GA GA_symm (2 * (m : ℤ)) box (fun v hv ↦
    mem_box_of qA_lower v (by rw [← qf_GA, hv]; omega))
  have hc : ((2 * (m : ℤ) : ℤ) : ℚ) = 2 * ((m : ℕ) : ℚ) := by push_cast; ring
  rw [hc] at h
  have hf : (box.filter fun v ↦ qf GA v = 2 * (m : ℤ)) = box.filter fun v ↦ qA v = 2 * (m : ℤ) :=
    Finset.filter_congr fun v _ ↦ by rw [qf_GA]
  rw [h, hf, countA m]

end Paper60.Theta37

#print axioms Paper60.Theta37.thetaA_coeff
