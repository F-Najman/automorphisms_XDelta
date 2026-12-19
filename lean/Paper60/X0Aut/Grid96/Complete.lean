import Paper60.X0Aut.Grid96.Model

/-! The kernel of evaluation on forms of bidegree at most (4,4) is generated
by the model equation. The rank certificate checks all products except x³y⁴. -/
namespace Paper60.X0Aut.Grid96
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
abbrev Vec := Fin 5 → ℂ
local notation "ι" => algebraMap ℂ K

def A : Vec := ![1, 0, -2, 0, 1]
def B : Vec := ![0, 1, 0, 1, 0]
def C : Vec := ![0, 0, 1, 0, 0]
def D : Vec := ![-1, 0, 0, 0, 1]
def F (i j : Fin 5) : ℂ := A i*C j + B i*D j

def ev (p : Vec) : K := ∑ i, ι (p i) * x^i.val
def evY (p : Vec) : K := ∑ i, ι (p i) * y^i.val
def eval (c : Fin 5 → Vec) : K := ∑ i, ∑ j, ι (c i j) * x^i.val * y^j.val

theorem eval_outer (p q r s : Vec) :
    eval (fun i j => p i * r j + q i * s j) = ev p * evY r + ev q * evY s := by
  simp only [eval, ev, evY, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_add, map_mul, map_mul]
  ring

theorem eval_F : eval F = 0 := by
  unfold F
  rw [eval_outer]
  norm_num [ev, evY, Fin.sum_univ_succ, A, B, C, D]
  rw [map_ofNat]
  linear_combination model

def row (k : Fin 24) : Fin 5 := ⟨(k.val + if k.val < 19 then 0 else 1) / 5, by split <;> omega⟩
def col (k : Fin 24) : Fin 5 := ⟨(k.val + if k.val < 19 then 0 else 1) % 5, by omega⟩

private theorem index_check : ∀ k, (pairs k).1.val / 3 + (pairs k).2.val / 3 = (row k).val ∧
    (pairs k).1.val % 3 + (pairs k).2.val % 3 = (col k).val := by decide +kernel

theorem prod_formula (k : Fin 24) : r (pairs k).1 * r (pairs k).2 =
    (r 0)^2 * x^(row k).val * y^(col k).val := by
  rw [grid (pairs k).1, grid (pairs k).2, ← (index_check k).1, ← (index_check k).2,
    pow_add, pow_add]
  ring

private theorem sum_without (c : Fin 5 → Vec) (hc : c 3 4 = 0) :
    ∑ k, ι (c (row k) (col k)) * x^(row k).val * y^(col k).val = eval c := by
  simp only [eval, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  norm_num [row, col, hc, Fin.sum_univ_succ, add_assoc]

theorem complete (c : Fin 5 → Vec) (hc : eval c = 0) :
    ∃ l : ℂ, ∀ i j, c i j = l * F i j := by
  let l := c 3 4
  let d : Fin 5 → Vec := fun i j => c i j - l * F i j
  have hd : d 3 4 = 0 := by norm_num [d,l,F,A,B,C,D]
  have hz : eval d = 0 := by
    have e : eval d = eval c - ι l * eval F := by
      simp only [eval, d, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [map_sub,map_mul]
      ring
    rw [e, hc, eval_F, mul_zero, sub_zero]
  have ht : ∀ k, d (row k) (col k) = 0 := by
    apply Fintype.linearIndependent_iff.mp products_r_independent (fun k => d (row k) (col k))
    rw [← mul_zero ((r 0)^2), ← hz, ← sum_without d hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Algebra.smul_def, prod_formula]
    ring
  have hcov : ∀ i j : Fin 5, (i = 3 ∧ j = 4) ∨ ∃ k, row k = i ∧ col k = j := by decide +kernel
  refine ⟨l, fun i j => sub_eq_zero.mp ?_⟩
  rcases hcov i j with ⟨rfl,rfl⟩|⟨k,rfl,rfl⟩
  · exact hd
  · exact ht k

end
end Paper60.X0Aut.Grid96
