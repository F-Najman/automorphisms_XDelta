import Paper60.Row40.Net

/-! # The configuration of five discriminant lines over ℚ(√5)

We compute with integral normals. Products of three-by-three minors give
homogeneous cross-ratios. Two such tests suffice to leave only the identity
permutation and the simultaneous swaps of the first and last pairs.
-/

namespace Paper60.Row40.Lines
open Matrix
abbrev R := Zsqrtd 5

def normals : Fin 5 → Fin 3 → R :=
  ![![1,0,1], ![2,1,3], ![1,0,0], ![0,1,Zsqrtd.sqrtd], ![0,1,-Zsqrtd.sqrtd]]

def minor (i j k : Fin 5) : R :=
  let v : Matrix (Fin 3) (Fin 3) R := ![normals i, normals j, normals k]
  v 0 0 * v 1 1 * v 2 2 - v 0 0 * v 1 2 * v 2 1 -
    v 0 1 * v 1 0 * v 2 2 + v 0 1 * v 1 2 * v 2 0 +
    v 0 2 * v 1 0 * v 2 1 - v 0 2 * v 1 1 * v 2 0

/-- The cross-ratio at the line indexed by i, after clearing denominators. -/
def test (i j k l m : Fin 5) (w : R) : Prop :=
  2 * minor i j k * minor i l m = (5 + w) * minor i j l * minor i k m

instance (i j k l m : Fin 5) (w : R) : Decidable (test i j k l m w) := by
  unfold test
  infer_instance

theorem general_position : ∀ i j k : Fin 5,
    minor i j k ≠ 0 ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide +kernel

theorem test₀ : test 0 1 2 3 4 Zsqrtd.sqrtd := by decide +kernel
theorem test₁ : test 1 0 2 3 4 (-Zsqrtd.sqrtd) := by decide +kernel

def distinct (i j k l m : Fin 5) : Prop :=
  (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ m) ∧ (j ≠ k ∧ j ≠ l ∧ j ≠ m) ∧
  (k ≠ l ∧ k ≠ m) ∧ l ≠ m

instance (i j k l m : Fin 5) : Decidable (distinct i j k l m) := by
  unfold distinct
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem permutations : ∀ i j k l m : Fin 5,
    distinct i j k l m →
    test i j k l m Zsqrtd.sqrtd → test j i k l m (-Zsqrtd.sqrtd) →
    (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 ∧ m = 4) ∨
    (i = 1 ∧ j = 0 ∧ k = 2 ∧ l = 4 ∧ m = 3) := by
  decide +kernel

noncomputable section

def root : {r : ℂ // r * r = ((5 : ℤ) : ℂ)} :=
  ⟨(IsAlgClosed.exists_pow_nat_eq ((5 : ℤ) : ℂ) (n := 2) (by decide)).choose,
    by rw [← sq]; exact (IsAlgClosed.exists_pow_nat_eq _ (by decide)).choose_spec⟩

def embed : R →+* ℂ := Zsqrtd.lift root

theorem embed_injective : Function.Injective embed := by
  apply Zsqrtd.lift_injective
  intro n
  by_cases hn : -2 ≤ n ∧ n ≤ 2
  · obtain ⟨hl,hu⟩ := hn
    interval_cases n <;> decide
  · rcases not_and_or.mp hn with h | h <;> nlinarith [show n ≤ -3 ∨ 3 ≤ n by omega]

def w := embed Zsqrtd.sqrtd

theorem w_sq : w ^ 2 = 5 := by
  rw [w, sq, ← map_mul, Zsqrtd.dmuld, map_intCast]
  norm_num

def line (i : Fin 5) : V3 := fun j => embed (normals i j)

theorem det_line (i j k : Fin 5) :
    Matrix.det (show M3 from ![line i, line j, line k]) = embed (minor i j k) := by
  rw [Matrix.det_fin_three]
  simp [line, minor]

end
end Paper60.Row40.Lines
