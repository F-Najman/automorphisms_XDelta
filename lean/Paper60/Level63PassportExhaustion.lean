import Mathlib.Tactic

/-! # Tame passports above a sphere with stabilizer orders 2, 2, 2, 3

For the map from the quotient by the order-96 group to the quotient by the full group,
each fiber above a branch value has a common downstairs stabilizer order. The three
counts record preimages with stabilizer orders one, two, and three. -/

namespace Paper60.Level63.Passport

structure Fiber where
  downstairs : ℕ
  ordinary : ℕ
  double : ℕ
  triple : ℕ
  deriving DecidableEq, Repr

def Fiber.points (f : Fiber) := f.ordinary + f.double + f.triple

/-- Each ramification index is the quotient of the downstairs and upstairs stabilizer orders.
The degree of the fiber is the sum of those indices. -/
def Fiber.HasDegree (n : ℕ) (f : Fiber) : Prop :=
  2 ≤ f.downstairs ∧ (0 < f.double → 2 ∣ f.downstairs) ∧ (0 < f.triple → 3 ∣ f.downstairs) ∧
  6 * n = f.downstairs * (6 * f.ordinary + 3 * f.double + 2 * f.triple)

instance (n : ℕ) (f : Fiber) : Decidable (f.HasDegree n) := by unfold Fiber.HasDegree; infer_instance

/-- Three double points, one triple point, and the genus-zero Riemann–Hurwitz formula. -/
def Totals (n : ℕ) (l : List Fiber) : Prop :=
  (l.map Fiber.double).sum = 3 ∧ (l.map Fiber.triple).sum = 1 ∧
  (l.map Fiber.points).sum + 2 * n = l.length * n + 2

instance (n : ℕ) (l : List Fiber) : Decidable (Totals n l) := by unfold Totals; infer_instance

private theorem sum_bound (n : ℕ) (l : List Fiber) (h : ∀ f ∈ l, f.HasDegree n) :
    6 * (l.map Fiber.points).sum ≤ 3 * (l.length * n) +
      3 * (l.map Fiber.double).sum + 4 * (l.map Fiber.triple).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have hf := h f (by simp)
    have he := Nat.mul_le_mul_right (6 * f.ordinary + 3 * f.double + 2 * f.triple) hf.1
    rw [← hf.2.2.2] at he
    have hi := ih fun i hi ↦ h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul, Fiber.points]
    omega

/-- Riemann–Hurwitz bounds the length of the downstairs signature by four. -/
theorem length_le_four {n : ℕ} (hn : 2 ≤ n) {l : List Fiber}
    (h : ∀ f ∈ l, f.HasDegree n) (ht : Totals n l) : l.length ≤ 4 := by
  have hb := sum_bound n l h
  obtain ⟨hv, hw, hr⟩ := ht
  rw [hv, hw] at hb
  by_contra! hlen
  have hi := Nat.mul_le_mul_right n (show 5 ≤ l.length by omega)
  omega

private def allFibers (n : ℕ) : List Fiber :=
  ((List.range (3*n+1)).flatMap fun e ↦ (List.range (n+1)).flatMap fun u ↦
    (List.range 4).flatMap fun v ↦ (List.range 2).map fun w ↦ (⟨e,u,v,w⟩ : Fiber)).filter
      fun f ↦ decide (f.HasDegree n)

private theorem component_le (v : Fiber → ℕ) {l : List Fiber} {f : Fiber} (hf : f ∈ l) :
    v f ≤ (l.map v).sum := by
  induction l with
  | nil => simp at hf
  | cons a l ih =>
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · simp
    · simpa only [List.map_cons, List.sum_cons] using Nat.le_add_left_of_le (ih hf)

private theorem mem_allFibers {n : ℕ} (hn : 2 ≤ n) {l : List Fiber} (ht : Totals n l)
    {f : Fiber} (hf : f ∈ l) (hd : f.HasDegree n) : f ∈ allFibers n := by
  obtain ⟨hv, hw, _⟩ := ht
  have hvb := component_le Fiber.double hf
  have hwb := component_le Fiber.triple hf
  rw [hv] at hvb
  rw [hw] at hwb
  let t := 6 * f.ordinary + 3 * f.double + 2 * f.triple
  have he : f.downstairs * t = 6 * n := hd.2.2.2.symm
  have ht2 : 2 ≤ t := by
    by_contra! hl
    have hz : t = 0 := by dsimp [t] at *; omega
    rw [hz, Nat.mul_zero] at he
    omega
  have hl := Nat.mul_le_mul_left f.downstairs ht2
  have hu := Nat.mul_le_mul_right t hd.1
  rw [he] at hl hu
  dsimp [t] at hu
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true hd⟩
  apply List.mem_flatMap.mpr
  refine ⟨f.downstairs, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨f.ordinary, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  exact ⟨f.double, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨f.triple, List.mem_range.mpr (by omega), rfl⟩⟩

private def words (fs : List Fiber) : ℕ → List (List Fiber)
  | 0 => [[]]
  | m+1 => fs.flatMap fun f ↦ (words fs m).map (f :: ·)

private theorem mem_words (fs : List Fiber) (l : List Fiber) (h : ∀ f ∈ l, f ∈ fs) :
    l ∈ words fs l.length := by
  induction l with
  | nil => simp [words]
  | cons f l ih =>
    apply List.mem_flatMap.mpr
    exact ⟨f, h f (by simp), List.mem_map.mpr ⟨l, ih (fun i hi ↦ h i (by simp [hi])), rfl⟩⟩

/-- The order and all multiplicities in each possible fiber, up to ordering of the branch
values. In particular there are no covers of indices five or six. -/
def Classified (n : ℕ) (l : List Fiber) : Prop :=
  (n = 2 ∧ l.Perm [⟨2,0,2,0⟩, ⟨4,0,1,0⟩, ⟨6,0,0,1⟩]) ∨
  (n = 3 ∧ l.Perm [⟨2,0,3,0⟩, ⟨3,1,0,0⟩, ⟨9,0,0,1⟩]) ∨
  (n = 4 ∧ l.Perm [⟨2,1,2,0⟩, ⟨3,1,0,1⟩, ⟨8,0,1,0⟩]) ∨
  (n = 7 ∧ l.Perm [⟨2,2,3,0⟩, ⟨3,2,0,1⟩, ⟨7,1,0,0⟩])

instance (n : ℕ) (l : List Fiber) : Decidable (Classified n l) := by
  unfold Classified
  infer_instance

private def check (n : ℕ) : Bool :=
  (List.range 5).all fun m ↦ (words (allFibers n) m).all fun l ↦
    decide (Totals n l → Classified n l)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ n : Fin 8, 2 ≤ n.val → check n.val = true := by decide +kernel

theorem classify {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 7) {l : List Fiber}
    (h : ∀ f ∈ l, f.HasDegree n) (ht : Totals n l) : Classified n l := by
  have hch := checked ⟨n, by omega⟩ hn
  change (List.range 5).all _ = true at hch
  have hm := List.all_eq_true.mp hch l.length (List.mem_range.mpr
    (Nat.lt_succ_of_le (length_le_four hn h ht)))
  have hl := mem_words (allFibers n) l (fun f hf ↦ mem_allFibers hn ht hf (h f hf))
  exact (of_decide_eq_true (List.all_eq_true.mp hm l hl)) ht

/-- A downstairs branch value together with the local ramification index and the upstairs
stabilizer order of each of its preimages, in that order. -/
structure BranchFiber where
  downstairs : ℕ
  preimages : List (ℕ × ℕ)
  deriving Repr

private def marks (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | z :: zs => (if z.2 = a then 1 else 0) + marks a zs

def BranchFiber.profile (b : BranchFiber) : Fiber :=
  ⟨b.downstairs, marks 1 b.preimages, marks 2 b.preimages, marks 3 b.preimages⟩

def BranchFiber.defect (b : BranchFiber) : ℕ := (b.preimages.map (fun p ↦ p.1 - 1)).sum

/-- Local degree, tame multiplicities and stabilizer compatibility for the actual preimages. -/
def BranchFiber.LocalData (n : ℕ) (b : BranchFiber) : Prop :=
  2 ≤ b.downstairs ∧ (b.preimages.map Prod.fst).sum = n ∧ ∀ z ∈ b.preimages,
    1 ≤ z.1 ∧ b.downstairs = z.1 * z.2 ∧ (z.2 = 1 ∨ z.2 = 2 ∨ z.2 = 3)

private theorem count_local (e : ℕ) (l : List (ℕ × ℕ)) (h : ∀ z ∈ l,
    1 ≤ z.1 ∧ e = z.1 * z.2 ∧ (z.2 = 1 ∨ z.2 = 2 ∨ z.2 = 3)) :
    6 * (l.map Prod.fst).sum = e * (6 * marks 1 l + 3 * marks 2 l + 2 * marks 3 l) ∧
    (l.map (fun z ↦ z.1 - 1)).sum + (marks 1 l + marks 2 l + marks 3 l) =
      (l.map Prod.fst).sum ∧
    (0 < marks 2 l → 2 ∣ e) ∧ (0 < marks 3 l → 3 ∣ e) := by
  induction l with
  | nil => simp [marks]
  | cons p l ih =>
    obtain ⟨r,t⟩ := p
    obtain ⟨hr, he, ht⟩ := h (r,t) (by simp)
    obtain ⟨hs,hd,h2,h3⟩ := ih (fun z hz ↦ h z (by simp [hz]))
    change 1 ≤ r at hr
    change e = r * t at he
    change t = 1 ∨ t = 2 ∨ t = 3 at ht
    rcases ht with rfl | rfl | rfl <;>
      simp [marks, Nat.mul_add] <;> simp only [Nat.mul_add] at hs <;> omega

theorem BranchFiber.LocalData.hasDegree {b : BranchFiber} {n : ℕ} (h : b.LocalData n) :
    b.profile.HasDegree n := by
  obtain ⟨he, hn, hlocal⟩ := h
  obtain ⟨hcount, _, h2, h3⟩ := count_local _ _ hlocal
  exact ⟨he, h2, h3, hn ▸ hcount⟩

theorem BranchFiber.LocalData.defect_add_points {b : BranchFiber} {n : ℕ}
    (h : b.LocalData n) : b.defect + b.profile.points = n :=
  (count_local _ _ h.2.2).2.1.trans h.2.1

/-- Complete passport classification starting with all local ramification indices, genuine
fiber degrees, and the total Riemann–Hurwitz defect of a degree-`n` map of spheres. -/
theorem classify_of_ramification_indices {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 7)
    (l : List BranchFiber) (hl : ∀ b ∈ l, b.LocalData n)
    (h₂ : (l.map (fun b ↦ b.profile.double)).sum = 3)
    (h₃ : (l.map (fun b ↦ b.profile.triple)).sum = 1)
    (hRH : (l.map BranchFiber.defect).sum = 2 * n - 2) :
    Classified n (l.map BranchFiber.profile) := by
  have hsum : ∀ a : List BranchFiber, (∀ b ∈ a, b.LocalData n) →
      (a.map BranchFiber.defect).sum + (a.map (fun b ↦ b.profile.points)).sum = a.length * n := by
    intro a
    induction a with
    | nil => simp
    | cons b a ih =>
      intro ha
      have h := (ha b (by simp)).defect_add_points
      have hi := ih fun b hb ↦ ha b (by simp [hb])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      omega
  apply classify hn hn'
  · intro f hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    exact (hl b hb).hasDegree
  · unfold Totals
    simp only [List.map_map, List.length_map, Function.comp_def]
    refine ⟨h₂, h₃, ?_⟩
    have h := hsum l hl
    omega

end Paper60.Level63.Passport
