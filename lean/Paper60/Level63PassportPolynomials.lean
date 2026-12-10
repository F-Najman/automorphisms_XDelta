import Paper60.Level63BranchInvariant
import Paper60.Level63PassportCharts

/-! # From the roots in the labeled fibers to normalized marked quartics -/

namespace Paper60.Level63.Passport
open TauCeti BranchObstruction Polynomial
noncomputable section
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- Root multisets in the fibers over zero and one after choosing charts with the
totally ramified place at infinity. The fourth argument lists the marked source points. -/
inductive PolynomialPassport (p : k[X]) : ℕ → List (Option k) → Prop
  | two (a b : k) (zeroFiber : p.roots = {0,0}) (oneFiber : (p-1).roots = {a,b}) :
      PolynomialPassport p 2 [none, some 0,some a,some b]
  | three (a b c : k) (zeroFiber : p.roots = {0,0,0}) (oneFiber : (p-1).roots = {a,b,c}) :
      PolynomialPassport p 3 [none,some a,some b,some c]
  | four (r a b : k) (zeroFiber : p.roots = {0,0,0,1}) (oneFiber : (p-1).roots = {r,r,a,b}) :
      PolynomialPassport p 4 [none,some 1,some a,some b]
  | seven (c r s a b d : k) (hrs : r ≠ s)
      (zeroFiber : p.roots = {0,0,0,1,1,1,c}) (oneFiber : (p-1).roots = {r,r,s,s,a,b,d}) :
      PolynomialPassport p 7 [some c,some a,some b,some d]

/-- Homogeneous evaluation at a finite point or infinity of the projective line. -/
def evalMarked (q : BinaryQuartic k) : Option k → k
  | none => q.eval 1 0
  | some t => q.eval t 1

omit [CharZero k] [IsAlgClosed k] in
private theorem leading_ne {p : k[X]} {a : k} (h : a ∈ p.roots) : p.leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (Polynomial.mem_roots'.mp h).1

omit [CharZero k] in
private theorem monomial_forms {p : k[X]} (n : ℕ) {pts : List k}
    (h0 : p.roots = Multiset.replicate n 0) (hn : 0 < n) (h1 : (p-1).roots = pts) :
    ∃ v : k, v ≠ 0 ∧ ∀ z ∈ pts, z^n = v := by
  let A := p.leadingCoeff
  have ha : A ≠ 0 := leading_ne (a := 0) (by rw [h0]; exact Multiset.mem_replicate.mpr ⟨hn.ne',rfl⟩)
  refine ⟨A⁻¹, inv_ne_zero ha, ?_⟩
  intro z hz
  have hi : z ∈ (p-1).roots := h1 ▸ hz
  have hval := (Polynomial.mem_roots'.mp hi).2
  change (p-1).eval z = 0 at hval
  have he := (IsAlgClosed.splits p).eval_eq_prod_roots z
  rw [h0] at he
  simp only [Multiset.map_replicate, sub_zero, Multiset.prod_replicate] at he
  rw [eval_sub, eval_one, he] at hval
  apply mul_left_cancel₀ ha
  change p.leadingCoeff * z^n = A*A⁻¹
  rw [mul_inv_cancel₀ ha]
  exact sub_eq_zero.mp hval

private theorem four_normal {p : k[X]} (r a b : k)
    (h0 : p.roots = {0,0,0,1}) (h1 : (p-1).roots = {r,r,a,b}) :
    ∃ q : BinaryQuartic k, NormalizedMarkedFiber 4 q ∧
      ∀ t ∈ [none,some 1,some a,some b], evalMarked q t = 0 := by
  let A := p.leadingCoeff
  let D := (p-1).leadingCoeff / A
  have ha : A ≠ 0 := leading_ne (a := 0) (by simp [h0])
  have hd : (p-1).leadingCoeff ≠ 0 := leading_ne (a := r) (by simp [h1])
  have hD : D ≠ 0 := div_ne_zero hd ha
  have basic (x : k) : A*(x^3*(x-1))-1 = (p-1).leadingCoeff*((x-r)^2*(x-a)*(x-b)) := by
    have hu := (IsAlgClosed.splits p).eval_eq_prod_roots x
    have hv := (IsAlgClosed.splits (p-1)).eval_eq_prod_roots x
    simp [h0] at hu
    simp [h1] at hv
    dsimp [A]
    linear_combination hv - hu
  have hr : r ≠ 0 := by rintro rfl; have := basic 0; simp at this
  have fiber (x : k) : x^3*(x-1)-A⁻¹ =
      (x-r)^2*(D*x^2+(-(D*(a+b)))*x+D*a*b) := by
    dsimp [D]
    field_simp [ha]
    linear_combination basic x
  refine ⟨_, .four r A⁻¹ D (-(D*(a+b))) (D*a*b) hr fiber, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  all_goals simp [evalMarked, BinaryQuartic.eval_def]
  all_goals ring

private theorem seven_normal {p : k[X]} (c r s a b d : k) (hrs : r ≠ s)
    (h0 : p.roots = {0,0,0,1,1,1,c}) (h1 : (p-1).roots = {r,r,s,s,a,b,d}) :
    ∃ q : BinaryQuartic k, NormalizedMarkedFiber 7 q ∧
      ∀ t ∈ [some c,some a,some b,some d], evalMarked q t = 0 := by
  let A := p.leadingCoeff
  let D := (p-1).leadingCoeff / (49*A)
  have ha : A ≠ 0 := leading_ne (a := 0) (by simp [h0])
  have hp : p = C A*(X^3*(X-1)^3*(X-C c)) := by
    have h := (IsAlgClosed.splits p).eq_prod_roots
    rw [h0] at h
    simp at h
    dsimp [A]; convert h using 1; ring
  have hq : p-1 = C (p-1).leadingCoeff *((X-C r)^2*(X-C s)^2*(X-C a)*(X-C b)*(X-C d)) := by
    have h := (IsAlgClosed.splits (p-1)).eq_prod_roots
    rw [h1] at h
    simp at h
    convert h using 1; ring
  have basic (x : k) : A * septic c x - 1 =
      (p-1).leadingCoeff*((x-r)^2*(x-s)^2*(x-a)*(x-b)*(x-d)) := by
    have hp' := congrArg (eval x) hp
    have hq' := congrArg (eval x) hq
    simp only [eval_sub, eval_mul, eval_C, eval_one, eval_pow, eval_X] at hp' hq'
    unfold septic
    exact hp' ▸ hq'
  have critical0 (x : k) (hx : x = r ∨ x = s) : critical c x = 0 := by
    have hv : A*septic c x = 1 := by
      have h := basic x
      apply sub_eq_zero.mp
      rcases hx with rfl | rfl <;> simpa using h
    have hx0 : x ≠ 0 := by rintro rfl; simp [septic] at hv
    have hx1 : x-1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at hv; simp [septic] at hv
    have hd0 := congrArg (fun q : k[X] ↦ (derivative q).eval x) hp
    have hd1 := congrArg (fun q : k[X] ↦ (derivative q).eval x) hq
    simp only [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_one,
      derivative_C, Nat.reduceSub, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C,
      eval_add, mul_one, sub_zero, zero_mul, zero_add] at hd0 hd1
    have hvan : (derivative p).eval x = 0 := by
      rcases hx with rfl | rfl <;> simpa using hd1
    have he : (A*(x^2*(x-1)^2))*critical c x = 0 := by
      unfold critical
      linear_combination hvan - hd0
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero ha (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1)))
  have roots (x : k) : critical c x = 7*(x-r)*(x-s) := by
    have hr := critical0 r (.inl rfl)
    have hs := critical0 s (.inr rfl)
    unfold critical at *
    have hlin : (r-s)*(7*(r+s)-(6*c+4)) = 0 := by linear_combination hr-hs
    have hc := (mul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr hrs)
    linear_combination hr + (x-r)*hc
  let f := -(D*(a+b+d))
  let j := D*(a*b+a*d+b*d)
  let m := -(D*a*b*d)
  have fiber (x : k) : septic c x-A⁻¹ =
      (critical c x)^2*(D*x^3+f*x^2+j*x+m) := by
    rw [roots]
    dsimp [f,j,m,D]
    field_simp [ha]
    linear_combination 49*(basic x)
  refine ⟨_, .seven c A⁻¹ D f j m fiber, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  all_goals (simp [evalMarked, BinaryQuartic.eval_def, f,j,m]; ring)

/-- A labeled polynomial map produces the normalized passport form with zeros at all
four marked points, including infinity when marked. -/
theorem PolynomialPassport.normalized {p : k[X]} {n : ℕ} {l : List (Option k)}
    (h : PolynomialPassport p n l) : ∃ q : BinaryQuartic k, NormalizedMarkedFiber n q ∧
      ∀ t ∈ l, evalMarked q t = 0 := by
  cases h with
  | two a b h0 h1 =>
    obtain ⟨v,hv,he⟩ := monomial_forms 2 (pts := [a,b]) (by simpa using h0) (by decide)
      (by exact h1)
    refine ⟨_, .two v hv, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    all_goals simp [evalMarked, indexTwoForm_eval, he a (by simp), he b (by simp)]
  | three a b c h0 h1 =>
    obtain ⟨v,hv,he⟩ := monomial_forms 3 (pts := [a,b,c]) (by simpa using h0) (by decide)
      (by exact h1)
    refine ⟨_, .three v hv, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    all_goals simp [evalMarked, indexThreeForm_eval, he a (by simp), he b (by simp),
      he c (by simp)]
  | four r a b h0 h1 => exact four_normal r a b h0 h1
  | seven c r s a b d hrs h0 h1 => exact seven_normal c r s a b d hrs h0 h1

end
end Paper60.Level63.Passport
