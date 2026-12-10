import Paper60.Level63SexticInvariance

/-! Six-coordinate arithmetic for the degree-six function-field chart. The
quadratic coordinate satisfies b²=s b+t and the cubic coordinate satisfies
w³=c₀+c₁ b. Both relations are monic, so the replay requires no divisions. -/

namespace Paper60.Level63.QuotientPencil.Tower

open scoped BigOperators

abbrev Pair (R : Type*) := R × R
abbrev Element (R : Type*) := Fin 3 → Pair R

section Ring

variable {R : Type*} [CommRing R]

def value2 (b : R) (u : Pair R) : R := u.1 + u.2 * b

def mul2 (s t : R) (u v : Pair R) : Pair R :=
  (u.1 * v.1 + t * (u.2 * v.2), u.1 * v.2 + u.2 * v.1 + s * (u.2 * v.2))

theorem value2_add (b : R) (u v : Pair R) :
    value2 b (u + v) = value2 b u + value2 b v := by
  simp [value2, add_mul]
  ring

theorem value2_mul (b s t : R) (h : b^2 = s*b+t) (u v : Pair R) :
    value2 b (mul2 s t u v) = value2 b u * value2 b v := by
  unfold value2 mul2
  dsimp only
  linear_combination -(u.2 * v.2) * h

def value (b w : R) (x : Element R) : R :=
  value2 b (x 0) + value2 b (x 1) * w + value2 b (x 2) * w^2

def store (p : Element R) : Element R :=
  let v := Vector.ofFn p
  fun i ↦ v.get i

@[simp] theorem store_eq (p : Element R) : store p = p := by
  funext i
  simp [store]

def mul (s t : R) (c : Pair R) (u v : Element R) : Element R :=
  let m := mul2 s t
  store ![m (u 0) (v 0) + m c (m (u 1) (v 2) + m (u 2) (v 1)),
    m (u 0) (v 1) + m (u 1) (v 0) + m c (m (u 2) (v 2)),
    m (u 0) (v 2) + m (u 1) (v 1) + m (u 2) (v 0)]

def scalar (r : R) : Element R := ![(r, 0), 0, 0]

@[simp] theorem value_scalar (b w r : R) : value b w (scalar r) = r := by
  simp [value, value2, scalar]

@[simp] theorem value_add (b w : R) (u v : Element R) :
    value b w (u + v) = value b w u + value b w v := by
  simp [value, value2_add, add_mul]
  ring

@[simp] theorem value_zero (b w : R) : value b w (0 : Element R) = 0 := by
  simp [value, value2]

theorem value_mul (b w s t : R) (c : Pair R)
    (hb : b^2 = s*b+t) (hw : w^3 = value2 b c) (u v : Element R) :
    value b w (mul s t c u v) = value b w u * value b w v := by
  simp [value, mul, value2_add, value2_mul b s t hb]
  linear_combination
    -(value2 b (u 1) * value2 b (v 2) + value2 b (u 2) * value2 b (v 1) +
      value2 b (u 2) * value2 b (v 2) * w) * hw

/-- Multiply a list of representatives with no quotient-ring operations in the evaluator. -/
def product (s t : R) (c : Pair R) (xs : List (Element R)) : Element R :=
  xs.foldr (mul s t c) (scalar 1)

theorem value_product (b w s t : R) (c : Pair R)
    (hb : b^2 = s*b+t) (hw : w^3 = value2 b c) (xs : List (Element R)) :
    value b w (product s t c xs) = (xs.map (value b w)).prod := by
  induction xs with
  | nil => simp [product]
  | cons u us ih =>
    change value b w (mul s t c u (product s t c us)) = _
    rw [value_mul b w s t c hb hw, ih, List.map_cons, List.prod_cons]

theorem value_list_sum (b w : R) (xs : List (Element R)) :
    value b w xs.sum = (xs.map (value b w)).sum := by
  induction xs with
  | nil => simp
  | cons u us ih => simp [ih]

end Ring

section Chart

variable {R : Type*} [CommRing R]

def linear (a : R) : R := 2*a^3 - 9*a^2 + 14*a - 8
def bLinear (a : R) : R := a^2-a+1
def bConstant (a : R) : R := -2*a^2+5*a-4
def cubicLinear (a : R) : R := 2*a^5-9*a^4+12*a^3+13*a^2-48*a+30
def cubicConstant (a : R) : R := -4*a^5+24*a^4-57*a^3+49*a^2+21*a-42

def cubic (a : R) : Pair R :=
  (linear a ^ 2 * cubicConstant a, linear a ^ 2 * cubicLinear a)

/-- The projective coordinates on the chart, with the common factor 3 L(a)²
cleared and w=L(a)v. -/
def coords (a : R) : Fin 9 → Element R :=
  let L := linear a
  let H := 3*L^2
  ![![0, (6*L,3*L*(a-1)), 0],
    ![(H*bConstant a,H*bLinear a), 0, 0],
    ![0, 0, (bConstant a,2)],
    ![0, (3*L,3*L), 0],
    ![(H*(3-2*a),H*a), 0, 0],
    ![0, (3*L*a,0), 0],
    ![(0,H), 0, 0],
    ![0, (3*L,0), 0],
    scalar H]

theorem cubic_eq_of_v (a b v : R)
    (hv : linear a * v^3 = cubicLinear a * b + cubicConstant a) :
    (linear a * v)^3 = value2 b (cubic a) := by
  simp [value2, cubic]
  linear_combination linear a ^ 2 * hv

end Chart

end Paper60.Level63.QuotientPencil.Tower
