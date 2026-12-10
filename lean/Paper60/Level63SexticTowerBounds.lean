import Paper60.Level63SexticBoundLanguage
import Paper60.Level63SexticPacked

/-! Degree and coefficient-mass estimates for the four sextic substitutions. Each scalar
operation propagates a signed-monomial enclosure through the six-coordinate tower. -/

namespace Paper60.Level63.QuotientPencil.Tower

open Polynomial CanonicalGenerators CanonicalOrbit
open scoped Polynomial

noncomputable section

namespace BoundReplay

abbrev E := Enclosure

private instance (n : ℕ) : OfNat E n := ⟨Enclosure.term 0 0 n⟩
private instance : Add E := ⟨Enclosure.add⟩
private instance : Neg E := ⟨Enclosure.neg⟩
private instance : Sub E := ⟨fun x y ↦ x + -y⟩
private instance : Mul E := ⟨Enclosure.mul⟩
private def pow (x : E) : ℕ → E
  | 0 => 1
  | n+1 => pow x n * x
private instance : Pow E ℕ := ⟨pow⟩

@[simp] private theorem term_val (a z : ℕ) (c : ℤ) :
    (Enclosure.term a z c).val = C (C c * X^a) * X^z := rfl
@[simp] private theorem nat_val (n : ℕ) : (OfNat.ofNat n : E).val = (n : BoundPolynomial) := by
  change termValue (0,0,(n : ℤ)) = _
  simp [termValue]
@[simp] private theorem num0 : (0 : E).val = 0 := by simpa using nat_val 0
@[simp] private theorem num1 : (1 : E).val = 1 := by simpa using nat_val 1
@[simp] private theorem num2 : (2 : E).val = 2 := by simpa using nat_val 2
@[simp] private theorem num3 : (3 : E).val = 3 := by simpa using nat_val 3
@[simp] private theorem num4 : (4 : E).val = 4 := by simpa using nat_val 4
@[simp] private theorem num5 : (5 : E).val = 5 := by simpa using nat_val 5
@[simp] private theorem num6 : (6 : E).val = 6 := by simpa using nat_val 6
@[simp] private theorem num8 : (8 : E).val = 8 := by simpa using nat_val 8
@[simp] private theorem num9 : (9 : E).val = 9 := by simpa using nat_val 9
@[simp] private theorem num12 : (12 : E).val = 12 := by simpa using nat_val 12
@[simp] private theorem num13 : (13 : E).val = 13 := by simpa using nat_val 13
@[simp] private theorem num14 : (14 : E).val = 14 := by simpa using nat_val 14
@[simp] private theorem num21 : (21 : E).val = 21 := by simpa using nat_val 21
@[simp] private theorem num24 : (24 : E).val = 24 := by simpa using nat_val 24
@[simp] private theorem num30 : (30 : E).val = 30 := by simpa using nat_val 30
@[simp] private theorem num42 : (42 : E).val = 42 := by simpa using nat_val 42
@[simp] private theorem num48 : (48 : E).val = 48 := by simpa using nat_val 48
@[simp] private theorem num49 : (49 : E).val = 49 := by simpa using nat_val 49
@[simp] private theorem num57 : (57 : E).val = 57 := by simpa using nat_val 57

@[simp] private theorem add_val (p q : E) : (p+q).val = p.val + q.val := rfl
@[simp] private theorem neg_val (p : E) : (-p).val = -p.val := rfl
@[simp] private theorem sub_val (p q : E) : (p-q).val = p.val - q.val := (sub_eq_add_neg ..).symm
@[simp] private theorem mul_val (p q : E) : (p*q).val = p.val * q.val := rfl
@[simp] private theorem pow_val (p : E) (n : ℕ) : (p^n).val = p.val^n := by
  induction n with
  | zero => exact (nat_val 1).trans (by simp)
  | succ n ih => exact (mul_val (p^n) p).trans (by rw [ih, pow_succ])

private def val2 (x : Pair E) : Pair BoundPolynomial := (x.1.val,x.2.val)
private def val6 (x : Element E) : Element BoundPolynomial := fun i ↦ val2 (x i)

private def a : E := Enclosure.term 1 0 1
@[simp] private theorem a_val : a.val = C X := by simp [a]

private def lin : E := 2*a^3 - 9*a^2 + 14*a - 8
private def bL : E := a^2-a+1
private def bC : E := -2*a^2+5*a-4
private def cL : E := 2*a^5-9*a^4+12*a^3+13*a^2-48*a+30
private def cC : E := -4*a^5+24*a^4-57*a^3+49*a^2+21*a-42
private def cub : Pair E := (lin^2*cC, lin^2*cL)

@[simp] private theorem lin_val : lin.val = linear (C X : BoundPolynomial) := by simp [lin,linear]
@[simp] private theorem bL_val : bL.val = bLinear (C X : BoundPolynomial) := by simp [bL,bLinear]
@[simp] private theorem bC_val : bC.val = bConstant (C X : BoundPolynomial) := by simp [bC,bConstant]
@[simp] private theorem cub_val : val2 cub = cubic (C X : BoundPolynomial) := by
  simp [cub, val2, cL, cC, cubic, cubicLinear, cubicConstant]

private def scal (r : E) : Element E := ![(r, 0), 0, 0]
private def entries : Fin 9 → Element E :=
  let H := 3*lin^2
  ![![0, (6*lin,3*lin*(a-1)), 0],
    ![(H*bC,H*bL), 0, 0],
    ![0, 0, (bC,2)],
    ![0, (3*lin,3*lin), 0],
    ![(H*(3-2*a),H*a), 0, 0],
    ![0, (3*lin*a,0), 0],
    ![(0,H), 0, 0],
    ![0, (3*lin,0), 0],
    scal H]

@[simp] private theorem scal_val (r : E) : val6 (scal r) = scalar r.val := by
  funext j
  fin_cases j <;> simp [scal, scalar, val6, val2]
@[simp] private theorem variables_val (i : Fin 9) :
    val6 (entries i) = coords (C X : BoundPolynomial) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [entries, coords, scal, scalar, val6, val2]

private def prod2 (u v : Pair E) : Pair E :=
  (u.1*v.1 + bC*(u.2*v.2), u.1*v.2+u.2*v.1+bL*(u.2*v.2))
@[simp] private theorem prod2_val (u v : Pair E) :
    val2 (prod2 u v) = mul2 (bLinear (C X : BoundPolynomial)) (bConstant (C X : BoundPolynomial)) (val2 u) (val2 v) := by
  simp [val2, prod2, mul2]

@[simp] private theorem val2_add (u v : Pair E) : val2 (u+v) = val2 u + val2 v := rfl
@[simp] private theorem val6_add (u v : Element E) : val6 (u+v) = val6 u + val6 v := rfl
@[simp] private theorem val6_sub (u v : Element E) : val6 (u-v) = val6 u - val6 v := by
  funext j
  exact Prod.ext (sub_val ..) (sub_val ..)
@[simp] private theorem val6_zero : val6 (0 : Element E) = 0 := by
  funext j
  exact Prod.ext (by exact_mod_cast nat_val 0) (by exact_mod_cast nat_val 0)

private def product6 (u v : Element E) : Element E :=
  let p : Element E := ![prod2 (u 0) (v 0) + prod2 cub (prod2 (u 1) (v 2) + prod2 (u 2) (v 1)),
    prod2 (u 0) (v 1) + prod2 (u 1) (v 0) + prod2 cub (prod2 (u 2) (v 2)),
    prod2 (u 0) (v 2) + prod2 (u 1) (v 1) + prod2 (u 2) (v 0)]
  let v := Vector.ofFn p
  fun i ↦ v.get i

@[simp] private theorem product6_val (u v : Element E) :
    val6 (product6 u v) = mul (bLinear (C X : BoundPolynomial)) (bConstant (C X : BoundPolynomial)) (cubic (C X : BoundPolynomial)) (val6 u) (val6 v) := by
  funext j
  change val2 (product6 u v j) = _
  fin_cases j <;> simp [product6, mul, val6]

private def multiplyList (us : List (Element E)) : Element E := us.foldr product6 (scal 1)
@[simp] private theorem multiplyList_val (us) :
    val6 (multiplyList us) = product (bLinear (C X : BoundPolynomial)) (bConstant (C X : BoundPolynomial)) (cubic (C X : BoundPolynomial)) (us.map val6) := by
  induction us with
  | nil => simp [multiplyList,product]
  | cons u us ih => simp only [multiplyList, List.foldr_cons, product6_val, List.map_cons]
                    exact congrArg _ ih

private def sum6 (us : List (Element E)) := us.foldr (·+·) 0
@[simp] private theorem sum6_val (us) : val6 (sum6 us) = (us.map val6).sum := by
  induction us with
  | nil => exact val6_zero
  | cons u us ih => change val6 (u+sum6 us) = _; simp [ih]

private def scale6 (r : E) (u : Element E) : Element E := fun i ↦ (r*(u i).1,r*(u i).2)
@[simp] private theorem scale6_val (r : E) (u : Element E) :
    val6 (scale6 r u) = scale r.val (val6 u) := rfl

private def section6 (ts : Fin 31 → ℤ × (Fin 6 → Fin 9)) (xs : Fin 9 → Element E) : Element E :=
  sum6 (List.ofFn fun r ↦ scale6 (Enclosure.term 0 0 (ts r).1)
    (multiplyList (List.ofFn fun i : Fin 6 ↦ xs ((ts r).2 i))))

@[simp] private theorem section6_val (ts) (xs) :
    val6 (section6 ts xs) = sparseSection (C X : BoundPolynomial) ts (fun i ↦ val6 (xs i)) := by
  have castTerm (n : ℤ) : C (C n) = (n : BoundPolynomial) := by simp
  simp only [section6, sparseSection, picked, sum6_val, List.map_ofFn, Function.comp_def,
    scale6_val, multiplyList_val, term_val, pow_zero, mul_one, castTerm]

private def zEval (c : Fin 8 → ℤ) : E :=
  (List.ofFn (fun r : Fin 8 ↦ Enclosure.term 0 r.val (c r))).foldr (·+·) 0
private theorem sum_val (us : List E) : (us.foldr (·+·) 0).val = (us.map Enclosure.val).sum := by
  induction us with
  | nil => simp
  | cons u us ih => simp [ih]
@[simp] private theorem zEval_val (c) :
    (zEval c).val = CanonicalGenerators.eval (X : BoundPolynomial) c := by
  rw [zEval, sum_val, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  simp

private def transformed (g : Fin 2) (j : Fin 9) : Element E :=
  sum6 (List.ofFn fun i ↦ scale6 (zEval (![coefficients₁,coefficients₂] g i j)) (entries i))
@[simp] private theorem transformed_val (g j) :
    val6 (transformed g j) = matrixCoords (pair (X : BoundPolynomial) g) (coords (C X : BoundPolynomial)) j := by
  fin_cases g <;> simp [transformed, matrixCoords, picked, pair, gen₁, gen₂]

private def difference (g i : Fin 2) : Element E :=
  section6 (sectionTerms i) (transformed g) -
    scale6 (zEval (multiplierCoeffs g)) (section6 (sectionTerms i) entries)

private theorem difference_val (g i) : val6 (difference g i) = zFormalDifference g i := by
  simp [difference, zFormalDifference,mapDifference]

private def shapeCheck (g i : Fin 2) : Prop := ∀ j : Fin 3,
  (difference g i j).1.shape.within ⟨75,42,10^150⟩ ∧
  (difference g i j).2.shape.within ⟨75,42,10^150⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem bound00 : shapeCheck 0 0 := by
  unfold shapeCheck
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem bound01 : shapeCheck 0 1 := by
  unfold shapeCheck
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem bound10 : shapeCheck 1 0 := by
  unfold shapeCheck
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem bound11 : shapeCheck 1 1 := by
  unfold shapeCheck
  decide +kernel

private theorem shape_bounds (g i : Fin 2) : shapeCheck g i := by
  fin_cases g <;> fin_cases i
  · exact bound00
  · exact bound01
  · exact bound10
  · exact bound11

theorem raw_bounds (g i : Fin 2) (j : Fin 3) :
    RawMonomialBounds ((zFormalDifference g i j).1) ∧ RawMonomialBounds ((zFormalDifference g i j).2) := by
  rw [← difference_val]
  exact ⟨Enclosure.of_within _ _ (shape_bounds g i j).1, Enclosure.of_within _ _ (shape_bounds g i j).2⟩

end BoundReplay

alias zFormalDifference_raw_bounds := BoundReplay.raw_bounds

end
end Paper60.Level63.QuotientPencil.Tower
