import Paper60.Level63SexticTower

/-! The characteristic-zero substitution test in the degree-six function-field chart. -/

namespace Paper60.Level63.QuotientPencil.Tower

open CanonicalGenerators CanonicalOrbit MvPolynomial
open scoped BigOperators Matrix MatrixGroups

section Ring

variable {R : Type*} [CommRing R]

private def map2 {S : Type*} [CommRing S] (f : R →+* S) (p : Pair R) : Pair S :=
  (f p.1, f p.2)

def map6 {S : Type*} [CommRing S] (f : R →+* S) : Element R →+ Element S where
  toFun p i := map2 f (p i)
  map_zero' := by ext i <;> simp [map2]
  map_add' _ _ := by ext i <;> simp [map2]

def picked {ι : ℕ} (f : Fin ι → Element R) : Element R := (List.ofFn f).sum

private theorem value_picked (b w : R) {n : ℕ} (f : Fin n → Element R) :
    value b w (picked f) = ∑ i, value b w (f i) := by
  rw [picked, value_list_sum, List.map_ofFn, List.sum_ofFn]
  rfl

def scale (r : R) (u : Element R) : Element R :=
  fun i ↦ (r * (u i).1, r * (u i).2)

private theorem value_scale (b w r : R) (u : Element R) :
    value b w (scale r u) = r * value b w u := by
  simp [scale, value, value2]
  ring

def sparseSection (a : R) (ts : Fin 31 → ℤ × (Fin 6 → Fin 9))
    (x : Fin 9 → Element R) : Element R :=
  picked fun r ↦ scale ((ts r).1 : R)
    (product (bLinear a) (bConstant a) (cubic a) (List.ofFn fun i : Fin 6 ↦ x ((ts r).2 i)))

private theorem value_section (a b w : R)
    (hb : b^2 = bLinear a*b+bConstant a) (hw : w^3 = value2 b (cubic a))
    (ts : Fin 31 → ℤ × (Fin 6 → Fin 9)) (x : Fin 9 → Element R) :
    value b w (sparseSection a ts x) = ∑ r, ((ts r).1 : R) * ∏ j, value b w (x ((ts r).2 j)) := by
  rw [sparseSection, value_picked]
  apply Finset.sum_congr rfl
  intro i _
  rw [value_scale, value_product b w _ _ _ hb hw, List.map_ofFn, List.prod_ofFn]
  rfl

def matrixCoords (A : Matrix (Fin 9) (Fin 9) R) (x : Fin 9 → Element R) :
    Fin 9 → Element R := fun j ↦ picked fun i ↦ scale (A i j) (x i)

private theorem value_matrixCoords (b w : R) (A : Matrix (Fin 9) (Fin 9) R)
    (x : Fin 9 → Element R) :
    (fun j ↦ value b w (matrixCoords A x j)) = (fun j ↦ value b w (x j)) ᵥ* A := by
  funext j
  rw [matrixCoords, value_picked]
  simp [value_scale, Matrix.vecMul, dotProduct, mul_comm]

def mapDifference (a z : R) (g i : Fin 2) : Element R :=
  sparseSection a (sectionTerms i) (matrixCoords (pair z g) (coords a)) -
  scale (CanonicalGenerators.eval z (multiplierCoeffs g)) (sparseSection a (sectionTerms i) (coords a))

theorem map_mapDifference {S : Type*} [CommRing S] (f : R →+* S) (a z : R) (g i : Fin 2) :
    map6 f (mapDifference a z g i) = mapDifference (f a) (f z) g i := by
  have hscale (r : R) (u : Element R) : map6 f (scale r u) = scale (f r) (map6 f u) := by
    ext j <;> simp [map6, map2, scale]
  have hpick {n : ℕ} (p : Fin n → Element R) :
      map6 f (picked p) = picked (fun j ↦ map6 f (p j)) := by
    simp [picked, map_list_sum, List.map_ofFn]
    rfl
  have hscalar (r : R) : map6 f (scalar r) = scalar (f r) := by
    ext j <;> fin_cases j <;> simp [map6, map2, scalar]
  have hmul (s t : R) (c : Pair R) (u v : Element R) :
      map6 f (mul s t c u v) = mul (f s) (f t) (map2 f c) (map6 f u) (map6 f v) := by
    ext j <;> fin_cases j <;> simp [map6, mul, mul2, map2]
  have hprod (s t : R) (c : Pair R) (xs : List (Element R)) :
      map6 f (product s t c xs) = product (f s) (f t) (map2 f c) (xs.map (map6 f)) := by
    induction xs with
    | nil => simp [product, hscalar]
    | cons h xs ih =>
      change map6 f (mul s t c h (product s t c xs)) = _
      rw [hmul, ih]
      rfl
  have hcoords (j : Fin 9) : map6 f (coords a j) = coords (f a) j := by
    ext k <;> fin_cases j <;> fin_cases k <;>
      simp [coords, map6, map2, linear, bConstant, bLinear, scalar, map_ofNat]
  have hpair (j k : Fin 9) : f (pair z g j k) = pair (f z) g j k := by
    fin_cases g <;> simp [pair, gen₁, gen₂, CanonicalGenerators.eval, map_sum, map_mul, map_pow]
  have hmatrix (j : Fin 9) :
      map6 f (matrixCoords (pair z g) (coords a) j) =
        matrixCoords (pair (f z) g) (coords (f a)) j := by
    simp only [matrixCoords, hpick, hscale, hpair, hcoords]
  have hsection (u : Fin 9 → Element R) :
      map6 f (sparseSection a (sectionTerms i) u) =
        sparseSection (f a) (sectionTerms i) (fun j ↦ map6 f (u j)) := by
    simp only [sparseSection, hscale, hpick, hprod, List.map_ofFn, map_intCast,
      bLinear, bConstant, map_add, map_sub, map_one, map_ofNat, map_neg, map2, cubic,
      linear, cubicLinear, cubicConstant, map_mul, map_pow]
    rfl
  simp only [mapDifference, map_sub, hscale, hsection, hmatrix, hcoords, CanonicalGenerators.eval,
    map_sum, map_mul, map_pow, map_intCast]

end Ring

open Polynomial

abbrev Formal := Polynomial (Polynomial ℤ)

noncomputable def octic : Polynomial ℤ :=
  Polynomial.X ^ 8 - 3 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 6 - 3 * Polynomial.X ^ 5 +
    3 * Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1

private noncomputable def formalDifference (g i : Fin 2) : Element Formal :=
  mapDifference Polynomial.X (Polynomial.C Polynomial.X) g i

/-- In the chart, checking the generator identity requires six univariate
coefficient polynomials over the degree-eight root order. -/
def ExactChartCheck (g i : Fin 2) : Prop :=
  ∀ j : Fin 3, Polynomial.C octic ∣ (formalDifference g i j).1 ∧
    Polynomial.C octic ∣ (formalDifference g i j).2

private theorem tower_eq_of_check {K : Type*} [Field K] (a z : K) (hz : rootEquation z)
    (g i : Fin 2) (h : ExactChartCheck g i) : mapDifference a z g i = 0 := by
  let e := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) z) a
  have h₀ : e (Polynomial.C octic) = 0 := by
    rw [show e (Polynomial.C octic) = Polynomial.eval₂RingHom (Int.castRingHom K) z octic by
      simp [e]]
    simpa only [octic, rootEquation, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using hz
  have hd : map6 e (formalDifference g i) = 0 := by
    ext j
    · obtain ⟨q, hq⟩ := (h j).1
      change e (formalDifference g i j).1 = 0
      rw [hq, map_mul, h₀, zero_mul]
    · obtain ⟨q, hq⟩ := (h j).2
      change e (formalDifference g i j).2 = 0
      rw [hq, map_mul, h₀, zero_mul]
  rw [formalDifference, map_mapDifference] at hd
  simpa [e] using hd

/-- The chart's unscaled coordinates in the original order of the released model. -/
def unscaled {K : Type*} [Field K] (a b v : K) : Fin 9 → K :=
  ![(a*b-b+2)*v,b^2,(-2*a^2+5*a+2*b-4)*v^2/3,(b+1)*v,
    a*(b-2)+3,a*v,b,v,1]

private theorem value_coords {K : Type*} [Field K] [CharZero K] (a b v : K)
    (hb : b^2 = bLinear a*b+bConstant a) :
    (fun j ↦ value b (linear a*v) (coords a j)) = (3*linear a^2) • unscaled a b v := by
  funext j
  fin_cases j <;>
    simp [value, value2, coords, scalar, unscaled, hb, Pi.smul_apply, smul_eq_mul, bConstant]
  all_goals field_simp
  all_goals ring

/-- An exact sparse coefficient check for the degree-six chart implies the same
character on its two sextics over any complex-algebra field. -/
theorem semiInvariant_chart_of_difference_zero {K : Type*} [Field K] [Algebra ℂ K]
    (a b v : K) (ha : linear a ≠ 0)
    (hb : b^2 = bLinear a*b+bConstant a)
    (hv : linear a*v^3 = cubicLinear a*b+cubicConstant a)
    (g i : Fin 2) (hd : mapDifference a (algebraMap ℂ K z) g i = 0) :
    aeval (unscaled a b v ᵥ* ((complexGenerator g : M ℂ).map (algebraMap ℂ K)))
      (form (sectionTerms i)) =
    algebraMap ℂ K (multiplier g) * aeval (unscaled a b v) (form (sectionTerms i)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let f := algebraMap ℂ K
  have hs : sparseSection a (sectionTerms i) (matrixCoords (pair (f z) g) (coords a)) =
      scale (CanonicalGenerators.eval (f z) (multiplierCoeffs g)) (sparseSection a (sectionTerms i) (coords a)) :=
    sub_eq_zero.mp hd
  let w := linear a*v
  have hw : w^3 = value2 b (cubic a) := cubic_eq_of_v a b v hv
  have he := congrArg (value b w) hs
  simp_rw [value_scale, value_section a b w hb hw] at he
  have hm := congrFun (value_matrixCoords b w (pair (f z) g) (coords a))
  have hV (j : Fin 9) : value b w (coords a j) = ((3*linear a^2) • unscaled a b v) j :=
    congrFun (value_coords a b v hb) j
  simp_rw [hm, hV] at he
  have hpair : pair (f z) g = (complexGenerator g : M ℂ).map f := by
    apply Matrix.ext
    intro j k
    fin_cases g <;> simp [pair, gen₁, gen₂, CanonicalGenerators.eval, complexGenerator, f,
      map_sum, map_mul, map_pow, map_intCast]
  have hμ : CanonicalGenerators.eval (f z) (multiplierCoeffs g) = f (multiplier g) := by
    simp [multiplier, CanonicalGenerators.eval, map_sum, map_mul, map_pow]
  simp_rw [hpair, hμ, Matrix.smul_vecMul] at he
  have hform (x : Fin 9 → K) :
      aeval x (form (sectionTerms i)) = ∑ r, ((sectionTerms i r).1 : K) *
        ∏ j, x ((sectionTerms i r).2 j) := by simp [form, map_sum, map_prod]
  simp_rw [← hform] at he
  have hom := form_homogeneous (sectionTerms i)
  simp only [hom.aeval_smul_of_algebra, smul_eq_mul] at he
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hscale : ((3 : K)*linear a^2)^6 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero h3 (pow_ne_zero _ ha))
  apply mul_left_cancel₀ hscale
  calc
    _ = _ := he
    _ = _ := by ring

/-- A successful exact coefficient check gives semi-invariance on the chart. -/
theorem semiInvariant_chart_of_check {K : Type*} [Field K] [Algebra ℂ K]
    (a b v : K) (ha : linear a ≠ 0)
    (hb : b^2 = bLinear a*b+bConstant a)
    (hv : linear a*v^3 = cubicLinear a*b+cubicConstant a)
    (g i : Fin 2) (h : ExactChartCheck g i) :
    aeval (unscaled a b v ᵥ* ((complexGenerator g : M ℂ).map (algebraMap ℂ K)))
      (form (sectionTerms i)) =
    algebraMap ℂ K (multiplier g) * aeval (unscaled a b v) (form (sectionTerms i)) := by
  have hr : rootEquation (algebraMap ℂ K z) := by
    have he := congrArg (algebraMap ℂ K) z_rootEquation
    simpa [rootEquation, map_ofNat] using he
  exact semiInvariant_chart_of_difference_zero a b v ha hb hv g i
    (tower_eq_of_check a (algebraMap ℂ K z) hr g i h)

end Paper60.Level63.QuotientPencil.Tower
