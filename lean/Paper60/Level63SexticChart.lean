import Paper60.Level63QuotientPencil

/-! A chart of the released canonical curve with a quadratic equation in b and
a cubic equation in v over the rational parameter a. Coordinates are in the
original order, normalized by the ninth coordinate. -/

namespace Paper60.Level63.SexticChart

open Matrix CanonicalGenerators CanonicalQExpansion
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]

def coordinates (a b v : K) : Fin 9 → K :=
  ![(a*b-b+2)*v,b^2,(-2*a^2+5*a+2*b-4)*v^2/3,(b+1)*v,a*(b-2)+3,a*v,b,v,1]

def denom (a : K) := 2*a^3-9*a^2+14*a-8

def cubicNum (a b : K) :=
  (2*a^5-9*a^4+12*a^3+13*a^2-48*a+30)*b-4*a^5+24*a^4-57*a^3+49*a^2+21*a-42

omit [CharZero K] in
private theorem scale_cone (t : K) (x : Fin 9 → K) (hx : onConeOver x) :
    onConeOver (t • x) := by
  intro q
  rw [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, hx q, smul_zero, smul_zero]

set_option maxHeartbeats 6000000 in
private theorem normalized (x0 x1 x2 x3 x4 a b v : K) (hv : v ≠ 0)
    (hx : onConeOver ![x0,x1,x2,x3,x4,a*v,b,v,1]) :
    ![x0,x1,x2,x3,x4,a*v,b,v,1] = coordinates a b v ∧
    b^2 = (a^2-a+1)*b-2*a^2+5*a-4 ∧ denom a*v^3 = cubicNum a b := by
  have h0 := hx 6
  have h1 := hx 12
  have h2 := hx 17
  have h3 := hx 19
  have h4 := hx 20
  have hh := hx 3
  have hg := hx 16
  norm_num [vecMul, dotProduct, quadric, quadrics, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 hh hg
  have h0' : x0 = (a*b-b+2)*v := by linear_combination h0/6
  have h1' : x1 = b^2 := by linear_combination h1/6
  have h3' : x3 = (b+1)*v := by linear_combination h3/6
  rw [h3'] at h2
  have h2' : x2 = (-2*a^2+5*a+2*b-4)*v^2/3 := by linear_combination h2/6
  have h4' : x4 = a*(b-2)+3 := by
    apply mul_right_cancel₀ hv
    linear_combination h4/6
  subst x0 x1 x2 x3 x4
  refine ⟨rfl, ?_⟩
  have hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hv)
    linear_combination -hh/6
  refine ⟨hb, ?_⟩
  unfold denom cubicNum
  linear_combination (-3*a+2*b+2)/6*hg +
    (-4*v^3+6*a^3-21*a^2+21*a-b*(6-6*a)+30)/3*hb

/-- The two denominators defining the chart are the eighth and ninth coordinates. -/
theorem of_onCone (x : Fin 9 → K) (hx : onConeOver x) (h7 : x 7 ≠ 0) (h8 : x 8 ≠ 0) :
    let a := x 5 / x 7
    let b := x 6 / x 8
    let v := x 7 / x 8
    projectiveRatios x 8 = coordinates a b v ∧
      b^2 = (a^2-a+1)*b-2*a^2+5*a-4 ∧ denom a*v^3 = cubicNum a b := by
  let y := projectiveRatios x 8
  have hy : y = (x 8)⁻¹ • x := by funext i; simp [y, projectiveRatios, div_eq_mul_inv, mul_comm]
  have hc : onConeOver y := hy ▸ scale_cone _ x hx
  have hr : y = ![y 0,y 1,y 2,y 3,y 4,(x 5/x 7)*(x 7/x 8),x 6/x 8,x 7/x 8,1] := by
    funext j
    fin_cases j <;> simp [y, projectiveRatios, h8]
    field_simp
  rw [hr] at hc
  change y = _ ∧ _
  rw [hr]
  exact normalized _ _ _ _ _ _ _ _ (div_ne_zero h7 h8) hc

theorem denom_ne_of_transcendental (a : K) (h : Transcendental ℂ a) : denom a ≠ 0 := by
  intro hz
  let p : Polynomial ℂ := 2*Polynomial.X^3 - 9*Polynomial.X^2 + 14*Polynomial.X - 8
  have hp : p ≠ 0 := by
    intro he
    have hu := congrArg (Polynomial.eval (0 : ℂ)) he
    norm_num [p] at hu
  apply h
  exact ⟨p, hp, by simpa [p, denom, map_ofNat] using hz⟩

theorem chartParameter_transcendental : Transcendental ℂ (ratioCoord 5 / ratioCoord 7) := by
  intro h
  have he := infinityPlace.ord_eq_zero_of_isAlgebraic h
  rw [infinityPlace.ord_div (ratio_ne_zero _) (ratio_ne_zero _), ratio_ord, ratio_ord] at he
  norm_num [leading] at he

end
end Paper60.Level63.SexticChart
