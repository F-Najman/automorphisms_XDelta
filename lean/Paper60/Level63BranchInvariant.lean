import Paper60.Level63SepticObstruction
import Paper60.Level63PassportExhaustion
import TauCeti.NumberTheory.BinaryQuartic.Projective
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-! # The four marked points and the index-two, three, and four obstructions -/

namespace Paper60.Level63.BranchObstruction

open TauCeti
open scoped MatrixGroups
noncomputable section

variable {K : Type*} [Field K]

/-- The projective binary-quartic invariant with the same normalization as the septic test. -/
def HasJ (num den : K) (q : BinaryQuartic K) : Prop :=
  hasQuarticJ num den (q 0) (q 1) (q 2) (q 3) (q 4)

private theorem hasJ_iff (num den : K) (q : BinaryQuartic K) :
    HasJ num den q ↔ num * (4 * q.invI^3 - q.invJ^2) = 6912 * den * q.invI^3 := Iff.rfl

theorem hasJ_changeCoordinates (num den : K) (q : BinaryQuartic K) (g : PGL(2,K)) (u : Kˣ) :
    HasJ num den ((u : K) • (g • q)) ↔ HasJ num den q := by
  rw [hasJ_iff, hasJ_iff, BinaryQuartic.invI_smul, BinaryQuartic.invJ_smul,
    BinaryQuartic.invI_smul_projGenLinGroup, BinaryQuartic.invJ_smul_projGenLinGroup]
  have hu : (u : K)^6 ≠ 0 := pow_ne_zero _ u.ne_zero
  constructor
  · intro h
    apply mul_left_cancel₀ hu
    linear_combination h
  · intro h
    linear_combination (u : K)^6 * h

/-- Reciprocal chart `y = 0` supplies infinity; the other three marked points are 20 and
the two roots of `t² + 12t + 144`. -/
def level63BranchForm : BinaryQuartic K := ![0,1,-8,-96,-2880]

theorem level63BranchForm_eval (x y : K) :
    (level63BranchForm : BinaryQuartic K).eval x y =
      y*(x-20*y)*(x^2+12*x*y+144*y^2) := by
  simp [level63BranchForm, BinaryQuartic.eval_def]
  ring

theorem level63BranchForm_hasJ : HasJ (-2725888 : K) 64827 level63BranchForm := by
  norm_num [HasJ, hasQuarticJ, quarticI, quarticJ, level63BranchForm]

/-- First of the two conjugate finite branch coordinates in the archived pencil, in its
degree-eight coefficient field. -/
def pencilBranchRoot (z : K) : K :=
  (-72*z^7+168*z^6-156*z^5+72*z^4-168*z^3+144*z^2-192*z+48)/5

theorem pencilBranchRoot_equation [CharZero K] (z : K)
    (hz : z^8-3*z^7+4*z^6-3*z^5+3*z^4-3*z^3+4*z^2-3*z+1 = 0) :
    (pencilBranchRoot z)^2+12*pencilBranchRoot z+144 = 0 := by
  unfold pencilBranchRoot
  linear_combination
    ((5184*z^6-8640*z^5+4032*z^4-576*z^3+13392*z^2-3600*z+8784)/25)*hz

theorem pencilBranchRoot_conjugate [CharZero K] (z : K) :
    (72*z^7-168*z^6+156*z^5-72*z^4+168*z^3-144*z^2+192*z-108)/5 =
      -12-pencilBranchRoot z := by unfold pencilBranchRoot; ring

/-- The elliptic double cover of the marked line in the indicated affine coordinate,
with equation `y² = (x-20)(x²+12x+144)`. -/
def branchEllipticCurve : WeierstrassCurve K := ⟨0,-8,0,-96,-2880⟩

instance [CharZero K] : (branchEllipticCurve : WeierstrassCurve K).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [branchEllipticCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem branchEllipticCurve_j [CharZero K] : (branchEllipticCurve : WeierstrassCurve K).j = -2725888 / 64827 := by
  rw [WeierstrassCurve.j_eq]
  norm_num [branchEllipticCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- For a cubic `a x³+b x²+c x+d`, the substitution `X=a*x, Y=a*y` gives a monic
Weierstrass equation with these coefficients. -/
def cubicCover (a b c d : K) : WeierstrassCurve K := ⟨0,b,0,a*c,a^2*d⟩

theorem cubicCover_equation (a b c d x y : K) (h : y^2 = a*x^3+b*x^2+c*x+d) :
    (a*y)^2 = (a*x)^3+b*(a*x)^2+(a*c)*(a*x)+a^2*d := by
  linear_combination a^2*h

/-- When one branch point is at infinity, the binary-quartic invariant is exactly the
ordinary elliptic `j` of the double cover. -/
theorem hasJ_cubic_iff [CharZero K] (a b c d num den : K) [(cubicCover a b c d).IsElliptic] :
    HasJ num den ![0,a,b,c,d] ↔ num = den * (cubicCover a b c d).j := by
  let W := cubicCover a b c d
  have hc : W.c₄ = 16 * quarticI 0 a b c d := by
    simp [W, cubicCover, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, quarticI]
    ring
  have hd : 27 * W.Δ = 16 * (4*(quarticI 0 a b c d)^3-(quarticJ 0 a b c d)^2) := by
    simp [W, cubicCover, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, quarticI, quarticJ]
    ring
  have hn := W.isUnit_Δ.ne_zero
  change hasQuarticJ num den 0 a b c d ↔ num = den * W.j
  unfold hasQuarticJ
  dsimp only
  rw [WeierstrassCurve.j_eq]
  field_simp [hn]
  constructor
  · intro h
    linear_combination (16 / 27) * h + (num / 27) * hd -
      den * (W.c₄^2 + W.c₄ * (16 * quarticI 0 a b c d) + (16 * quarticI 0 a b c d)^2) * hc
  · intro h
    linear_combination (27 / 16) * h - (num / 16) * hd +
      (27 / 16) * den *
        (W.c₄^2 + W.c₄ * (16 * quarticI 0 a b c d) + (16 * quarticI 0 a b c d)^2) * hc

/-- The points `0,∞` and the two roots of `x²=v` in the degree-two normalization. -/
def indexTwoForm (v : K) : BinaryQuartic K := ![0,1,0,-v,0]

/-- Infinity and the three cube roots of `v` in the degree-three normalization. -/
def indexThreeForm (v : K) : BinaryQuartic K := ![0,1,0,0,-v]

/-- The marked simple root 1, the two simple roots in the second critical fiber of
`x³(x-1)`, and infinity. -/
def indexFourForm : BinaryQuartic K := ![0,16,-8,-5,-3]

theorem indexTwoForm_eval (v x y : K) :
    (indexTwoForm v).eval x y = x*y*(x^2-v*y^2) := by
  simp [indexTwoForm, BinaryQuartic.eval_def]; ring

theorem indexThreeForm_eval (v x y : K) :
    (indexThreeForm v).eval x y = y*(x^3-v*y^3) := by
  simp [indexThreeForm, BinaryQuartic.eval_def]; ring

theorem indexFourForm_eval (x y : K) :
    (indexFourForm : BinaryQuartic K).eval x y = y*(x-y)*(16*x^2+8*x*y+3*y^2) := by
  simp [indexFourForm, BinaryQuartic.eval_def]; ring

/-- The degree-four map with a triple zero at zero, a simple zero at one and unique pole at
infinity has its remaining critical point at 3/4. -/
theorem indexFour_criticalFiber (x : K) :
    256*x^3*(x-1)+27 = (4*x-3)^2*(16*x^2+8*x+3) := by ring

theorem indexTwo_hasJ (v : K) : HasJ 1728 1 (indexTwoForm v) := by
  simp [HasJ, hasQuarticJ, quarticI, quarticJ, indexTwoForm]; ring

theorem indexThree_hasJ (v : K) : HasJ 0 1 (indexThreeForm v) := by
  simp [HasJ, hasQuarticJ, quarticI, quarticJ, indexThreeForm]

theorem indexFour_hasJ : HasJ (-219488 : K) 729 indexFourForm := by
  norm_num [HasJ, hasQuarticJ, quarticI, quarticJ, indexFourForm]

section Reduction127

local instance : Fact (Nat.Prime 127) := ⟨by decide⟩

/-- The actual invariant and the three low-index candidates have distinct
reductions at 127. All denominators are units at this prime. -/
theorem branchJ_residues_mod127 :
    ((-2725888 : ZMod 127) / 64827 = 72) ∧
    ((1728 : ZMod 127) / 1 = 77) ∧
    ((0 : ZMod 127) / 1 = 0) ∧
    ((-219488 : ZMod 127) / 729 = 51) := by
  decide +kernel

/-- Compare rational invariants by reducing the integer cross product,
without reducing any characteristic-zero geometric object. -/
theorem j_cross_ne_of_mod127 [CharZero K] (a b c d : ℤ)
    (hb : (b : ZMod 127) ≠ 0) (hd : (d : ZMod 127) ≠ 0)
    (h : (a : ZMod 127) / (b : ZMod 127) ≠ (c : ZMod 127) / (d : ZMod 127)) :
    (a : K) * (d : K) ≠ (c : K) * (b : K) := by
  intro he
  have hint : a*d = c*b := Int.cast_injective (α := K) (by exact_mod_cast he)
  have hred := congrArg (Int.castRingHom (ZMod 127)) hint
  apply h
  apply (div_eq_div_iff hb hd).mpr
  change ((a*d : ℤ) : ZMod 127) = ((c*b : ℤ) : ZMod 127) at hred
  simpa only [Int.cast_mul] using hred

private theorem not_level63_j_of_residue [CharZero K] (q : BinaryQuartic K) (n d : ℤ)
    (hq : HasJ (n : K) (d : K) q) (hd : 4*q.invI^3-q.invJ^2 ≠ 0)
    (hd127 : (d : ZMod 127) ≠ 0)
    (hj : (-2725888 : ZMod 127) / 64827 ≠ (n : ZMod 127) / (d : ZMod 127)) :
    ¬ HasJ (-2725888) 64827 q := by
  intro ha
  have hn := j_cross_ne_of_mod127 (K := K) (-2725888) 64827 n d (by decide) hd127
    (by simpa only [Int.cast_neg, Int.cast_ofNat] using hj)
  apply hn
  apply mul_right_cancel₀ hd
  rw [hasJ_iff] at ha hq
  push_cast
  linear_combination (d : K)*ha - 64827*hq

theorem indexTwo_excludes_level63_j [CharZero K] {v : K} (hv : v ≠ 0) :
    ¬ HasJ (-2725888) 64827 (indexTwoForm v) := by
  apply not_level63_j_of_residue (indexTwoForm v) 1728 1 (by simpa using indexTwo_hasJ v)
  · have h : 4*(indexTwoForm v).invI^3-(indexTwoForm v).invJ^2 = 108*v^3 := by
      simp [BinaryQuartic.invI, BinaryQuartic.invJ, indexTwoForm]
      ring
    rw [h]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv)
  · decide
  · have h := branchJ_residues_mod127
    push_cast
    rw [h.1, h.2.1]
    decide

theorem indexThree_excludes_level63_j [CharZero K] {v : K} (hv : v ≠ 0) :
    ¬ HasJ (-2725888) 64827 (indexThreeForm v) := by
  apply not_level63_j_of_residue (indexThreeForm v) 0 1 (by simpa using indexThree_hasJ v)
  · simp [BinaryQuartic.invI, BinaryQuartic.invJ, indexThreeForm, hv]
  · decide
  · have h := branchJ_residues_mod127
    push_cast
    rw [h.1, h.2.2.1]
    decide

theorem indexFour_excludes_level63_j [CharZero K] : ¬ HasJ (-2725888 : K) 64827 indexFourForm := by
  apply not_level63_j_of_residue indexFourForm (-219488) 729 (by simpa using indexFour_hasJ)
  · norm_num [BinaryQuartic.invI, BinaryQuartic.invJ, quarticI, quarticJ, indexFourForm]
  · decide
  · have h := branchJ_residues_mod127
    push_cast
    rw [h.1, h.2.2.2]
    decide

end Reduction127

/-- In the normalized degree-four passport the double root in the other critical fiber
forces the two simple roots, even if its location and the critical value are unknown. -/
theorem indexFour_fiber_coefficients [CharZero K] (r v a b c : K) (hr : r ≠ 0)
    (h : ∀ x : K, x^3*(x-1)-v = (x-r)^2*(a*x^2+b*x+c)) :
    r = 3/4 ∧ v = -27/256 ∧ a = 1 ∧ b = 1/2 ∧ c = 3/16 := by
  have ha : 1 - a = 0 := by
    linear_combination (h 0)/24 - (h 1)/6 + (h 2)/4 - (h 3)/6 + (h 4)/24
  have hb : -1-b+2*r*a = 0 := by
    linear_combination (-5/12)*(h 0) + (3/2)*(h 1) - 2*(h 2) + (7/6)*(h 3) - (h 4)/4
  have hc : -c+2*r*b-r^2*a = 0 := by
    linear_combination (35/24)*(h 0) - (13/3)*(h 1) + (19/4)*(h 2) - (7/3)*(h 3) + (11/24)*(h 4)
  have hd : 2*r*c-r^2*b = 0 := by
    linear_combination (-25/12)*(h 0) + 4*(h 1) - 3*(h 2) + (4/3)*(h 3) - (h 4)/4
  have he : r^2*(4*r-3) = 0 := by linear_combination hd + 2*r*hc + 3*r^2*hb + 4*r^3*ha
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hr)
  have hr' : r = 3/4 := by linear_combination he'/4
  have ha' : a = 1 := by linear_combination -ha
  subst r a
  have hb' : b = 1/2 := by linear_combination -hb
  subst b
  have hc' : c = 3/16 := by linear_combination -hc
  subst c
  exact ⟨rfl, by linear_combination -(h 0), rfl, rfl, rfl⟩

/-- The marked quartics of the four normalized maps permitted by the passport exhaustion.
For indices four and seven the critical-fiber identities retain the unknown simple roots
through their polynomial coefficients. -/
inductive NormalizedMarkedFiber [CharZero K] : ℕ → BinaryQuartic K → Prop
  | two (v : K) (hv : v ≠ 0) : NormalizedMarkedFiber 2 (indexTwoForm v)
  | three (v : K) (hv : v ≠ 0) : NormalizedMarkedFiber 3 (indexThreeForm v)
  | four (r v a b c : K) (hr : r ≠ 0)
      (fiber : ∀ x : K, x^3*(x-1)-v = (x-r)^2*(a*x^2+b*x+c)) :
      NormalizedMarkedFiber 4 ![0,a,b-a,c-b,-c]
  | seven (c v a b d e : K)
      (fiber : ∀ x : K, septic c x-v = critical c x^2*(a*x^3+b*x^2+d*x+e)) :
      NormalizedMarkedFiber 7 ![a,b-c*a,d-c*b,e-c*d,-c*e]

theorem NormalizedMarkedFiber.excludes_level63_j [CharZero K] {n : ℕ} {q : BinaryQuartic K}
    (h : NormalizedMarkedFiber n q) : ¬ HasJ (-2725888) 64827 q := by
  cases h with
  | two v hv => exact indexTwo_excludes_level63_j hv
  | three v hv => exact indexThree_excludes_level63_j hv
  | four r v a b c hr hf =>
    obtain ⟨_, _, rfl, rfl, rfl⟩ := indexFour_fiber_coefficients r v a b c hr hf
    let u : Kˣ := Units.mk0 ((16 : K)⁻¹) (inv_ne_zero (by norm_num))
    have he : ![(0 : K),1,1/2-1,3/16-1/2,-(3/16)] =
        ((u : K) • ((1 : PGL(2,K)) • (indexFourForm : BinaryQuartic K))) := by
      funext i
      fin_cases i <;> norm_num [indexFourForm, u, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact fun hj ↦ indexFour_excludes_level63_j
      ((hasJ_changeCoordinates _ _ _ (1 : PGL(2,K)) u).mp hj)
  | seven c v a b d e hf => exact septic_fiber_excludes_level63_j c v a b d e hf

/-- Projective renormalization and rescaling of the quartic cannot remove the obstruction. -/
theorem no_normalizedMarkedFiber_of_level63 [CharZero K] (n : ℕ) (g : PGL(2,K)) (u : Kˣ) :
    ¬ NormalizedMarkedFiber n ((u : K) • (g • (level63BranchForm : BinaryQuartic K))) := fun h ↦
  h.excludes_level63_j ((hasJ_changeCoordinates _ _ _ g u).mpr level63BranchForm_hasJ)

/-- Vanishing at infinity, 20, and the two roots of the quadratic determines the binary
quartic up to scalar. Only one root must be supplied, as the other is `-12-r`. -/
theorem eq_smul_level63BranchForm_of_vanish [CharZero K] (q : BinaryQuartic K)
    {r : K} (hr : r^2+12*r+144 = 0)
    (hi : q.eval 1 0 = 0) (h20 : q.eval 20 1 = 0)
    (hq : q.eval r 1 = 0) (hq' : q.eval (-12-r) 1 = 0) :
    q = q 1 • (level63BranchForm : BinaryQuartic K) := by
  have h0 : q 0 = 0 := by simpa [BinaryQuartic.eval_def] using hi
  let s := -12-r
  have hs : s^2+12*s+144 = 0 := by dsimp [s]; linear_combination hr
  have r20 : r ≠ 20 := by rintro rfl; norm_num at hr
  have s20 : s ≠ 20 := by intro h; rw [h] at hs; norm_num at hs
  have hrs : r ≠ s := by
    intro h
    have he : r = -6 := by dsimp [s] at h; linear_combination h/2
    rw [he] at hr; norm_num at hr
  let A := q 2 + 8*q 1
  let B := q 3 + 96*q 1
  let C := q 4 + 2880*q 1
  have rem (x : K) (hx : q.eval x 1 = 0)
      (hp : (x-20)*(x^2+12*x+144) = 0) : A*x^2+B*x+C = 0 := by
    simp only [BinaryQuartic.eval_def, h0, zero_mul, one_pow, mul_one, zero_add] at hx
    dsimp [A,B,C]
    linear_combination hx - q 1 * hp
  have ha := rem 20 h20 (by ring)
  have hb := rem r hq (by rw [hr, mul_zero])
  have hc := rem s hq' (by rw [hs, mul_zero])
  have line (x : K) (hn : x ≠ 20) (hx : A*x^2+B*x+C = 0) : A*(x+20)+B = 0 := by
    have he : (x-20)*(A*(x+20)+B) = 0 := by linear_combination hx-ha
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  have lr := line r r20 hb
  have ls := line s s20 hc
  have he : (r-s)*A = 0 := by linear_combination lr-ls
  have hA := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hrs)
  have hB : B = 0 := by linear_combination lr-(r+20)*hA
  have hC : C = 0 := by linear_combination ha-20^2*hA-20*hB
  dsimp [A,B,C] at hA hB hC
  funext i
  fin_cases i <;> simp [level63BranchForm, h0]
  · linear_combination hA
  · linear_combination hB
  · linear_combination hC

/-- Evaluation-only form of the obstruction. The coordinate change need only take the four
distinct marked points to zeros of the normalized passport form. -/
theorem no_normalizedMarkedFiber_of_four_zeros [CharZero K] {n : ℕ} {q : BinaryQuartic K}
    (h : NormalizedMarkedFiber n q) (g : PGL(2,K)) {r : K} (hr : r^2+12*r+144 = 0)
    (hi : (g • q).eval 1 0 = 0) (h20 : (g • q).eval 20 1 = 0)
    (hq : (g • q).eval r 1 = 0) (hq' : (g • q).eval (-12-r) 1 = 0) : False := by
  let a := (g • q) 1
  have he : g • q = a • (level63BranchForm : BinaryQuartic K) :=
    eq_smul_level63BranchForm_of_vanish _ hr hi h20 hq hq'
  apply h.excludes_level63_j
  apply (hasJ_changeCoordinates (-2725888) 64827 q g 1).mp
  simp only [Units.val_one, one_smul, he]
  rw [hasJ_iff, BinaryQuartic.invI_smul, BinaryQuartic.invJ_smul]
  have h0 := (hasJ_iff (-2725888 : K) 64827 level63BranchForm).mp level63BranchForm_hasJ
  linear_combination a^6 * h0

end
end Paper60.Level63.BranchObstruction
