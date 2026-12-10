import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! The septic passport for a possible index-seven overgroup. The unique pole is placed
at infinity and the two triple roots at zero and one. The two other critical points
must lie in one fiber, so their quadratic factor occurs squared. -/

namespace Paper60.Level63.BranchObstruction

section
variable {K : Type*} [Field K] [CharZero K]

def critical (c x : K) := 7*x^2-(6*c+4)*x+3*c
def septic (c x : K) := x^3*(x-1)^3*(x-c)
def candidate (c : K) := (4*c^2-11*c+8)*(4*c^2+3*c+1)
def quarticI (a b d e f : K) := 12*a*f-3*b*e+d^2
def quarticJ (a b d e f : K) := 72*a*d*f+9*b*d*e-27*a*e^2-27*b^2*f-2*d^3

set_option maxHeartbeats 4000000 in
/-- Coefficient comparison in the fiber with two double roots. The remaining
three simple roots lie in the cubic with coefficients a,b,d,e. -/
theorem septic_fiber_coefficients (c v a b d e : K)
    (h : ∀ x : K, septic c x - v = critical c x ^ 2 * (a*x^3+b*x^2+d*x+e)) :
    candidate c = 0 ∧
    16807*a = 343 ∧
    16807*b = 49 * (5 * c - 13) ∧
    16807*d = 7 * (24 * c^2 - 59 * c + 27) ∧
    16807*e = 3 * (36 * c^3 - 82 * c^2 + 27 * c + 27) := by
  simp only [septic, critical] at h
  have h7 : 1 - 49 * a = 0 := by
    linear_combination (-1/5040) * (h 0) + (1/720) * (h 1) + (-1/240) * (h 2) + (1/144) * (h 3) + (-1/144) * (h 4) + (1/240) * (h 5) + (-1/720) * (h 6) + (1/5040) * (h 7)
  have h6 : 84 * a * c + 56 * a - 49 * b - c - 3 = 0 := by
    linear_combination (1/180) * (h 0) + (-3/80) * (h 1) + (13/120) * (h 2) + (-25/144) * (h 3) + (1/6) * (h 4) + (-23/240) * (h 5) + (11/360) * (h 6) + (-1/240) * (h 7)
  have h5 : -36 * a * c^2 - 90 * a * c - 16 * a + 84 * b * c + 56 * b + 3 * c - 49 * d + 3 = 0 := by
    linear_combination (-23/360) * (h 0) + (59/144) * (h 1) + (-9/8) * (h 2) + (247/144) * (h 3) + (-113/72) * (h 4) + (69/80) * (h 5) + (-19/72) * (h 6) + (5/144) * (h 7)
  have h4 : 36 * a * c^2 + 24 * a * c - 36 * b * c^2 - 90 * b * c - 16 * b + 84 * c * d - 3 * c + 56 * d - 49 * e - 1 = 0 := by
    linear_combination (7/18) * (h 0) + (-37/16) * (h 1) + (71/12) * (h 2) + (-1219/144) * (h 3) + (22/3) * (h 4) + (-185/48) * (h 5) + (41/36) * (h 6) + (-7/48) * (h 7)
  have h3 : -9 * a * c^2 + 36 * b * c^2 + 24 * b * c - 36 * c^2 * d - 90 * c * d + 84 * c * e + c - 16 * d + 56 * e = 0 := by
    linear_combination (-967/720) * (h 0) + (319/45) * (h 1) + (-3929/240) * (h 2) + (389/18) * (h 3) + (-2545/144) * (h 4) + (134/15) * (h 5) + (-1849/720) * (h 6) + (29/90) * (h 7)
  unfold candidate
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (2401/27) * h3 + (1372 * (3 * c + 2)/27) * h4 + (98 * (18 * c^2 + 17 * c + 8)/9) * h5 + (28 * (3 * c + 2) * (72 * c^2 + 33 * c + 32)/27) * h6 + ((6480 * c^4 + 8208 * c^3 + 6507 * c^2 + 3648 * c + 1280)/27) * h7
  · linear_combination (-343) * h7
  · linear_combination (-343) * h6 + (-196 * (3 * c + 2)) * h7
  · linear_combination (-343) * h5 + (-196 * (3 * c + 2)) * h6 + (-42 * (18 * c^2 + 17 * c + 8)) * h7
  · linear_combination (-343) * h4 + (-196 * (3 * c + 2)) * h5 + (-42 * (18 * c^2 + 17 * c + 8)) * h6 + (-4 * (3 * c + 2) * (72 * c^2 + 33 * c + 32)) * h7

/-- Cross-multiplied ordinary elliptic j-invariant of four unordered points.
The binary quartic has coefficients a,b,d,e,f in descending order. -/
def hasQuarticJ (num den a b d e f : K) : Prop :=
  let I := quarticI a b d e f
  let J := quarticJ a b d e f
  num*(4*I^3-J^2) = 6912*den*I^3

omit [CharZero K] in
private theorem scale_quarticJ {num den a b d e f : K} (t : K)
    (h : hasQuarticJ num den a b d e f) :
    hasQuarticJ num den (t*a) (t*b) (t*d) (t*e) (t*f) := by
  unfold hasQuarticJ quarticI quarticJ at *
  dsimp only at *
  linear_combination t^6*h


set_option maxHeartbeats 4000000 in
/-- The j-invariant of a nonsingular four-point source in the septic passport
satisfies this integral quadratic relation in homogeneous coordinates. -/
theorem normalized_septic_j_equation (c num den : K) (hc : candidate c = 0)
    (j : hasQuarticJ num den (343) (-49 * (2 * c + 13)) (-7 * (11 * c^2 - 32 * c - 27)) (-(4 * c - 9) * (15 * c^2 - 8 * c + 9)) (-3 * c * (36 * c^3 - 82 * c^2 + 27 * c + 27))) :
    136048896*num^2 - 5322545245611*num*den + 123307279797010432*den^2 = 0 := by
  unfold hasQuarticJ at j
  dsimp only at j
  rcases mul_eq_zero.mp hc with root | root
  · have hi : quarticI (343) (-49 * (2 * c + 13)) (-7 * (11 * c^2 - 32 * c - 27)) (-(4 * c - 9) * (15 * c^2 - 8 * c + 9)) (-3 * c * (36 * c^3 - 82 * c^2 + 27 * c + 27)) = 2401 * (2827 * c + 7928)/64 := by
      unfold quarticI
      linear_combination (-49 * (148976 * c^2 + 111732 * c + 17455)/64) * root
    have hj : quarticJ (343) (-49 * (2 * c + 13)) (-7 * (11 * c^2 - 32 * c - 27)) (-(4 * c - 9) * (15 * c^2 - 8 * c + 9)) (-3 * c * (36 * c^3 - 82 * c^2 + 27 * c + 27)) = -823543 * (153887 * c + 146712)/512 := by
      unfold quarticJ
      linear_combination (343 * (73469696 * c^4 - 18367424 * c^3 + 229593520 * c^2 + 181378852 * c + 13798851)/512) * root
    rw [hi,hj] at j
    have line : 46656*num = (3228438921 * c - 3526458584)*den := by
      linear_combination ((4804 * c - 4411)/1171969469883072) * j + ((187553063505367296 * c^2 * den - 108537652491532 * c^2 * num + 1921474693775020032 * c * den + 281650932986337 * c * num + 7885199240390393856 * den + 646916231632360 * num)/22196256768) * root
    linear_combination ((12913755684 * c * den - 21406993795 * den + 186624 * num)/64) * line + (10422817866627644241 * den^2/64) * root
  · have hi : quarticI (343) (-49 * (2 * c + 13)) (-7 * (11 * c^2 - 32 * c - 27)) (-(4 * c - 9) * (15 * c^2 - 8 * c + 9)) (-3 * c * (36 * c^3 - 82 * c^2 + 27 * c + 27)) = -2401 * (2827 * c - 10755)/64 := by
      unfold quarticI
      linear_combination (-49 * (148976 * c^2 - 409684 * c + 278163)/64) * root
    have hj : quarticJ (343) (-49 * (2 * c + 13)) (-7 * (11 * c^2 - 32 * c - 27)) (-(4 * c - 9) * (15 * c^2 - 8 * c + 9)) (-3 * c * (36 * c^3 - 82 * c^2 + 27 * c + 27)) = 823543 * (153887 * c - 300599)/512 := by
      unfold quarticJ
      linear_combination (343 * (73469696 * c^4 - 275511360 * c^3 + 615309424 * c^2 - 879342404 * c + 479873495)/512) * root
    rw [hi,hj] at j
    have line : 46656*num = (-3228438921 * c - 298019663)*den := by
      linear_combination (-(4804 * c - 393)/1171969469883072) * j + ((187553063505367296 * c^2 * den - 108537652491532 * c^2 * num - 2296580820785754624 * c * den - 64575628003273 * c * num + 9994226997670781184 * den + 820029512127165 * num)/22196256768) * root
    linear_combination (-(12913755684 * c * den + 8493238111 * den - 186624 * num)/64) * line + (10422817866627644241 * den^2/64) * root

private def septicResultant (n d : ℤ) : ℤ :=
  136048896*n^2 - 5322545245611*n*d + 123307279797010432*d^2

/-- At the measured quotient invariant, the primitive septic resultant reduces to
64 in the residue field at 127. -/
theorem septicResultant_mod_127 :
    (septicResultant (-2725888) 64827 : ZMod 127) = 64 := by decide +kernel

private theorem normalized_septic_obstruction (c : K) (hc : candidate c = 0) :
    ¬ hasQuarticJ (-2725888) 64827 (343) (-49 * (2 * c + 13)) (-7 * (11 * c^2 - 32 * c - 27)) (-(4 * c - 9) * (15 * c^2 - 8 * c + 9)) (-3 * c * (36 * c^3 - 82 * c^2 + 27 * c + 27)) := by
  intro j
  have he := normalized_septic_j_equation c (-2725888) 64827 hc j
  have hz : septicResultant (-2725888) 64827 = 0 := by
    unfold septicResultant
    exact_mod_cast he
  have hr := septicResultant_mod_127
  rw [hz, Int.cast_zero] at hr
  exact (by decide : (0 : ZMod 127) ≠ 64) hr

/-- The order-seven branch pattern forces a four-point invariant different from
the one computed for the level-63 quotient. This proof works in characteristic zero. -/
theorem septic_fiber_excludes_level63_j (c v a b d e : K)
    (h : ∀ x : K, septic c x - v = critical c x ^ 2 * (a*x^3+b*x^2+d*x+e)) :
    ¬ hasQuarticJ (-2725888) 64827 a (b-c*a) (d-c*b) (e-c*d) (-c*e) := by
  obtain ⟨hc, ha, hb, hd, he⟩ := septic_fiber_coefficients c v a b d e h
  intro j
  have js := scale_quarticJ 16807 j
  have h0 : 16807*(b-c*a) = -49 * (2 * c + 13) := by linear_combination hb - c*ha
  have h1 : 16807*(d-c*b) = -7 * (11 * c^2 - 32 * c - 27) := by linear_combination hd - c*hb
  have h2 : 16807*(e-c*d) = -(4 * c - 9) * (15 * c^2 - 8 * c + 9) := by linear_combination he - c*hd
  have h3 : 16807*(-c*e) = -3 * c * (36 * c^3 - 82 * c^2 + 27 * c + 27) := by linear_combination -c*he
  rw [ha,h0,h1,h2,h3] at js
  exact normalized_septic_obstruction c hc js

end
end Paper60.Level63.BranchObstruction
