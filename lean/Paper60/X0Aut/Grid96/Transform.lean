import Paper60.X0Aut.Grid96.Complete
import Paper60.X0Aut.Grid96.Action

/-! Transforming the two quartic pencils in the defining equation. -/
namespace Paper60.X0Aut.Grid96
noncomputable section
set_option maxHeartbeats 1800000
local notation "ι" => algebraMap ℂ K

/-- Coefficients in ascending order for the transformed binary quartics. -/
def P (a b c d : ℂ) : Vec :=
  ![(b^2-d^2)^2, 4*(a*b-c*d)*(b^2-d^2),
    4*(a*b-c*d)^2+2*(a^2-c^2)*(b^2-d^2), 4*(a*b-c*d)*(a^2-c^2), (a^2-c^2)^2]
def Q (a b c d : ℂ) : Vec :=
  ![b*d*(b^2+d^2), (a*d+b*c)*(b^2+d^2)+2*b*d*(a*b+c*d),
    a*c*(b^2+d^2)+2*(a*d+b*c)*(a*b+c*d)+b*d*(a^2+c^2),
    (a*d+b*c)*(a^2+c^2)+2*a*c*(a*b+c*d), a*c*(a^2+c^2)]
def R (a b c d : ℂ) : Vec :=
  ![b^2*d^2, 2*b*d*(a*d+b*c), (a*d+b*c)^2+2*a*b*c*d,
    2*a*c*(a*d+b*c), a^2*c^2]
def S (a b c d : ℂ) : Vec :=
  ![b^4-d^4, 4*(a*b^3-c*d^3), 6*(a^2*b^2-c^2*d^2), 4*(a^3*b-c^3*d), a^4-c^4]

theorem evP (a b c d : ℂ) : ev (P a b c d) =
    ((ι a * x + ι b)^2 - (ι c * x + ι d)^2)^2 := by
  simp [ev, P, Fin.sum_univ_succ, map_ofNat]
  ring
theorem evQ (a b c d : ℂ) : ev (Q a b c d) =
    (ι a*x+ι b)*(ι c*x+ι d)*((ι a*x+ι b)^2+(ι c*x+ι d)^2) := by
  simp [ev, Q, Fin.sum_univ_succ, map_ofNat]
  ring
theorem evR (a b c d : ℂ) : evY (R a b c d) =
    (ι a*y+ι b)^2*(ι c*y+ι d)^2 := by
  simp [evY, R, Fin.sum_univ_succ, map_ofNat]
  ring
theorem evS (a b c d : ℂ) : evY (S a b c d) =
    (ι a*y+ι b)^4-(ι c*y+ι d)^4 := by
  simp [evY, S, Fin.sum_univ_succ, map_ofNat]
  ring

theorem denom_ne {z : K} (hz : Transcendental ℂ z) {a b c d : ℂ} (hd : a*d-b*c ≠ 0) :
    ι c * z + ι d ≠ 0 := by
  intro h
  by_cases hc : c = 0
  · rw [hc,map_zero,zero_mul,zero_add] at h
    have := (map_eq_zero_iff ι (algebraMap ℂ K).injective).mp h
    simp [hc,this] at hd
  have hn : ι c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hc
  have e : z = ι (-d / c) := by
    rw [map_div₀,map_neg,eq_div_iff hn, mul_comm, ← add_eq_zero_iff_eq_neg]
    exact h
  exact hz (e.symm ▸ isAlgebraic_algebraMap _)

private theorem clear {L : Type*} [Field L] (u v w z : L) (hv : v ≠ 0) (hz : z ≠ 0)
    (h : ((u/v)^2-1)^2 * (w/z)^2 + u/v*((u/v)^2+1)*((w/z)^4-1) = 0) :
    (u^2-v^2)^2*(w^2*z^2) + u*v*(u^2+v^2)*(w^4-z^4) = 0 := by
  field_simp at h
  linear_combination h

theorem transform {σ : Aut} {a b c d e f g h : ℂ}
    (hd : a*d-b*c ≠ 0) (he : e*h-f*g ≠ 0)
    (hu : σ x = (ι a*x+ι b)/(ι c*x+ι d))
    (hv : σ y = (ι e*y+ι f)/(ι g*y+ι h)) :
    ∃ l : ℂ, ∀ i j, P a b c d i * R e f g h j + Q a b c d i * S e f g h j = l * F i j := by
  apply complete (fun i j => P a b c d i * R e f g h j + Q a b c d i * S e f g h j)
  rw [eval_outer, evP, evQ, evR, evS]
  apply clear _ _ _ _ (denom_ne tx hd) (denom_ne ty he)
  have hc := congrArg σ model
  simp only [map_add, map_sub, map_pow, map_mul, map_one, map_zero, hu, hv] at hc
  exact hc

end
end Paper60.X0Aut.Grid96
