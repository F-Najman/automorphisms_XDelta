import Paper60.X0Aut.Grid96.Transform

/-! The polarized quadratic invariant of binary quartics restricts
the second Möbius transformation to a scaling or an inversion. -/
namespace Paper60.X0Aut.Grid96
noncomputable section
set_option maxHeartbeats 2600000

/-- Twice the polarization of 12ae − 3bd + c². -/
def ip (u v : Vec) : ℂ :=
  12*(u 0*v 4+u 4*v 0)-3*(u 1*v 3+u 3*v 1)+2*u 2*v 2

def comb (p q : Vec) (r s : ℂ) : Vec := fun i => p i*r + q i*s

theorem pencil_ip (a b c d r s t u : ℂ) :
    ip (comb (P a b c d) (Q a b c d) r s) (comb (P a b c d) (Q a b c d) t u) =
      2*(a*d-b*c)^4*(16*r*t-3*s*u) := by
  simp [ip, comb, P, Q]
  ring

def form (r s : Vec) (i j : Fin 5) : ℂ := 16*r i*r j - 3*s i*s j

private theorem restrictions {a b c d l : ℂ} {r s : Vec} (hd : a*d-b*c ≠ 0)
    (ht : ∀ i j, P a b c d i * r j + Q a b c d i * s j = l * F i j) :
    form r s 0 1 = 0 ∧ form r s 1 1 = 0 ∧ form r s 0 2 = 0 ∧
      form r s 0 0 = form r s 4 4 := by
  have he (j : Fin 5) : comb (P a b c d) (Q a b c d) (r j) (s j) =
      fun i => l * F i j := funext fun i => ht i j
  have h (i j : Fin 5) : 2*(a*d-b*c)^4*form r s i j =
      ip (fun k => l * F k i) (fun k => l * F k j) := by
    unfold form
    rw [← pencil_ip, he, he]
  have hn : 2*(a*d-b*c)^4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hd)
  refine ⟨mul_left_cancel₀ hn ?_, mul_left_cancel₀ hn ?_, mul_left_cancel₀ hn ?_,
    mul_left_cancel₀ hn ?_⟩ <;> rw [h] <;> try rw [h]
  all_goals norm_num [ip, F, A, B, C, D]

private theorem nonzero_entries {a b c d : ℂ} (hd : a*d-b*c ≠ 0) (hb : b ≠ 0) (hd' : d ≠ 0)
    (h01 : form (R a b c d) (S a b c d) 0 1 = 0)
    (h11 : form (R a b c d) (S a b c d) 1 1 = 0)
    (h02 : form (R a b c d) (S a b c d) 0 2 = 0) : False := by
  let r := R a b c d
  let s := S a b c d
  have hdet : r 0*s 1-r 1*s 0 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    change form r s 0 1 = 0 at h01
    change form r s 1 1 = 0 at h11
    unfold form at h01 h11
    linear_combination ((16*r 0*r 1-3*s 0*s 1)/48)*h01 - ((16*r 0*r 0-3*s 0*s 0)/48)*h11
  have hs : b^4+d^4 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hb) hd') hd)
    norm_num [r,s,R,S] at hdet
    linear_combination hdet
  have ht : a*d+b*c = 0 := by
    apply mul_left_cancel₀ (show 56*b^3*d^3 ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) (pow_ne_zero _ hd'))
    norm_num [form,R,S] at h01
    linear_combination h01 + 12*(a*b^3+c*d^3)*hs
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, mul_zero, add_zero] at ht
    exact hd (by rw [ht, hz, mul_zero, sub_zero])
  have hbad : 40*c^2*d^6 = 0 := by
    norm_num [form,R,S] at h02
    linear_combination (52*a*b^2*d^3 + 12*b^3*c*d^2)*ht +
      (-18*a^2*b^2+22*c^2*d^2)*hs - h02
  exact (show 40*c^2*d^6 ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) (pow_ne_zero _ hd')) hbad

theorem diagonal_or_swap {a b c d e f g h l : ℂ} (hd : a*d-b*c ≠ 0) (he : e*h-f*g ≠ 0)
    (ht : ∀ i j, P a b c d i * R e f g h j + Q a b c d i * S e f g h j = l * F i j) :
    (f = 0 ∧ g = 0 ∧ e^8 = h^8) ∨ (e = 0 ∧ h = 0) := by
  obtain ⟨h01,h11,h02,h04⟩ := restrictions hd ht
  by_cases hf : f = 0
  · subst f
    have hh : h ≠ 0 := by intro hh; simp [hh] at he
    have hg : g = 0 := by
      norm_num [form,R,S] at h01
      tauto
    subst g
    refine Or.inl ⟨rfl,rfl,?_⟩
    norm_num [form,R,S] at h04
    linear_combination -h04 / 3
  by_cases hh : h = 0
  · subst h
    refine Or.inr ⟨?_,rfl⟩
    norm_num [form,R,S] at h01
    tauto
  exact (nonzero_entries he hf hh h01 h11 h02).elim

end
end Paper60.X0Aut.Grid96
