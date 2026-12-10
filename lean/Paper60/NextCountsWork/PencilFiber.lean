import Paper60.Exceptional37Work.PencilObstruction
import Paper60.Exceptional37Work.BaseUpper

/-! # The pencil identity from fibre data

Let `q(t) = t⁴ + a₃t³ + a₂t² + a₁t` and `h = q'/4`.  Suppose `w₁, …, w₆` are distinct and that at
each `wᵢ` the polynomial `q` is unramified (`h(wᵢ) ≠ 0`) while `q(wᵢ)` is a critical value of `q`
(`q(wᵢ) = q(c)` for some `c` with `h(c) = 0`).  Then, with `g(u) = ∏_{h(c) = 0} (u - q(c))`
(roots of `h` with multiplicity),

`c₆ · g(q(t)) = c₆ ∏ (t - wᵢ) · h(t)²`.

Indeed `(t - c)² ∣ q - q(c)` for each root `c` of `h`, so `h² ∣ g(q)`; each `wᵢ` is a root of
`g(q)`, so `∏ (t - wᵢ) ∣ g(q)`; the two divisors are coprime, both sides are monic of degree
`12`.  This is the identity refuted in `PencilObstruction.lean`. -/

namespace Paper60.Level37.Pencil

open Polynomial

noncomputable section

/-- `q` as a polynomial. -/
def qPoly (a3 a2 a1 : ℂ) : ℂ[X] := X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X

/-- `h = q'/4` as a polynomial. -/
def hPoly (a3 a2 a1 : ℂ) : ℂ[X] :=
  X ^ 3 + C (3 / 4 * a3) * X ^ 2 + C (1 / 2 * a2) * X + C (1 / 4 * a1)

theorem eval_qPoly (a3 a2 a1 t : ℂ) : (qPoly a3 a2 a1).eval t = pq a3 a2 a1 t := by
  simp [qPoly, pq]

theorem eval_hPoly (a3 a2 a1 t : ℂ) : (hPoly a3 a2 a1).eval t = hq a3 a2 a1 t := by
  simp [hPoly, hq]

theorem derivative_qPoly (a3 a2 a1 : ℂ) : derivative (qPoly a3 a2 a1) = C 4 * hPoly a3 a2 a1 := by
  apply Polynomial.funext
  intro r
  simp [qPoly, hPoly]
  ring

theorem hPoly_monic (a3 a2 a1 : ℂ) : (hPoly a3 a2 a1).Monic := by
  unfold hPoly; monicity!

theorem natDegree_hPoly (a3 a2 a1 : ℂ) : (hPoly a3 a2 a1).natDegree = 3 := by
  unfold hPoly; compute_degree!

theorem qPoly_monic (a3 a2 a1 : ℂ) : (qPoly a3 a2 a1).Monic := by
  unfold qPoly; monicity!

theorem natDegree_qPoly (a3 a2 a1 : ℂ) : (qPoly a3 a2 a1).natDegree = 4 := by
  unfold qPoly; compute_degree!

/-- **The pencil identity from fibre data** (normalized quartic `q`, `q(0) = 0`). -/
theorem pencil_of_fibers (c6 a3 a2 a1 : ℂ) (ws : Multiset ℂ) (hnd : ws.Nodup)
    (hcard : Multiset.card ws = 6)
    (hW : ∀ w ∈ ws, hq a3 a2 a1 w ≠ 0 ∧
      ∃ c, hq a3 a2 a1 c = 0 ∧ pq a3 a2 a1 c = pq a3 a2 a1 w) :
    ∃ e1 e2 e3 : ℂ, ∀ t : ℂ, c6 * gq e1 e2 e3 (pq a3 a2 a1 t) =
      c6 * (ws.map fun w ↦ t - w).prod * hq a3 a2 a1 t ^ 2 := by
  classical
  set Q := qPoly a3 a2 a1 with hQ
  set H := hPoly a3 a2 a1 with hH
  have hHm : H.Monic := hPoly_monic a3 a2 a1
  have hHd : H.natDegree = 3 := natDegree_hPoly a3 a2 a1
  have hHprod : (H.roots.map fun c ↦ X - C c).prod = H :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hHm IsAlgClosed.card_roots_eq_natDegree
  have hcardH : Multiset.card H.roots = 3 := by rw [IsAlgClosed.card_roots_eq_natDegree, hHd]
  set g : ℂ[X] := (H.roots.map fun c ↦ X - C (Q.eval c)).prod with hg
  have hgm : g.Monic := monic_multiset_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C _
  have hgd : g.natDegree = 3 := by
    rw [hg, natDegree_multiset_prod_of_monic]
    · simp [Multiset.map_map, Function.comp_def, hcardH]
    · intro f hf
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hf
      exact monic_X_sub_C _
  have hGeq : g.comp Q = (H.roots.map fun c ↦ Q - C (Q.eval c)).prod := by
    rw [hg, multiset_prod_comp, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp
  have hQm : Q.Monic := qPoly_monic a3 a2 a1
  have hQd : Q.natDegree = 4 := natDegree_qPoly a3 a2 a1
  have hGm : (g.comp Q).Monic := hgm.comp hQm (by rw [hQd]; norm_num)
  have hGd : (g.comp Q).natDegree = 12 := by rw [natDegree_comp, hgd, hQd]
  have hG0 : g.comp Q ≠ 0 := hGm.ne_zero
  -- `h² ∣ g(q)`
  have hA : H ^ 2 ∣ g.comp Q := by
    have hH2 : H ^ 2 = (H.roots.map fun c ↦ (X - C c) ^ 2).prod := by
      rw [Multiset.prod_map_pow, hHprod]
    rw [hH2, hGeq]
    refine Multiset.prod_dvd_prod_of_dvd _ _ fun c hc ↦ ?_
    have hHc : H.eval c = 0 := (mem_roots hHm.ne_zero).mp hc
    have hder : derivative (Q - C (Q.eval c)) = C 4 * H := by
      rw [derivative_sub, derivative_C, sub_zero, hQ, derivative_qPoly]
    have hne : Q - C (Q.eval c) ≠ 0 := by
      intro h0
      have h1 := congrArg derivative h0
      rw [hder, derivative_zero] at h1
      exact mul_ne_zero (by simp) hHm.ne_zero h1
    rw [← le_rootMultiplicity_iff hne]
    refine (one_lt_rootMultiplicity_iff_isRoot hne).mpr ⟨?_, ?_⟩
    · simp [IsRoot]
    · rw [hder]
      simp [IsRoot, hHc]
  -- `∏ (t - wᵢ) ∣ g(q)`
  set W : ℂ[X] := (ws.map fun w ↦ X - C w).prod with hWdef
  have hB : W ∣ g.comp Q := by
    rw [hWdef, Multiset.prod_X_sub_C_dvd_iff_le_roots hG0, Multiset.le_iff_subset hnd]
    intro w hw
    obtain ⟨-, c, hc0, hcw⟩ := hW w hw
    rw [mem_roots hG0, IsRoot, eval_comp, hg, eval_multiset_prod]
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map, Multiset.mem_map]
    refine ⟨c, ?_, ?_⟩
    · rw [mem_roots hHm.ne_zero, IsRoot, hH, eval_hPoly]
      exact hc0
    · simp [hQ, eval_qPoly, hcw]
  -- coprimality
  have hC : IsCoprime W (H ^ 2) := by
    apply IsCoprime.pow_right
    let s : Finset ℂ := ⟨ws, hnd⟩
    have hs : W = ∏ w ∈ s, (X - C w) := rfl
    rw [hs]
    apply IsCoprime.prod_left
    intro w hw
    rw [(irreducible_X_sub_C w).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot, hH, eval_hPoly]
    exact (hW w hw).1
  have hWm : W.Monic := monic_multiset_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w
  have hWd : W.natDegree = 6 := by rw [hWdef, natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  have hdiv : W * H ^ 2 ∣ g.comp Q := hC.mul_dvd hB hA
  have hM : (W * H ^ 2).Monic := hWm.mul (hHm.pow 2)
  have hMd : (W * H ^ 2).natDegree = 12 := by
    rw [hWm.natDegree_mul (hHm.pow 2), natDegree_pow, hWd, hHd]
  have heq : g.comp Q = W * H ^ 2 :=
    eq_of_monic_of_dvd_of_natDegree_le hM hGm hdiv (by rw [hGd, hMd])
  have h3 : g.coeff 3 = 1 := by
    have := hgm.leadingCoeff
    rwa [leadingCoeff, hgd] at this
  refine ⟨-g.coeff 2, g.coeff 1, -g.coeff 0, fun t ↦ ?_⟩
  have hgev : ∀ u, gq (-g.coeff 2) (g.coeff 1) (-g.coeff 0) u = g.eval u := by
    intro u
    rw [eval_eq_sum_range, hgd]
    simp [Finset.sum_range_succ, gq, h3]
    ring
  have hev := congrArg (eval t) heq
  rw [eval_comp, eval_mul, eval_pow, hQ, eval_qPoly, hH, eval_hPoly] at hev
  have hWev : W.eval t = (ws.map fun w ↦ t - w).prod := by
    rw [hWdef, eval_multiset_prod, Multiset.map_map]
    simp [Function.comp_def]
  rw [hgev, hev, hWev]
  ring

/-! ### Normalizing a quartic and the six roots of the sextic -/

/-- A quartic is an affine change `λ q + a₀` of a normalized `q`. -/
theorem quartic_normalize (p : ℂ[X]) (hp : p.natDegree = 4) :
    ∃ l a3 a2 a1 a0 : ℂ, l ≠ 0 ∧ ∀ t, p.eval t = l * pq a3 a2 a1 t + a0 ∧
      (derivative p).eval t = 4 * l * hq a3 a2 a1 t := by
  have hl : p.coeff 4 ≠ 0 := by
    have : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp)
    rwa [leadingCoeff, hp] at this
  have hpe : p = C (p.coeff 4) * X ^ 4 + C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow p, hp]
    simp [Finset.sum_range_succ]
    ring
  refine ⟨p.coeff 4, p.coeff 3 / p.coeff 4, p.coeff 2 / p.coeff 4, p.coeff 1 / p.coeff 4,
    p.coeff 0, hl, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [hpe]
    simp [pq]
    field_simp
  · rw [hpe]
    simp [hq]
    field_simp
    ring

open Paper60.Base37.Upper in
theorem roots_sextic_nodup : (sexticPoly.roots).Nodup :=
  nodup_roots (PerfectField.separable_iff_squarefree.mpr squarefree_sexticPoly)

open Paper60.Base37.Upper in
theorem card_roots_sextic : Multiset.card sexticPoly.roots = 6 := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_sexticPoly]

open Paper60.Base37.Upper in
theorem leadingCoeff_sextic : sexticPoly.leadingCoeff = -1 := by
  unfold sexticPoly
  rw [leadingCoeff, show (-X ^ 6 - C 9 * X ^ 4 - C 11 * X ^ 2 + C 37 : ℂ[X]).natDegree = 6 by
    compute_degree!]
  simp [coeff_X_pow, coeff_C]

open Paper60.Base37.Upper in
/-- `f(x) = -∏ (x - r)` over the six roots. -/
theorem d0_eq_prod (x : ℂ) : d0 x = -(sexticPoly.roots.map fun r ↦ x - r).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := sexticPoly))
  have h2 := congrArg (eval x) h
  rw [eval_mul, eval_C, leadingCoeff_sextic, eval_multiset_prod, Multiset.map_map] at h2
  have h3 : sexticPoly.eval x = d0 x := by simp [sexticPoly, d0]
  rw [← h3, ← h2]
  simp [Function.comp_def]

open Paper60.Base37.Upper in
/-- The binary sextic: `F(X, Z) = -∏ (X - r Z)`. -/
theorem Fh_eq_prod (X' Z : ℂ) : Fh X' Z = -(sexticPoly.roots.map fun r ↦ X' - r * Z).prod := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · simp only [mul_zero, sub_zero, Multiset.map_const', card_roots_sextic, Multiset.prod_replicate]
    simp [Fh]
  · have h := d0_eq_prod (X' / Z)
    have hF : Fh X' Z = Z ^ 6 * d0 (X' / Z) := by
      simp only [Fh, d0]
      field_simp
    rw [hF, h, mul_neg, neg_inj]
    have hpow : Z ^ 6 = (sexticPoly.roots.map fun _ ↦ Z).prod := by
      rw [Multiset.map_const', card_roots_sextic, Multiset.prod_replicate]
    rw [hpow, ← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    field_simp

open Paper60.Base37.Upper in
/-- **No quartic in `t = 1/(x - x₀)` with the fibre data** (finite `x₀`, not a Weierstrass
point).  `hW`: at `t = 1/(r - x₀)`, `r` a root of the sextic, `p` is unramified and `p(t)` is a
critical value of `p`. -/
theorem no_quartic_finite (x0 : ℂ) (hc : d0 x0 ≠ 0) (p : ℂ[X]) (hp : p.natDegree = 4)
    (hW : ∀ r : ℂ, d0 r = 0 → (derivative p).eval (1 / (r - x0)) ≠ 0 ∧
      ∃ c, (derivative p).eval c = 0 ∧ p.eval c = p.eval (1 / (r - x0))) : False := by
  obtain ⟨l, a3, a2, a1, a0, hl, hpe⟩ := quartic_normalize p hp
  set ws := sexticPoly.roots.map fun r ↦ 1 / (r - x0) with hws
  have hroot : ∀ r ∈ sexticPoly.roots, d0 r = 0 := by
    intro r hr
    have := (mem_roots sexticPoly_ne_zero).mp hr
    simpa [IsRoot, sexticPoly, d0] using this
  have hne : ∀ r ∈ sexticPoly.roots, r - x0 ≠ 0 := by
    intro r hr h
    have h1 := hroot r hr
    rw [sub_eq_zero.mp h] at h1
    exact hc h1
  have hnd : ws.Nodup := by
    refine roots_sextic_nodup.map_on fun r hr s hs h ↦ ?_
    have h1 := hne r hr
    have h2 := hne s hs
    field_simp at h
    linear_combination -h
  have hcard : Multiset.card ws = 6 := by rw [hws, Multiset.card_map, card_roots_sextic]
  have hW' : ∀ w ∈ ws, hq a3 a2 a1 w ≠ 0 ∧
      ∃ c, hq a3 a2 a1 c = 0 ∧ pq a3 a2 a1 c = pq a3 a2 a1 w := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
    obtain ⟨h1, c, hc1, hc2⟩ := hW r (hroot r hr)
    refine ⟨fun h ↦ h1 ?_, c, ?_, ?_⟩
    · rw [(hpe _).2, h]; ring
    · rw [(hpe _).2] at hc1
      have : (4 * l) ≠ 0 := mul_ne_zero (by norm_num) hl
      exact (mul_eq_zero.mp hc1).resolve_left this
    · rw [(hpe _).1, (hpe _).1] at hc2
      exact mul_left_cancel₀ hl (add_right_cancel hc2)
  obtain ⟨e1, e2, e3, hid⟩ := pencil_of_fibers (c6f x0) a3 a2 a1 ws hnd hcard hW'
  refine no_pencil_finite x0 a3 a2 a1 e1 e2 e3 (by simpa [c6f, Fh, d0] using hc) fun t ↦ ?_
  rw [hid t]
  congr 1
  rw [Fh_eq_prod, hws, Multiset.map_map, c6f, Fh_eq_prod]
  simp only [Function.comp_def, one_pow, mul_one]
  rw [neg_mul, ← Multiset.prod_map_mul]
  congr 2
  apply Multiset.map_congr rfl
  intro r hr
  have := hne r hr
  field_simp
  ring

open Paper60.Base37.Upper in
/-- **No quartic in `t = x` with the fibre data** (total ramification at `x = ∞`). -/
theorem no_quartic_infinite (p : ℂ[X]) (hp : p.natDegree = 4)
    (hW : ∀ r : ℂ, d0 r = 0 → (derivative p).eval r ≠ 0 ∧
      ∃ c, (derivative p).eval c = 0 ∧ p.eval c = p.eval r) : False := by
  obtain ⟨l, a3, a2, a1, a0, hl, hpe⟩ := quartic_normalize p hp
  have hroot : ∀ r ∈ sexticPoly.roots, d0 r = 0 := by
    intro r hr
    have := (mem_roots sexticPoly_ne_zero).mp hr
    simpa [IsRoot, sexticPoly, d0] using this
  have hW' : ∀ w ∈ sexticPoly.roots, hq a3 a2 a1 w ≠ 0 ∧
      ∃ c, hq a3 a2 a1 c = 0 ∧ pq a3 a2 a1 c = pq a3 a2 a1 w := by
    intro w hw
    obtain ⟨h1, c, hc1, hc2⟩ := hW w (hroot w hw)
    refine ⟨fun h ↦ h1 ?_, c, ?_, ?_⟩
    · rw [(hpe _).2, h]; ring
    · rw [(hpe _).2] at hc1
      have : (4 * l) ≠ 0 := mul_ne_zero (by norm_num) hl
      exact (mul_eq_zero.mp hc1).resolve_left this
    · rw [(hpe _).1, (hpe _).1] at hc2
      exact mul_left_cancel₀ hl (add_right_cancel hc2)
  obtain ⟨e1, e2, e3, hid⟩ :=
    pencil_of_fibers (-1) a3 a2 a1 _ roots_sextic_nodup card_roots_sextic hW'
  refine no_pencil_infinite a3 a2 a1 e1 e2 e3 fun t ↦ ?_
  rw [hid t, Fh_eq_prod]
  simp [neg_mul]

end

end Paper60.Level37.Pencil

#print axioms Paper60.Level37.Pencil.pencil_of_fibers
#print axioms Paper60.Level37.Pencil.no_quartic_finite
#print axioms Paper60.Level37.Pencil.no_quartic_infinite
