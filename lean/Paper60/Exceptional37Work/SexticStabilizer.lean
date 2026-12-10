import Paper60.Exceptional37Work.SexticRoots

/-! # The Möbius stabilizer of the roots of `-w⁶ - 9w⁴ - 11w² + 37`

If `(cw + d)⁶ f((aw + b)/(cw + d)) = λ f(w)` for all `w` with `ad - bc ≠ 0`, then `b = c = 0` and
`a² = d²`: the only Möbius transformations permuting the six branch points of the
Mazur–Swinnerton-Dyer model `y² = -x⁶ - 9x⁴ - 11x² + 37` of `X₀(37)` are `x ↦ ±x`.

Proof: such a transformation `m` permutes the roots `R = {±x, ±y, ±z}`.  It carries the pairs
`{ρ, -ρ}` to the orbits of the involution `m ∘ (−) ∘ m⁻¹`, whose coefficients `(α, β, γ)` satisfy
`γ p q - α (p + q) - β = 0` on every orbit `{p, q}`.  Every partition of `R` into three pairs
other than `{±x}, {±y}, {±z}` has a nonzero determinant (`typeA`, `typeB`), which forces
`γ = β = 0`, i.e. `m` is diagonal or antidiagonal; the antidiagonal case is impossible. -/

namespace Paper60.Base37.Stab

/-- The binary sextic form. -/
def Fh (X Z : ℂ) : ℂ := -X ^ 6 - 9 * X ^ 4 * Z ^ 2 - 11 * X ^ 2 * Z ^ 4 + 37 * Z ^ 6

theorem Fh_eq (X Z : ℂ) (hZ : Z ≠ 0) : Fh X Z = Z ^ 6 * sextic (X / Z) := by
  unfold Fh sextic
  field_simp

/-- A partner map: a fixed-point-free involution of the six roots, given by the coefficients
`(α, β, γ)` of a Möbius involution. -/
def IsPartner (x y z α β γ : ℂ) (E : ℂ → ℂ) : Prop :=
  ∀ p, InR x y z p → InR x y z (E p) ∧ E p ≠ p ∧ E (E p) = p ∧
    γ * p * E p - α * (p + E p) - β = 0

section Partner

variable {x y z α β γ : ℂ} {E : ℂ → ℂ}

theorem inR_neg2 {p : ℂ} : InR x (-y) z p ↔ InR x y z p := by
  unfold InR; rw [neg_neg]; tauto

theorem inR_swap23 {p : ℂ} : InR x z y p ↔ InR x y z p := by
  unfold InR; tauto

theorem IsPartner.neg2 (h : IsPartner x y z α β γ E) : IsPartner x (-y) z α β γ E := by
  intro p hp
  rw [inR_neg2] at hp ⊢
  exact h p hp

theorem IsPartner.swap23 (h : IsPartner x y z α β γ E) : IsPartner x z y α β γ E := by
  intro p hp
  rw [inR_swap23] at hp ⊢
  exact h p hp

theorem Roots.zero_of_inR (hR : Roots x y z) {p : ℂ} (hp : InR x y z p) : p ≠ 0 := by
  have hx := hR.ne_zero
  have hy := hR.swap12.ne_zero
  have hz := hR.swap23.swap12.ne_zero
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa

/-- The pairs `{±x}` and `{±y}` force `γ = β = 0`. -/
theorem gamma_beta_of_two (hR : Roots x y z) (h1 : γ * x * -x - α * (x + -x) - β = 0)
    (h2 : γ * y * -y - α * (y + -y) - β = 0) : γ = 0 ∧ β = 0 := by
  have hg : γ * (y ^ 2 - x ^ 2) = 0 := by linear_combination h1 - h2
  have hne : y ^ 2 - x ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hR.sq_ne)
  have hγ : γ = 0 := (mul_eq_zero.mp hg).resolve_right hne
  refine ⟨hγ, ?_⟩
  rw [hγ] at h1
  linear_combination -h1

theorem Lsymm {p q : ℂ} (h : γ * p * q - α * (p + q) - β = 0) :
    γ * q * p - α * (q + p) - β = 0 := by linear_combination h

/-- The partner of `x` is `y`. -/
theorem caseY (hR : Roots x y z) (hE : IsPartner x y z α β γ E) (hxy : E x = y) :
    γ = 0 ∧ β = 0 := by
  have dxn := hR.ne_neg
  have dxy := hR.ne_of_sq
  have dxny := hR.ne_neg_of_sq
  have dxz := hR.swap23.ne_of_sq
  have dxnz := hR.swap23.ne_neg_of_sq
  have dyn := hR.swap12.ne_neg
  have dyz := hR.swap12.swap23.ne_of_sq
  have dynz := hR.swap12.swap23.ne_neg_of_sq
  have dzn := hR.swap23.swap12.ne_neg
  have Ex := hE x (Or.inl rfl)
  have Ey : E y = x := by rw [← hxy]; exact Ex.2.2.1
  have Emx := hE (-x) (Or.inr (Or.inl rfl))
  have Emy := hE (-y) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have Ez := hE z (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  rw [hxy] at Ex
  rcases Emx.1 with h | h | h | h | h | h
  · -- E(-x) = x, then E x = -x
    exfalso
    have : E x = -x := by have := Emx.2.2.1; rwa [h] at this
    rw [hxy] at this
    exact dxny (by rw [this, neg_neg])
  · exact absurd h Emx.2.1
  · -- E(-x) = y = E x
    exfalso
    have : -x = x := by rw [← Emx.2.2.1, h, Ey]
    exact dxn this.symm
  · -- E(-x) = -y; then E z = -z
    have Emy' : E (-y) = -x := by rw [← h]; exact Emx.2.2.1
    have hEz : E z = -z := by
      rcases Ez.1 with h' | h' | h' | h' | h' | h'
      · exfalso; have : z = y := by rw [← Ez.2.2.1, h', hxy]
        exact dyz this.symm
      · exfalso; have : z = -y := by rw [← Ez.2.2.1, h', h]
        exact dynz (by rw [this, neg_neg])
      · exfalso; have : z = x := by rw [← Ez.2.2.1, h', Ey]
        exact dxz this.symm
      · exfalso; have : z = -x := by rw [← Ez.2.2.1, h', Emy']
        exact dxnz (by rw [this, neg_neg])
      · exact absurd h' Ez.2.1
      · exact h'
    have L1 := Ez.2.2.2; rw [hEz] at L1
    have L2 := Ex.2.2.2
    have L3 := Emx.2.2.2; rw [h] at L3
    exact cramer L1 L2 L3 hR.swap23.swap12.typeA
  · -- E(-x) = z; then E(-y) = -z
    have Ez' : E z = -x := by rw [← h]; exact Emx.2.2.1
    have hEmy : E (-y) = -z := by
      rcases Emy.1 with h' | h' | h' | h' | h' | h'
      · exfalso; have : -y = y := by rw [← Emy.2.2.1, h', hxy]
        exact dyn this.symm
      · exfalso; have : -y = z := by rw [← Emy.2.2.1, h', h]
        exact dynz (by rw [← this, neg_neg])
      · exfalso; have : -y = x := by rw [← Emy.2.2.1, h', Ey]
        exact dxny (by rw [← this])
      · exact absurd h' Emy.2.1
      · exfalso; have : -y = -x := by rw [← Emy.2.2.1, h', Ez']
        exact dxy (by simpa using this.symm)
      · exact h'
    have L1 := Lsymm Ex.2.2.2
    have L2 := Emx.2.2.2; rw [h] at L2
    have L3 := Emy.2.2.2; rw [hEmy] at L3
    exact cramer L1 L2 (Lsymm L3) hR.swap12.typeB
  · -- E(-x) = -z; then E(-y) = z
    have Emz : E (-z) = -x := by rw [← h]; exact Emx.2.2.1
    have hEmy : E (-y) = z := by
      rcases Emy.1 with h' | h' | h' | h' | h' | h'
      · exfalso; have : -y = y := by rw [← Emy.2.2.1, h', hxy]
        exact dyn this.symm
      · exfalso; have : -y = -z := by rw [← Emy.2.2.1, h', h]
        exact dyz (by simpa using this)
      · exfalso; have : -y = x := by rw [← Emy.2.2.1, h', Ey]
        exact dxny (by rw [← this])
      · exact absurd h' Emy.2.1
      · exact h'
      · exfalso; have : -y = -x := by rw [← Emy.2.2.1, h', Emz]
        exact dxy (by simpa using this.symm)
    have L1 := Lsymm Ex.2.2.2
    have L2 := Emx.2.2.2; rw [h] at L2
    have L3 := Emy.2.2.2; rw [hEmy] at L3
    have hd := hR.swap12.neg3.typeB
    rw [neg_neg] at hd
    exact cramer L1 L2 (Lsymm L3) hd

/-- The partner of `x` is `-x`. -/
theorem caseNegX (hR : Roots x y z) (hE : IsPartner x y z α β γ E) (hxx : E x = -x) :
    γ = 0 ∧ β = 0 := by
  have dxn := hR.ne_neg
  have dxy := hR.ne_of_sq
  have dxny := hR.ne_neg_of_sq
  have dyn := hR.swap12.ne_neg
  have dyz := hR.swap12.swap23.ne_of_sq
  have dynz := hR.swap12.swap23.ne_neg_of_sq
  have Ex := hE x (Or.inl rfl)
  have Emx : E (-x) = x := by rw [← hxx]; exact Ex.2.2.1
  have Ey := hE y (Or.inr (Or.inr (Or.inl rfl)))
  have Emy := hE (-y) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  rw [hxx] at Ex
  rcases Ey.1 with h | h | h | h | h | h
  · exfalso; have : y = -x := by rw [← Ey.2.2.1, h, hxx]
    exact dxny (by rw [this, neg_neg])
  · exfalso; have : y = x := by rw [← Ey.2.2.1, h, Emx]
    exact dxy this.symm
  · exact absurd h Ey.2.1
  · have L2 := Ey.2.2.2; rw [h] at L2
    exact gamma_beta_of_two hR Ex.2.2.2 L2
  · -- E y = z, then E(-y) = -z
    have Ez : E z = y := by rw [← h]; exact Ey.2.2.1
    have hEmy : E (-y) = -z := by
      rcases Emy.1 with h' | h' | h' | h' | h' | h'
      · exfalso; have : -y = -x := by rw [← Emy.2.2.1, h', hxx]
        exact dxy (by simpa using this.symm)
      · exfalso; have : -y = x := by rw [← Emy.2.2.1, h', Emx]
        exact dxny (by rw [← this])
      · exfalso; have : -y = z := by rw [← Emy.2.2.1, h', h]
        exact dynz (by rw [← this, neg_neg])
      · exact absurd h' Emy.2.1
      · exfalso; have : -y = y := by rw [← Emy.2.2.1, h', Ez]
        exact dyn this.symm
      · exact h'
    have L2 := Ey.2.2.2; rw [h] at L2
    have L3 := Emy.2.2.2; rw [hEmy] at L3
    exact cramer Ex.2.2.2 L2 L3 hR.typeA
  · -- E y = -z, then E(-y) = z
    have Emz : E (-z) = y := by rw [← h]; exact Ey.2.2.1
    have hEmy : E (-y) = z := by
      rcases Emy.1 with h' | h' | h' | h' | h' | h'
      · exfalso; have : -y = -x := by rw [← Emy.2.2.1, h', hxx]
        exact dxy (by simpa using this.symm)
      · exfalso; have : -y = x := by rw [← Emy.2.2.1, h', Emx]
        exact dxny (by rw [← this])
      · exfalso; have : -y = -z := by rw [← Emy.2.2.1, h', h]
        exact dyz (by simpa using this)
      · exact absurd h' Emy.2.1
      · exact h'
      · exfalso; have : -y = y := by rw [← Emy.2.2.1, h', Emz]
        exact dyn this.symm
    have L2 := Ey.2.2.2; rw [h] at L2
    have L3 := Emy.2.2.2; rw [hEmy] at L3
    have hd := hR.neg3.typeA
    rw [neg_neg] at hd
    exact cramer Ex.2.2.2 L2 L3 hd

/-- **Every partner map is `p ↦ -p`**, in the sense that its coefficients satisfy
`γ = β = 0`. -/
theorem partner_classification (hR : Roots x y z) (hE : IsPartner x y z α β γ E) :
    γ = 0 ∧ β = 0 := by
  have Ex := hE x (Or.inl rfl)
  rcases Ex.1 with h | h | h | h | h | h
  · exact absurd h Ex.2.1
  · exact caseNegX hR hE h
  · exact caseY hR hE h
  · exact caseY hR.neg2 hE.neg2 h
  · exact caseY hR.swap23 hE.swap23 h
  · exact caseY hR.swap23.neg2 hE.swap23.neg2 h

end Partner

/-! ### The diagonal and antidiagonal cases -/

theorem diag_case (a d lam : ℂ) (hd : d ≠ 0)
    (hid : ∀ w, Fh (a * w + 0) (0 * w + d) = lam * sextic w) : a ^ 2 = d ^ 2 := by
  have h0 := hid 0
  have h1 := hid 1
  have h2 := hid 2
  have h3 := hid 3
  simp only [Fh, sextic] at h0 h1 h2 h3
  have hl : lam = d ^ 6 := by linear_combination -h0 / 37
  have hZ : 11 * ((d ^ 2) ^ 3 - a ^ 2 * (d ^ 2) ^ 2) = 0 := by
    linear_combination (3 / 2) * h1 - (3 / 20) * h2 + (1 / 90) * h3 + (1417 / 36) * hl
  have hd2 : (d ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hd)
  have : (d ^ 2) ^ 2 * (d ^ 2 - a ^ 2) = 0 := by linear_combination hZ / 11
  exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd2)).symm

theorem antidiag_case (b c lam : ℂ) (hc : c ≠ 0)
    (hid : ∀ w, Fh (0 * w + b) (c * w + 0) = lam * sextic w) : False := by
  have h0 := hid 0
  have h1 := hid 1
  have h2 := hid 2
  have h3 := hid 3
  simp only [Fh, sextic] at h0 h1 h2 h3
  have k6 : 37 * (c ^ 2) ^ 3 + lam = 0 := by
    linear_combination (-1 / 36) * h0 + (1 / 24) * h1 - (1 / 60) * h2 + (1 / 360) * h3
  have k4 : -11 * b ^ 2 * (c ^ 2) ^ 2 + 9 * lam = 0 := by
    linear_combination (7 / 18) * h0 - (13 / 24) * h1 + (1 / 6) * h2 - (1 / 72) * h3
  have k2 : -9 * (b ^ 2) ^ 2 * c ^ 2 + 11 * lam = 0 := by
    linear_combination (-49 / 36) * h0 + (3 / 2) * h1 - (3 / 20) * h2 + (1 / 90) * h3
  have E4 : 11 * b ^ 2 * (c ^ 2) ^ 2 + 333 * (c ^ 2) ^ 3 = 0 := by
    linear_combination -k4 + 9 * k6
  have E2 : 9 * (b ^ 2) ^ 2 * c ^ 2 + 407 * (c ^ 2) ^ 3 = 0 := by
    linear_combination -k2 + 11 * k6
  have hC : (c ^ 2) ^ 6 * (121 * 407 / 9 + 110889) = 0 := by
    linear_combination (121 / 9) * (c ^ 2) ^ 3 * E2 -
      (11 * b ^ 2 * (c ^ 2) ^ 2 - 333 * (c ^ 2) ^ 3) * E4
  have : (c ^ 2) ^ 6 = 0 := (mul_eq_zero.mp hC).resolve_right (by norm_num)
  exact hc (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))

/-! ### The stabilizer -/

theorem inR_neg {x y z p : ℂ} (h : InR x y z p) : InR x y z (-p) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [InR]

/-- **The Möbius stabilizer of the branch points.** -/
theorem stabilizer (a b c d lam : ℂ) (hdet : a * d - b * c ≠ 0)
    (hid : ∀ w, Fh (a * w + b) (c * w + d) = lam * sextic w) :
    b = 0 ∧ c = 0 ∧ a ^ 2 = d ^ 2 := by
  obtain ⟨x, y, z, hR⟩ := exists_roots
  have hQ : ∀ ρ, InR x y z ρ → c * ρ + d ≠ 0 := by
    intro ρ hρ h0
    have h1 := hid ρ
    rw [(hR.sextic_eq_zero_iff ρ).mpr hρ, mul_zero, h0] at h1
    unfold Fh at h1
    have h6 : (a * ρ + b) ^ 6 = 0 := by linear_combination -h1
    have hb : a * ρ + b = 0 := pow_eq_zero_iff (by norm_num) |>.mp h6
    exact hdet (by linear_combination a * h0 - c * hb)
  let m : ℂ → ℂ := fun ρ => (a * ρ + b) / (c * ρ + d)
  have hm : ∀ ρ, InR x y z ρ → InR x y z (m ρ) := by
    intro ρ hρ
    rw [← hR.sextic_eq_zero_iff]
    have h1 := hid ρ
    rw [(hR.sextic_eq_zero_iff ρ).mpr hρ, mul_zero, Fh_eq _ _ (hQ ρ hρ)] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hQ ρ hρ))
  have hinj : ∀ ρ ρ', InR x y z ρ → InR x y z ρ' → m ρ = m ρ' → ρ = ρ' := by
    intro ρ ρ' h h' he
    simp only [m] at he
    rw [div_eq_div_iff (hQ ρ h) (hQ ρ' h')] at he
    have : (a * d - b * c) * (ρ - ρ') = 0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdet)
  classical
  let S : Finset ℂ := {x, -x, y, -y, z, -z}
  have memS : ∀ p, p ∈ S ↔ InR x y z p := by
    intro p; simp only [S, Finset.mem_insert, Finset.mem_singleton, InR]
  have hsurj : ∀ p, InR x y z p → ∃ ρ, InR x y z ρ ∧ m ρ = p := by
    intro p hp
    obtain ⟨ρ, hρ, he⟩ := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := S)
      (fun ρ _ => m ρ) (fun ρ hρ => (memS _).mpr (hm ρ ((memS ρ).mp hρ)))
      (fun ρ ρ' hρ hρ' he => hinj ρ ρ' ((memS ρ).mp hρ) ((memS ρ').mp hρ') he) le_rfl p
      ((memS p).mpr hp)
    exact ⟨ρ, (memS ρ).mp hρ, he.symm⟩
  set α : ℂ := -(a * d + b * c) with hα
  set β : ℂ := 2 * a * b with hβ
  set γ : ℂ := -2 * c * d with hγ
  let E : ℂ → ℂ := fun p => (α * p + β) / (γ * p - α)
  have hden : ∀ ρ, InR x y z ρ → γ * m ρ - α = (a * d - b * c) * (c * -ρ + d) / (c * ρ + d) := by
    intro ρ hρ
    have := hQ ρ hρ
    simp only [m, hα, hγ]
    field_simp
    ring
  have hEm : ∀ ρ, InR x y z ρ → E (m ρ) = m (-ρ) := by
    intro ρ hρ
    have h1 := hQ ρ hρ
    have h2 := hQ (-ρ) (inR_neg hρ)
    have hd := hden ρ hρ
    have hn : α * m ρ + β = (a * d - b * c) * (a * -ρ + b) / (c * ρ + d) := by
      simp only [m, hα, hβ]
      field_simp
      ring
    simp only [E]
    rw [hn, hd]
    simp only [m]
    field_simp
  have hpart : IsPartner x y z α β γ E := by
    intro p hp
    obtain ⟨ρ, hρ, rfl⟩ := hsurj p hp
    have hρn := inR_neg hρ
    have hne : γ * m ρ - α ≠ 0 := by
      rw [hden ρ hρ]
      exact div_ne_zero (mul_ne_zero hdet (hQ (-ρ) hρn)) (hQ ρ hρ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEm ρ hρ]; exact hm _ hρn
    · rw [hEm ρ hρ]
      intro he
      have := hinj _ _ hρn hρ he
      exact hR.zero_of_inR hρ (by linear_combination -this / 2)
    · rw [hEm ρ hρ, hEm (-ρ) hρn, neg_neg]
    · simp only [E]
      field_simp
      ring
  obtain ⟨hg, hb⟩ := partner_classification hR hpart
  have hcd : c * d = 0 := by linear_combination -hg / 2
  have hab : a * b = 0 := by linear_combination hb / 2
  rcases mul_eq_zero.mp hcd with hc | hd
  · rcases mul_eq_zero.mp hab with ha | hb'
    · exact absurd (by rw [ha, hc]; ring) hdet
    · refine ⟨hb', hc, ?_⟩
      have hd : d ≠ 0 := by rintro rfl; exact hdet (by rw [hc]; ring)
      apply diag_case a d lam hd
      intro w
      have := hid w
      rwa [hb', hc] at this
  · rcases mul_eq_zero.mp hab with ha | hb'
    · exfalso
      have hc : c ≠ 0 := by rintro rfl; exact hdet (by rw [ha]; ring)
      apply antidiag_case b c lam hc
      intro w
      have := hid w
      rwa [ha, hd] at this
    · exact absurd (by rw [hd, hb']; ring) hdet

#print axioms stabilizer

end Paper60.Base37.Stab
