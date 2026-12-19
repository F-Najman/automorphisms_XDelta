import Paper60.OpusBases.X60.Hyper

/-! # Only the identity fixes the first branch point

Let `π ∈ R` fix point `0`. By the edge counts (`Hyper`) it fixes point `11` and preserves the three
cells. The frame `W = (0, 11, 2, 4, 7, 9)`, `fP = 1` is then sent to one of 72 candidates. For the
identity candidate a realizing matrix is scalar on the frame, hence everywhere (`frame`), and `π = 1`.
Every other candidate fails the cross-ratio identity `cross_P` forced by a realization, modulo `𝔭`
(`tests_check`). Hence the stabilizer of `0` in `R` is trivial and `|R| ≤ 12` (`card_R_le`).
-/

namespace Paper60.OpusBases.X60

open Matrix Finset Function

instance fact_prime_1009 : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- The determinant of the reduced matrix. -/
def dP (S : Fin 6 → Fin 12) : ZMod 1009 := (MP S).det

theorem MP_update (V : Fin 6 → Fin 12) (k : Fin 6) (y : Fin 12) :
    MP (update V k y) = (MP V).updateRow k (PP y) := by
  ext a b
  rw [updateRow_apply]
  split_ifs with h
  · subst h
    simp [MP]
  · simp [MP, update_of_ne h]

theorem dP_update {V : Fin 6 → Fin 12} {y : Fin 12} {a : Fin 6 → ZMod 1009}
    (h : PP y = ∑ j, a j • PP (V j)) (k : Fin 6) : dP (update V k y) = a k * dP V := by
  rw [dP, MP_update, h]
  have : (∑ j, a j • PP (V j)) = ∑ j, a j • (MP V) j := rfl
  rw [this, det_updateRow_sum, smul_eq_mul]
  rfl

theorem dP_comp_perm (V : Fin 6 → Fin 12) (σ : Equiv.Perm (Fin 6)) :
    dP (V ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ZMod 1009) * dP V := by
  have : MP (V ∘ σ) = (MP V).submatrix σ id := by
    ext a b
    rfl
  rw [dP, this, det_permute]
  rfl

theorem prod_update_swap (c : Fin 12 → ℂ) (W : Fin 6 → Fin 12)
    (k l : Fin 6) (x f : Fin 12) :
    (∏ a, c (update W k x a)) * ∏ a, c (update W l f a) =
      (∏ a, c (update W l x a)) * ∏ a, c (update W k f a) := by
  have e (m : Fin 6) (y : Fin 12) : ∏ a, c (update W m y a) = c y * ∏ a ∈ univ \ {m}, c (W a) := by
    have : (fun a => c (update W m y a)) = update (c ∘ W) m (c y) := comp_update c W m y
    rw [this, prod_update_of_mem (mem_univ m)]
    rfl
  rw [e, e, e, e]
  ring

/-- **The cross-ratio identity over `ℂ`.** -/
theorem cross_C {g : Matrix (Fin 6) (Fin 6) ℂ} {π : Equiv.Perm (Fin 12)} (hg : Realizes g π)
    (W : Fin 6 → Fin 12) (k l : Fin 6) (x f : Fin 12) :
    (MS (update W k x)).det * (MS (update W l f)).det * (MS (π ∘ update W l x)).det *
        (MS (π ∘ update W k f)).det =
      (MS (π ∘ update W k x)).det * (MS (π ∘ update W l f)).det * (MS (update W l x)).det *
        (MS (update W k f)).det := by
  choose c _ hc using hg.2
  have e := det_mul_realize hc
  have hP := prod_update_swap c W k l x f
  have key : (MS (update W k x)).det * (MS (update W l f)).det * (MS (π ∘ update W l x)).det *
        (MS (π ∘ update W k f)).det * g.det ^ 2 =
      (MS (π ∘ update W k x)).det * (MS (π ∘ update W l f)).det * (MS (update W l x)).det *
        (MS (update W k f)).det * g.det ^ 2 := by
    calc _ = ((MS (update W k x)).det * g.det) * ((MS (update W l f)).det * g.det) *
          (MS (π ∘ update W l x)).det * (MS (π ∘ update W k f)).det := by ring
      _ = ((∏ a, c (update W k x a)) * ∏ a, c (update W l f a)) *
          (MS (π ∘ update W k x)).det * (MS (π ∘ update W l f)).det *
          (MS (π ∘ update W l x)).det * (MS (π ∘ update W k f)).det := by rw [e, e]; ring
      _ = ((∏ a, c (update W l x a)) * ∏ a, c (update W k f a)) *
          (MS (π ∘ update W k x)).det * (MS (π ∘ update W l f)).det *
          (MS (π ∘ update W l x)).det * (MS (π ∘ update W k f)).det := by rw [hP]
      _ = ((MS (update W l x)).det * g.det) * ((MS (update W k f)).det * g.det) *
          (MS (π ∘ update W k x)).det * (MS (π ∘ update W l f)).det := by rw [e, e]; ring
      _ = _ := by ring
  exact mul_right_cancel₀ (pow_ne_zero 2 hg.1) key

/-- **The cross-ratio identity modulo `𝔭`.** -/
theorem cross_P {g : Matrix (Fin 6) (Fin 6) ℂ} {π : Equiv.Perm (Fin 12)} (hg : Realizes g π)
    (W : Fin 6 → Fin 12) (k l : Fin 6) (x f : Fin 12) :
    dP (update W k x) * dP (update W l f) * dP (π ∘ update W l x) * dP (π ∘ update W k f) =
      dP (π ∘ update W k x) * dP (π ∘ update W l f) * dP (update W l x) * dP (update W k f) := by
  have hC := cross_C hg W k l x f
  simp only [det_MS, ← map_mul] at hC
  have := congrArg evalP (evalC_injective hC)
  simpa only [map_mul, det_MP, dP] using this

/-! ### The frame -/

theorem rows_span {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.det ≠ 0) (v : Fin 6 → ℂ) :
    v = ∑ k, (v ᵥ* M⁻¹) k • M k := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have : ∑ k, (v ᵥ* M⁻¹) k • M k = (v ᵥ* M⁻¹) ᵥ* M := by
    funext j
    simp [vecMul, dotProduct, Finset.sum_apply]
  rw [this, vecMul_vecMul, nonsing_inv_mul M hu, vecMul_one]

theorem rows_indep {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.det ≠ 0) {a : Fin 6 → ℂ}
    (h : ∑ k, a k • M k = 0) : a = 0 := by
  by_contra ha
  apply hM
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨a, ha, ?_⟩
  rw [← h]
  funext j
  simp [vecMul, dotProduct, Finset.sum_apply]

theorem βK_six : ∀ i, βK i 6 = 4 := by decide +kernel

theorem b6_five (i : Fin 12) : b6 i 5 = 4 := by
  show evalC (βK i (H6 5)) = 4
  rw [show H6 5 = 6 from rfl, βK_six, map_ofNat]

theorem βK_H6_ne : ∀ i j : Fin 12, i ≠ j → ∃ a, βK i (H6 a) ≠ βK j (H6 a) := by
  decide +kernel

theorem b6_injective : Function.Injective b6 := by
  intro i j h
  by_contra hij
  obtain ⟨a, ha⟩ := βK_H6_ne i j hij
  exact ha (evalC_injective (congrFun h a))

/-- A realization fixing the frame `W, fP` is a scalar. -/
theorem scalar_of_fix {g : Matrix (Fin 6) (Fin 6) ℂ} {π : Equiv.Perm (Fin 12)} (hg : Realizes g π)
    (hW : ∀ k, π (W k) = W k) (hf : π fP = fP) :
    ∃ c : Fin 12 → ℂ, (∀ i, c i ≠ 0) ∧ (∀ i, g *ᵥ b6 i = c i • b6 (π i)) ∧
      ∀ v, g *ᵥ v = c fP • v := by
  choose c hc0 hc using hg.2
  have hΔ : (MS W).det ≠ 0 := det_MS_ne (det_MP_ne_of_inv Winv_spec)
  set M := MS W
  have hrow (k : Fin 6) : M k = b6 (W k) := rfl
  -- coordinates of `fP`
  set γ := b6 fP ᵥ* M⁻¹
  have hγ : b6 fP = ∑ k, γ k • M k := rows_span hΔ _
  have hγ0 (k : Fin 6) : γ k ≠ 0 := by
    have hne : (MS (update W k fP)).det ≠ 0 := by
      apply det_MS_ne
      have hcoord : PP fP = ∑ j, coordP fP j • PP (W j) := by
        have h' : (Wlist.contains fP || decide (PP fP = ∑ j, coordP fP j • PP (W j))) = true :=
          List.all_eq_true.mp coordP_check fP (List.mem_finRange _)
        rw [show Wlist.contains fP = false from rfl, Bool.false_or] at h'
        exact of_decide_eq_true h'
      rw [← dP, dP_update hcoord]
      exact mul_ne_zero (coordP_fP_ne k) (det_MP_ne_of_inv Winv_spec)
    have : MS (update W k fP) = M.updateRow k (∑ j, γ j • M j) := by
      ext a b
      rw [updateRow_apply]
      split_ifs with h
      · subst h
        simp only [MS, of_apply, update_self]
        rw [← hγ]
      · simp only [MS, M, of_apply, update_of_ne h]
    rw [this, det_updateRow_sum, smul_eq_mul] at hne
    exact left_ne_zero_of_mul hne
  -- all multipliers on the frame agree
  have hcW (k : Fin 6) : c (W k) = c fP := by
    have e1 : g *ᵥ b6 fP = c fP • b6 fP := by rw [hc, hf]
    have e2 : g *ᵥ b6 fP = ∑ k, (γ k * c (W k)) • M k := by
      conv_lhs => rw [hγ]
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mulVec_smul, hrow, hc, hW, smul_smul]
    have e3 : c fP • b6 fP = ∑ k, (c fP * γ k) • M k := by
      conv_lhs => rw [hγ]
      rw [Finset.smul_sum]
      simp only [smul_smul]
    have h0 : ∑ k, (γ k * (c (W k) - c fP)) • M k = 0 := by
      have : ∑ k, (γ k * c (W k)) • M k - ∑ k, (c fP * γ k) • M k = 0 := by
        rw [← e2, ← e3, e1, sub_self]
      rw [← this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul, show γ k * (c (W k) - c fP) = γ k * c (W k) - c fP * γ k by ring]
    have := congrFun (rows_indep hΔ h0) k
    simp only [Pi.zero_apply, mul_eq_zero, hγ0 k, false_or, sub_eq_zero] at this
    exact this
  -- `g` is scalar
  have hscal (v : Fin 6 → ℂ) : g *ᵥ v = c fP • v := by
    rw [rows_span hΔ v, mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, hrow, hc, hW, hcW, smul_comm (c fP)]
  exact ⟨c, hc0, hc, hscal⟩

/-- **The frame lemma.** A realization fixing the frame `W, fP` is trivial. -/
theorem frame {g : Matrix (Fin 6) (Fin 6) ℂ} {π : Equiv.Perm (Fin 12)} (hg : Realizes g π)
    (hW : ∀ k, π (W k) = W k) (hf : π fP = fP) : π = 1 := by
  obtain ⟨c, hc0, hc, hscal⟩ := scalar_of_fix hg hW hf
  ext i
  have e := (hscal (b6 i)).symm.trans (hc i)
  have e5 := congrFun e 5
  simp only [Pi.smul_apply, smul_eq_mul, b6_five] at e5
  have hci : c fP = c i := by linear_combination e5 / 4
  rw [hci] at e
  rw [Equiv.Perm.one_apply]
  exact congrArg _ (b6_injective (smul_right_injective _ (hc0 i) e)).symm

/-! ### The stabilizer -/

theorem coord_of_not_mem {y : Fin 12} (hy : Wlist.contains y = false) :
    PP y = ∑ j, coordP y j • PP (W j) := by
  have h' : (Wlist.contains y || decide (PP y = ∑ j, coordP y j • PP (W j))) = true :=
    List.all_eq_true.mp coordP_check y (List.mem_finRange _)
  rw [hy, Bool.false_or] at h'
  exact of_decide_eq_true h'

/-- The cross-ratio identity in coordinates. -/
theorem cross_coord {g : Matrix (Fin 6) (Fin 6) ℂ} {π : Equiv.Perm (Fin 12)} (hg : Realizes g π)
    (σ : Equiv.Perm (Fin 6)) (hσ : ∀ k, π (W k) = W (σ k)) {x f : Fin 12}
    (hx : Wlist.contains x = false) (hf : Wlist.contains f = false)
    (hx' : Wlist.contains (π x) = false) (hf' : Wlist.contains (π f) = false) (k l : Fin 6) :
    coordP x k * coordP f l * coordP (π x) (σ l) * coordP (π f) (σ k) =
      coordP (π x) (σ k) * coordP (π f) (σ l) * coordP x l * coordP f k := by
  have hΔ : dP W ≠ 0 := det_MP_ne_of_inv Winv_spec
  set s : ZMod 1009 := ((Equiv.Perm.sign σ : ℤ) : ZMod 1009)
  have hs : s * s = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
  have hperm (y : Fin 12) (m : Fin 6) :
      dP (π ∘ update W m y) = s * dP (update W (σ m) (π y)) := by
    have : (π : Fin 12 → Fin 12) ∘ update W m y = update W (σ m) (π y) ∘ σ := by
      rw [comp_update, update_comp_eq_of_injective _ σ.injective]
      congr 1
      funext a
      exact hσ a
    rw [this, dP_comp_perm]
  have e := cross_P hg W k l x f
  simp only [hperm, dP_update (coord_of_not_mem hx), dP_update (coord_of_not_mem hf),
    dP_update (coord_of_not_mem hx'), dP_update (coord_of_not_mem hf')] at e
  apply mul_right_cancel₀ (pow_ne_zero 4 hΔ)
  linear_combination e - (coordP x k * coordP f l * coordP (π x) (σ l) * coordP (π f) (σ k) -
      coordP (π x) (σ k) * coordP (π f) (σ l) * coordP x l * coordP f k) * dP W ^ 4 * hs

theorem cellOf_count : ((List.finRange 12).all fun y => (List.finRange 12).all fun z =>
    edgeCount z != edgeCount y || (cellOf y).contains z) = true := by
  decide +kernel

theorem mem_cellOf {π : Equiv.Perm (Fin 12)} (hπ : π ∈ R) (h0 : π 0 = 0) (y : Fin 12) :
    π y ∈ cellOf y := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp cellOf_count y (List.mem_finRange _)) (π y)
    (List.mem_finRange _)
  rw [edgeCount_perm hπ h0 y] at h
  simpa using h

theorem cellOf_out : ((List.finRange 12).all fun x =>
    Wlist.contains x || (cellOf x).all fun z => !Wlist.contains z) = true := by
  decide +kernel

theorem posW_check : (Wlist.all fun z => decide (W (posW z) = z)) = true := by decide +kernel

/-- **The stabilizer of the first branch point in `R` is trivial.** -/
theorem stab_trivial {π : Equiv.Perm (Fin 12)} (hπ : π ∈ R) (h0 : π 0 = 0) : π = 1 := by
  have hcell := mem_cellOf hπ h0
  obtain ⟨g, hg⟩ := hπ
  have h11 : π 11 = 11 := by simpa [cellOf, cell14, cell16, cell18] using hcell 11
  have h2 : π 2 ∈ cell14 := by simpa [cellOf, cell14] using hcell 2
  have h4 : π 4 ∈ cell14 := by simpa [cellOf, cell14] using hcell 4
  have h7 : π 7 ∈ cell14 := by simpa [cellOf, cell14] using hcell 7
  have h9 : π 9 ∈ cell14 := by simpa [cellOf, cell14] using hcell 9
  have h1 : π 1 ∈ cellF := by simpa [cellOf, cellF, cell14, cell16] using hcell 1
  have hnd : [π 2, π 4, π 7, π 9].Nodup := by
    simp
  have hc : checkCand (π 2) (π 4) (π 7) (π 9) (π 1) = true := by
    have := List.all_eq_true.mp tests_check (π 2) h2
    have := List.all_eq_true.mp this (π 4) h4
    have := List.all_eq_true.mp this (π 7) h7
    have := List.all_eq_true.mp this (π 9) h9
    have := List.all_eq_true.mp this (π 1) h1
    simpa [hnd] using this
  -- the frame permutation
  have hWmem (k : Fin 6) : π (W k) ∈ Wlist := by
    fin_cases k
    · simp [W, Wlist, h0]
    · simp [W, Wlist, h11]
    · have := h2
      simp only [cell14, List.mem_cons, List.mem_nil_iff, or_false] at this
      simp only [W, Wlist, List.mem_cons, List.mem_nil_iff, or_false]
      show π 2 = 0 ∨ π 2 = 11 ∨ _
      tauto
    · have := h4
      simp only [cell14, List.mem_cons, List.mem_nil_iff, or_false] at this
      simp only [W, Wlist, List.mem_cons, List.mem_nil_iff, or_false]
      show π 4 = 0 ∨ π 4 = 11 ∨ _
      tauto
    · have := h7
      simp only [cell14, List.mem_cons, List.mem_nil_iff, or_false] at this
      simp only [W, Wlist, List.mem_cons, List.mem_nil_iff, or_false]
      show π 7 = 0 ∨ π 7 = 11 ∨ _
      tauto
    · have := h9
      simp only [cell14, List.mem_cons, List.mem_nil_iff, or_false] at this
      simp only [W, Wlist, List.mem_cons, List.mem_nil_iff, or_false]
      show π 9 = 0 ∨ π 9 = 11 ∨ _
      tauto
  have hpos (k : Fin 6) : W (posW (π (W k))) = π (W k) := by
    have := List.all_eq_true.mp posW_check (π (W k)) (hWmem k)
    simpa using this
  have hinj : Function.Injective fun k => posW (π (W k)) := by
    intro a b h
    have : π (W a) = π (W b) := by rw [← hpos a, ← hpos b]; exact congrArg W h
    have hWi : Function.Injective W := by decide
    exact hWi (π.injective this)
  set σ : Equiv.Perm (Fin 6) := Equiv.ofBijective _ hinj.bijective_of_finite
  have hσ (k : Fin 6) : π (W k) = W (σ k) := (hpos k).symm
  unfold checkCand at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨e2, e4⟩, e7⟩, e9⟩, e1⟩ | ⟨t, ht, htest⟩
  · refine frame hg (fun k => ?_) e1
    fin_cases k
    · exact h0
    · exact h11
    · exact e2
    · exact e4
    · exact e7
    · exact e9
  · obtain ⟨⟨q2, q3, q4, q5, qf⟩, x, k, l⟩ := t
    obtain ⟨⟨⟨⟨ht1, hx⟩, hxf⟩, hkl⟩, hall⟩ := htest
    simp only [Prod.mk.injEq] at ht1
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht1
    simp only [Bool.not_eq_true', bne_iff_ne, ne_eq] at hx hxf hkl
    have hxW : Wlist.contains x = false := by simpa using hx
    have hcx := List.all_eq_true.mp hall (π x) (hcell x)
    -- `π x` is not among the images of the frame
    have hx_ne : ∀ y ∈ [0, 11, 2, 4, 7, 9, 1], π x ≠ π y := by
      intro y hy hxy
      have := π.injective hxy
      subst this
      simp [Wlist, fP] at hx hxf hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    have hused : [0, partnerP, π 2, π 4, π 7, π 9, π 1].contains (π x) = false := by
      have h0' := hx_ne 0 (by simp)
      have h11' := hx_ne 11 (by simp)
      simp only [List.contains_eq_any_beq, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨by rwa [h0] at h0', by rwa [h11] at h11', hx_ne 2 (by simp), hx_ne 4 (by simp),
        hx_ne 7 (by simp), hx_ne 9 (by simp), hx_ne 1 (by simp)⟩
    rw [hused, Bool.false_or] at hcx
    have hσ' : (![posW 0, posW partnerP, posW (π 2), posW (π 4), posW (π 7), posW (π 9)] :
        Fin 6 → Fin 6) = σ := by
      funext k
      fin_cases k
      · show posW 0 = posW (π (W 0)); rw [show W 0 = 0 from rfl, h0]
      · show posW 11 = posW (π (W 1)); rw [show W 1 = 11 from rfl, h11]
      · rfl
      · rfl
      · rfl
      · rfl
    rw [hσ'] at hcx
    have hpx : Wlist.contains (π x) = false := by
      have h' := List.all_eq_true.mp cellOf_out x (List.mem_finRange _)
      rw [hxW, Bool.false_or] at h'
      have := List.all_eq_true.mp h' (π x) (hcell x)
      simpa using this
    have hpf : Wlist.contains (π fP) = false := by
      have := h1
      simp only [cellF, cell16] at this
      simp only [fP]
      rcases List.mem_cons.mp this with h | h
      · rw [h]; rfl
      · simp at h; rcases h with h | h <;> rw [h] <;> rfl
    have e := cross_coord hg σ hσ hxW (by rfl) hpx hpf k l
    simp only [crossFails, bne_iff_ne, ne_eq] at hcx
    exact (hcx e).elim

/-- **`|R| ≤ 12`.** -/
theorem card_R_le : Nat.card R ≤ 12 := by
  have hinj : Function.Injective fun π : R => (π : Equiv.Perm (Fin 12)) 0 := by
    intro π π' h
    have hm : (π'⁻¹ * π : R) = 1 := by
      apply Subtype.ext
      apply stab_trivial (π'⁻¹ * π).2
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
      rw [show (π : Equiv.Perm (Fin 12)) 0 = (π' : Equiv.Perm (Fin 12)) 0 from h]
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact (inv_mul_eq_one.mp hm).symm
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

end Paper60.OpusBases.X60
