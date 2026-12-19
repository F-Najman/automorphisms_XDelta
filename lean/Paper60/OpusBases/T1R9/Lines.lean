import Paper60.OpusBases.T1R9.Rank2

/-! # Congruences permute the decomposable forms, the lines and their meeting points

Let `A` act on `Ω` by a congruence: `Ω(A x) = c P Ω(x) Pᵀ` with `c ≠ 0`, `P` invertible (`Cong`).

* `Pᵀ ω P` lies in the annihilator `N` when `ω` does (`cong_inN`), and is decomposable when `ω`
  is. So `Pᵀ ω_i P` is a nonzero multiple of some `ω_{π i}` (`T1R9.rank2`), and `π` is a
  permutation (`perm_exists`): the forms `ω_i` are pairwise non-proportional (`om_nonprop`).
* `ker ω_i ∩ ker ω_j` is the line spanned by `y_ij` (`ker_line`, from `T1R9.ker_cert`), and
  `P` maps `ker ω_{π i}` into `ker ω_i`. So `P y_{π i π j}` is a nonzero multiple of `y_ij`
  (`P_y`).
* The point `s_ijm` (the line `ℓ_ij` meets `ℓ_kl`, `{k, l}` the complement of `{i, j, m}`) has
  `Ω(s_ijm) = y_ij ∧ y_kl` (`T1R9.sK_wedge`). Hence `A s_{π i π j π m}` is a nonzero multiple of
  `s_ijm` (`A_s`). -/

namespace Paper60.OpusBases.T1R9

open Matrix Finset

/-! ### Complex objects -/

/-- The decomposable forms over `ℂ`. -/
noncomputable def ωC (k : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun a b => ev (omK k a b)

noncomputable def yC (i j : Fin 5) : Fin 5 → ℂ := fun a => ev (yK i j a)

noncomputable def sC (i j m : Fin 5) : Fin 6 → ℂ := fun t => ev (sK i j m t)

/-- `u ∧ v` over `ℂ`. -/
def wedgeC (u v : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun a b => u a * v b - u b * v a

theorem sum3_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  have : ∀ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, f a b c := fun a => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_comm]

theorem ωC_eq (k : Fin 5) : ωC k = ∑ l, ptC k l • NC l := by
  ext a b
  simp only [ωC, Matrix.of_apply, omK, ev_sum, ev_zsmul, Matrix.sum_apply, Matrix.smul_apply,
    NC, Matrix.map_apply, smul_eq_mul, ptC]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ev_wedgeK (u v : Fin 5 → K5) (a b : Fin 5) :
    ev (wedgeK u v a b) = wedgeC (fun c => ev (u c)) (fun c => ev (v c)) a b := by
  simp [wedgeK, wedgeC, ev_sub, ev_mul]

theorem ωC_inN (k : Fin 5) : InN (ωC k) := by
  rw [ωC_eq]
  refine ⟨fun a b => ?_, fun i => ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, NC, Matrix.map_apply, smul_eq_mul,
      NZ_skew _ a b, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  · have key (l : Fin 4) : ∑ a, ∑ b, (AZ i a b : ℂ) * (NZ l a b : ℂ) = 0 := by
      have := congrArg (Int.cast : ℤ → ℂ) (NZ_ann l i)
      push_cast at this
      exact this
    simp only [Matrix.sum_apply, Matrix.smul_apply, NC, Matrix.map_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [sum3_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    calc ∑ a, ∑ b, (AZ i a b : ℂ) * (ptC k l * (NZ l a b : ℂ))
        = ptC k l * ∑ a, ∑ b, (AZ i a b : ℂ) * (NZ l a b : ℂ) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [key, mul_zero]

/-! ### Generic identities -/

theorem pair_trace (M X : Matrix (Fin 5) (Fin 5) ℂ) :
    ∑ a, ∑ b, M a b * X a b = trace (Mᵀ * X) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

theorem pairing_cong (M ω P : Matrix (Fin 5) (Fin 5) ℂ) :
    ∑ a, ∑ b, M a b * (Pᵀ * ω * P) a b = ∑ c, ∑ d, (P * M * Pᵀ) c d * ω c d := by
  rw [pair_trace, pair_trace]
  rw [show Mᵀ * (Pᵀ * ω * P) = (Mᵀ * Pᵀ * ω) * P by simp only [Matrix.mul_assoc]]
  rw [trace_mul_comm]
  congr 1
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem wedge_cong (u v : Fin 5 → ℂ) (P : Matrix (Fin 5) (Fin 5) ℂ) :
    P * wedgeC u v * Pᵀ = wedgeC (P *ᵥ u) (P *ᵥ v) := by
  ext a b
  simp only [wedgeC, Matrix.mul_apply, Matrix.of_apply, transpose_apply, mulVec, dotProduct,
    Fin.sum_univ_five]
  ring

theorem wedge_congT (u v : Fin 5 → ℂ) (P : Matrix (Fin 5) (Fin 5) ℂ) :
    Pᵀ * wedgeC u v * P = wedgeC (Pᵀ *ᵥ u) (Pᵀ *ᵥ v) := by
  simpa using wedge_cong u v Pᵀ

theorem Pf_wedge (u v : Fin 5 → ℂ) (j : Fin 5) : Pf j (wedgeC u v) = 0 := by
  fin_cases j <;> simp [Pf, pf4, wedgeC] <;> ring

theorem Pf_smul (c : ℂ) (M : Matrix (Fin 5) (Fin 5) ℂ) (j : Fin 5) :
    Pf j (c • M) = c ^ 2 * Pf j M := by
  fin_cases j <;> simp [Pf, pf4] <;> ring

/-! ### Decomposability and non-proportionality of the `ω_k` -/

theorem ωC_decomp (k : Fin 5) :
    ev (omK k (rowA k).1 (rowA k).2) • ωC k =
      wedgeC (fun c => ev (omK k (rowA k).1 c)) (fun c => ev (omK k (rowA k).2 c)) := by
  ext a b
  have := congrArg ev (omK_decomp k a b)
  rw [ev_mul, ev_wedgeK] at this
  simpa [ωC] using this

theorem ωC_lead_ne (k : Fin 5) : ev (omK k (rowA k).1 (rowA k).2) ≠ 0 :=
  ev_ne_zero _ (om_inv k).2 (om_inv k).1

theorem ωC_ne (k : Fin 5) : ωC k ≠ 0 := by
  intro h
  apply ωC_lead_ne k
  have := congrFun (congrFun h (rowA k).1) (rowA k).2
  simpa [ωC] using this

theorem ωC_nonprop {i j : Fin 5} (hij : i ≠ j) {a b : ℂ} (ha : a ≠ 0)
    (h : a • ωC i = b • ωC j) : False := by
  set p := npPos i j
  have hm := ev_ne_zero _ (om_nonprop i j hij).2 (om_nonprop i j hij).1
  rw [ev_sub, ev_mul, ev_mul] at hm
  apply hm
  have h1 := congrFun (congrFun h p.1.1) p.1.2
  have h2 := congrFun (congrFun h p.2.1) p.2.2
  simp only [Matrix.smul_apply, smul_eq_mul, ωC, Matrix.of_apply] at h1 h2
  have : a * (ev (omK i p.1.1 p.1.2) * ev (omK j p.2.1 p.2.2) -
      ev (omK i p.2.1 p.2.2) * ev (omK j p.1.1 p.1.2)) = 0 := by
    linear_combination ev (omK j p.2.1 p.2.2) * h1 - ev (omK j p.1.1 p.1.2) * h2
  exact (mul_eq_zero.mp this).resolve_left ha

/-! ### Congruences -/

/-- `A` acts on `Ω` by a congruence. -/
structure Cong (A : Matrix (Fin 6) (Fin 6) ℂ) where
  c : ℂ
  P : Matrix (Fin 5) (Fin 5) ℂ
  hc : c ≠ 0
  hP : P.det ≠ 0
  hO : ∀ x, Om (A *ᵥ x) = c • (P * Om x * Pᵀ)

theorem pair_Om (y : Fin 6 → ℂ) {ω : Matrix (Fin 5) (Fin 5) ℂ} (hω : InN ω) :
    ∑ c, ∑ d, Om y c d * ω c d = 0 := by
  simp only [Om_apply, Finset.sum_mul]
  rw [sum3_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := hω.2 j
  calc ∑ c, ∑ d, y j * (AZ j c d : ℂ) * ω c d = y j * ∑ c, ∑ d, (AZ j c d : ℂ) * ω c d := by
        simp only [Finset.mul_sum, mul_assoc]
    _ = 0 := by rw [this, mul_zero]

theorem cong_inN {A : Matrix (Fin 6) (Fin 6) ℂ} (C : Cong A) {ω : Matrix (Fin 5) (Fin 5) ℂ}
    (hω : InN ω) : InN (C.Pᵀ * ω * C.P) := by
  refine ⟨fun a b => ?_, fun i => ?_⟩
  · simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hω.1 c d]
    ring
  · have h1 : ∑ a, ∑ b, (AZ i a b : ℂ) * (C.Pᵀ * ω * C.P) a b =
        ∑ c, ∑ d, (C.P * AC i * C.Pᵀ) c d * ω c d := pairing_cong (AC i) ω C.P
    rw [h1]
    have h2 : C.P * AC i * C.Pᵀ = C.c⁻¹ • Om (A *ᵥ Pi.single i 1) := by
      rw [C.hO, Om_single, smul_smul, inv_mul_cancel₀ C.hc, one_smul]
    rw [h2]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [pair_Om _ hω, mul_zero]

theorem cong_decomp {A : Matrix (Fin 6) (Fin 6) ℂ} (C : Cong A) (k : Fin 5) (j : Fin 5) :
    Pf j (C.Pᵀ * ωC k * C.P) = 0 := by
  have hl := ωC_lead_ne k
  have e : C.Pᵀ * ωC k * C.P = (ev (omK k (rowA k).1 (rowA k).2))⁻¹ •
      (C.Pᵀ * (ev (omK k (rowA k).1 (rowA k).2) • ωC k) * C.P) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hl, one_smul]
  rw [e, Pf_smul, ωC_decomp, wedge_congT, Pf_wedge, mul_zero]

/-- **A congruence maps each `ω_i` to a nonzero multiple of some `ω_k`.** -/
theorem cong_image {A : Matrix (Fin 6) (Fin 6) ℂ} (C : Cong A) (i : Fin 5) :
    ∃ k : Fin 5, ∃ μ : ℂ, μ ≠ 0 ∧ C.Pᵀ * ωC i * C.P = μ • ωC k := by
  set ω' := C.Pᵀ * ωC i * C.P
  have hN := cong_inN C (ωC_inN i)
  have hspan := N_span ω' hN
  obtain ⟨k, μ, ht⟩ := rank2 (fun l => ω' (pivN l).1 (pivN l).2) (fun j => by
    rw [← hspan]; exact cong_decomp C i j)
  have hω' : ω' = μ • ωC k := by
    rw [hspan, ωC_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    congr 1
    exact congrFun ht l
  refine ⟨k, μ, fun h0 => ?_, hω'⟩
  rw [h0, zero_smul] at hω'
  apply ωC_ne i
  have hPt : IsUnit (C.Pᵀ).det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr C.hP
  have hP : IsUnit C.P.det := isUnit_iff_ne_zero.mpr C.hP
  calc ωC i = (C.Pᵀ)⁻¹ * (C.Pᵀ * ωC i * C.P) * C.P⁻¹ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hPt, Matrix.one_mul,
          Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one]
    _ = 0 := by rw [show C.Pᵀ * ωC i * C.P = ω' from rfl, hω', Matrix.mul_zero, Matrix.zero_mul]

theorem cong_cancel {P : Matrix (Fin 5) (Fin 5) ℂ} (hP : P.det ≠ 0) {X Y : Matrix (Fin 5) (Fin 5) ℂ}
    (h : Pᵀ * X * P = Pᵀ * Y * P) : X = Y := by
  have hPt : IsUnit (Pᵀ).det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hP
  have hP' : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have e (Z : Matrix (Fin 5) (Fin 5) ℂ) : Z = (Pᵀ)⁻¹ * (Pᵀ * Z * P) * P⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hPt, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hP', Matrix.mul_one]
  rw [e X, e Y, h]

/-- **The induced permutation.** -/
theorem perm_exists {A : Matrix (Fin 6) (Fin 6) ℂ} (C : Cong A) :
    ∃ (π : Equiv.Perm (Fin 5)) (μ : Fin 5 → ℂ), (∀ i, μ i ≠ 0) ∧
      ∀ i, C.Pᵀ * ωC i * C.P = μ i • ωC (π i) := by
  choose f μ hμ hf using cong_image C
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    apply ωC_nonprop hne (hμ j)
    apply cong_cancel C.hP
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hf i, hf j, hij,
      smul_smul, smul_smul, mul_comm]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), μ, hμ, hf⟩

/-! ### Kernels and lines -/

theorem yC_symm (i j : Fin 5) : yC i j = yC j i := by
  show (fun a => ev (yK i j a)) = (fun a => ev (yK j i a))
  rw [yK_symm i j]

theorem ωC_mulVec (k : Fin 5) (u : Fin 5 → K5) (a : Fin 5) :
    (ωC k *ᵥ fun b => ev (u b)) a = ev (kmv (omK k) u a) := by
  simp only [mulVec, dotProduct, ωC, Matrix.of_apply, kmv, ev_kdot]

theorem ωC_yC (i j : Fin 5) (hij : i ≠ j) : ωC i *ᵥ yC i j = 0 ∧ ωC j *ᵥ yC i j = 0 := by
  have h := yK_ker i j hij
  constructor
  · funext a
    show (ωC i *ᵥ fun b => ev (yK i j b)) a = 0
    rw [ωC_mulVec, h.1]
    exact ev_zero
  · funext a
    show (ωC j *ᵥ fun b => ev (yK i j b)) a = 0
    rw [ωC_mulVec, h.2]
    exact ev_zero

theorem yC_pivot_ne (i j : Fin 5) (hij : i ≠ j) : yC i j (ypiv i j) ≠ 0 :=
  ev_ne_zero _ (y_inv i j hij).2 (y_inv i j hij).1

theorem yC_ne (i j : Fin 5) (hij : i ≠ j) : yC i j ≠ 0 := fun h =>
  yC_pivot_ne i j hij (by rw [h]; rfl)

theorem ker_cert_C (i j : Fin 5) (hij : i ≠ j) (a b : Fin 5) :
    (kerD i j : ℂ) * ((if a = b then yC i j (ypiv i j) else 0) -
      (if ypiv i j = b then yC i j a else 0)) =
    ∑ r, ev (kerA i j a r) * ωC i r b + ∑ r, ev (kerB i j a r) * ωC j r b := by
  have e := congrArg ev (ker_cert i j a b hij)
  rw [ev_zsmul, ev_sub, ev_add, ev_sum, ev_sum] at e
  simp only [ev_mul] at e
  by_cases hab : a = b <;> by_cases hpb : ypiv i j = b <;>
    simp only [hab, hpb, if_true, if_false, ite_true, ite_false, ev_zero] at e ⊢ <;> exact e

/-- **`ker ω_i ∩ ker ω_j` is spanned by `y_ij`.** -/
theorem ker_line (i j : Fin 5) (hij : i ≠ j) (u : Fin 5 → ℂ) (h1 : ωC i *ᵥ u = 0)
    (h2 : ωC j *ᵥ u = 0) : u = (u (ypiv i j) / yC i j (ypiv i j)) • yC i j := by
  have hy := yC_pivot_ne i j hij
  have hD : (kerD i j : ℂ) ≠ 0 := by exact_mod_cast kerD_ne i j
  have key (a : Fin 5) : (kerD i j : ℂ) * (u a * yC i j (ypiv i j) - u (ypiv i j) * yC i j a) =
      0 := by
    have hsum : ∑ b, u b * ((kerD i j : ℂ) * ((if a = b then yC i j (ypiv i j) else 0) -
        (if ypiv i j = b then yC i j a else 0))) =
        (kerD i j : ℂ) * (u a * yC i j (ypiv i j) - u (ypiv i j) * yC i j a) := by
      simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
    rw [← hsum]
    simp only [ker_cert_C i j hij a, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hA : ∑ b, ∑ r, u b * (ev (kerA i j a r) * ωC i r b) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have := congrFun h1 r
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      calc ∑ b, u b * (ev (kerA i j a r) * ωC i r b)
          = ev (kerA i j a r) * ∑ b, ωC i r b * u b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have hB : ∑ b, ∑ r, u b * (ev (kerB i j a r) * ωC j r b) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have := congrFun h2 r
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      calc ∑ b, u b * (ev (kerB i j a r) * ωC j r b)
          = ev (kerB i j a r) * ∑ b, ωC j r b * u b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    rw [hA, hB, add_zero]
  funext a
  have := (mul_eq_zero.mp (key a)).resolve_left hD
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hy]
  linear_combination this

theorem inv_mulVec_cancel {Q : Matrix (Fin 5) (Fin 5) ℂ} (hQ : IsUnit Q.det) (v : Fin 5 → ℂ) :
    Q⁻¹ *ᵥ (Q *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec]

theorem kernel_transport {P : Matrix (Fin 5) (Fin 5) ℂ} (hP : P.det ≠ 0) {i k : Fin 5} {μ : ℂ}
    (h : Pᵀ * ωC i * P = μ • ωC k) {u : Fin 5 → ℂ} (hu : ωC k *ᵥ u = 0) :
    ωC i *ᵥ (P *ᵥ u) = 0 := by
  have hPt : IsUnit (Pᵀ).det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hP
  have e : Pᵀ *ᵥ (ωC i *ᵥ (P *ᵥ u)) = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, h, smul_mulVec, hu, smul_zero]
  rw [← inv_mulVec_cancel hPt (ωC i *ᵥ (P *ᵥ u)), e, mulVec_zero]

/-- **`P y_{π i π j}` is a nonzero multiple of `y_ij`.** -/
theorem P_y {P : Matrix (Fin 5) (Fin 5) ℂ} (hP : P.det ≠ 0) {π : Equiv.Perm (Fin 5)}
    {μ : Fin 5 → ℂ} (hf : ∀ i, Pᵀ * ωC i * P = μ i • ωC (π i)) (i j : Fin 5) (hij : i ≠ j) :
    ∃ l : ℂ, l ≠ 0 ∧ P *ᵥ yC (π i) (π j) = l • yC i j := by
  have hπ : π i ≠ π j := fun e => hij (π.injective e)
  have hy := ωC_yC (π i) (π j) hπ
  have h1 := kernel_transport hP (hf i) hy.1
  have h2 := kernel_transport hP (hf j) hy.2
  have hl := ker_line i j hij _ h1 h2
  refine ⟨_, fun h0 => ?_, hl⟩
  rw [h0, zero_smul] at hl
  apply yC_ne (π i) (π j) hπ
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  rw [← inv_mulVec_cancel hPu (yC (π i) (π j)), hl, mulVec_zero]

/-! ### The points where the lines meet -/

theorem Om_evV (s : Fin 6 → K5) (a b : Fin 5) : Om (fun t => ev (s t)) a b = ev (OmK s a b) := by
  simp only [Om_apply, OmK, ev_sum, ev_zsmul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Om_sC (i j m k l : Fin 5) (h1 : i ≠ j) (h2 : i ≠ m) (h3 : i ≠ k) (h4 : i ≠ l)
    (h5 : j ≠ m) (h6 : j ≠ k) (h7 : j ≠ l) (h8 : m ≠ k) (h9 : m ≠ l) (h10 : k ≠ l) :
    Om (sC i j m) = wedgeC (yC i j) (yC k l) := by
  ext a b
  have := congrArg (fun W => ev (W a b)) (sK_wedge i j m k l h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
  rw [ev_wedgeK] at this
  show Om (fun t => ev (sK i j m t)) a b = _
  rw [Om_evV, this]
  rfl

theorem Om_sub (x y : Fin 6 → ℂ) : Om (x - y) = Om x - Om y := by
  simp [Om, sub_smul, Finset.sum_sub_distrib]

theorem wedgeC_smul (a b : ℂ) (u v : Fin 5 → ℂ) : wedgeC (a • u) (b • v) = (a * b) • wedgeC u v := by
  ext c d
  simp [wedgeC]
  ring

theorem exists_compl : ∀ i j m : Fin 5, i ≠ j → i ≠ m → j ≠ m →
    ∃ k l : Fin 5, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ m ≠ k ∧ m ≠ l ∧ k ≠ l := by decide

/-- **`A s_{π i π j π m}` is a nonzero multiple of `s_ijm`.** -/
theorem A_s {A : Matrix (Fin 6) (Fin 6) ℂ} (C : Cong A) {π : Equiv.Perm (Fin 5)}
    {μ : Fin 5 → ℂ} (hf : ∀ i, C.Pᵀ * ωC i * C.P = μ i • ωC (π i)) (i j m : Fin 5)
    (h1 : i ≠ j) (h2 : i ≠ m) (h5 : j ≠ m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ A *ᵥ sC (π i) (π j) (π m) = κ • sC i j m := by
  obtain ⟨k, l, h3, h4, h6, h7, h8, h9, h10⟩ := exists_compl i j m h1 h2 h5
  have pi (a b : Fin 5) (h : a ≠ b) : π a ≠ π b := fun e => h (π.injective e)
  obtain ⟨l1, hl1, e1⟩ := P_y C.hP hf i j h1
  obtain ⟨l2, hl2, e2⟩ := P_y C.hP hf k l h10
  refine ⟨C.c * (l1 * l2), mul_ne_zero C.hc (mul_ne_zero hl1 hl2), ?_⟩
  have hO : Om (A *ᵥ sC (π i) (π j) (π m)) = Om ((C.c * (l1 * l2)) • sC i j m) := by
    rw [C.hO, Om_sC _ _ _ _ _ (pi _ _ h1) (pi _ _ h2) (pi _ _ h3) (pi _ _ h4) (pi _ _ h5)
      (pi _ _ h6) (pi _ _ h7) (pi _ _ h8) (pi _ _ h9) (pi _ _ h10), wedge_cong, e1, e2,
      wedgeC_smul, Om_smul, Om_sC i j m k l h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, smul_smul]
  have := Om_inj (show Om (A *ᵥ sC (π i) (π j) (π m) - (C.c * (l1 * l2)) • sC i j m) = 0 by
    rw [Om_sub, hO, sub_self])
  exact sub_eq_zero.mp this

end Paper60.OpusBases.T1R9
