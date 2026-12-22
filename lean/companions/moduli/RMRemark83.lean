import Paper60.NearHurwitzWork.Row39Full

/-! # Remark 8.3 (`rem:hurwitz`) at `N = 128`: exact centralizer orders

Manuscript `main.tex` (git `fd7834f`), Remark 8.3, last paragraph:

> Finally, for $N=128$ and $\Delta=\langle\pm1,25\rangle$ we have $g=17$ and $m=256$, and only $n=768$
> remains, with $\{a,b,c\}=\{2,3,8\}$. Let $G$ be the group of modular automorphisms of $X$, and let
> $t,y\in G$ be induced by $\begin{pmatrix}1&1/8\\0&1\end{pmatrix}$ and
> $\frac{1}{\sqrt{128}}\begin{pmatrix}0&-1\\128&16\end{pmatrix}$, respectively. Then $t$ has order $8$
> and fixes $\infty$, and $y$ has order $4$ and fixes the image of $(-1+i)/16$. [...] We compute that
> the centralizers of $t^4$ and $y^2$ in $G$ have orders $128$ and $32$, respectively.

The existing proof (`NearHurwitzWork.Row39Full`) only uses `|C_G(t⁴)| ≥ 65` and `[G : C_G(y²)] ≥ 5`.
Here the two orders are proved exactly:

* `|C_G(t⁴)| = 128`: at least `128` by the `65` commuting elements `fz` and Lagrange; at most `128`
  because `y` does not commute with `t⁴` (`(y t⁴)⁻¹ t⁴ y` has the entry `9/2`).
* `|C_G(y²)| = 32`: at most `32` by the `5` distinct conjugates `gc`; at least `32` by `17` distinct
  elements commuting with `y²`: `tⁱuʲ` and `tⁱuʲ y` for
  `(i, j) ∈ {(0,0),(0,4),(3,3),(3,7),(4,0),(4,4),(7,3),(7,7)}` (`u = y t y⁻¹ = (1 0; -16 1)`), and the
  diamond `δ = (43 1; 128 3)`. Classes with rational matrices differ from rational classes times `y`
  since `√128 ∉ ℚ`.

`G` is `Analytic.modularAutSubgroup H` (`H = Γ_Δ(128)`); the centralizers are taken in `G` itself.
Since all `256` automorphisms are modular, the same orders hold in `Aut(X_Δ(128))`.
-/

set_option autoImplicit false

namespace Paper60.RMRemark83

open Matrix Matrix.SpecialLinearGroup NormalizerLean
open Paper60 Paper60.NearHurwitzWork Paper60.NearHurwitzWork.L128
open scoped MatrixGroups UpperHalfPlane

noncomputable section

/-! ### Two counting lemmas for groups of order `256` -/

theorem ge_of_dvd_256 {d : ℕ} (hd : d ∣ 256) (k : ℕ) (hk : k ∈ ({1, 2, 4, 8, 16, 32, 64, 128} : Finset ℕ))
    (hlt : k < d) : 2 * k ≤ d := by
  have hm : d ∈ Nat.divisors 256 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have key : ∀ d ∈ Nat.divisors 256, ∀ k ∈ ({1, 2, 4, 8, 16, 32, 64, 128} : Finset ℕ),
      k < d → 2 * k ≤ d := by decide +kernel
  exact key d hm k hk hlt

/-- In a group of order `256`, an element commuting with at least `65` elements and not with all
has a centralizer of order exactly `128`. -/
theorem card_centralizer_eq_128 {K : Type*} [Group K] [Finite K] (hK : Nat.card K = 256) (z : K)
    {ι : Type} [Finite ι] (hι : 65 ≤ Nat.card ι) (f : ι → K) (hf : Function.Injective f)
    (hfz : ∀ i, f i * z = z * f i) (w : K) (hw : w * z ≠ z * w) :
    Nat.card (Subgroup.centralizer ({z} : Set K)) = 128 := by
  set C := Subgroup.centralizer ({z} : Set K)
  have hdvd : Nat.card C ∣ 256 := hK ▸ Subgroup.card_subgroup_dvd_card C
  have h1 : Nat.card ι ≤ Nat.card C := by
    refine Nat.card_le_card_of_injective
      (fun i ↦ (⟨f i, ?_⟩ : C)) (fun i j hij ↦ hf (congrArg Subtype.val hij))
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff.mp hh]
    exact (hfz i).symm
  have hge : 128 ≤ Nat.card C := ge_of_dvd_256 hdvd 64 (by decide) (by omega)
  have hne : Nat.card C ≠ 256 := by
    intro h256
    have htop : C = ⊤ := Subgroup.eq_top_of_card_eq C (h256.trans hK.symm)
    have hwC : w ∈ C := htop ▸ Subgroup.mem_top w
    exact hw ((Subgroup.mem_centralizer_iff.mp hwC) z rfl).symm
  have hle : Nat.card C ≤ 256 := Nat.le_of_dvd (by norm_num) hdvd
  by_contra hc
  have : 128 < Nat.card C := by omega
  have := ge_of_dvd_256 hdvd 128 (by decide) this
  omega

/-- In a group of order `256`, an element commuting with at least `17` elements and having at least
`5` distinct conjugates has a centralizer of order exactly `32`. -/
theorem card_centralizer_eq_32 {K : Type*} [Group K] [Finite K] (hK : Nat.card K = 256) (c : K)
    {ι : Type} [Finite ι] (hι : 17 ≤ Nat.card ι) (f : ι → K) (hf : Function.Injective f)
    (hfc : ∀ i, f i * c = c * f i)
    {κ : Type} [Finite κ] (hκ : 5 ≤ Nat.card κ) (g : κ → K)
    (hg : Function.Injective fun i => g i * c * (g i)⁻¹) :
    Nat.card (Subgroup.centralizer ({c} : Set K)) = 32 := by
  set C := Subgroup.centralizer ({c} : Set K)
  have hdvd : Nat.card C ∣ 256 := hK ▸ Subgroup.card_subgroup_dvd_card C
  have h1 : Nat.card ι ≤ Nat.card C := by
    refine Nat.card_le_card_of_injective
      (fun i ↦ (⟨f i, ?_⟩ : C)) (fun i j hij ↦ hf (congrArg Subtype.val hij))
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff.mp hh]
    exact (hfc i).symm
  have hge : 32 ≤ Nat.card C := ge_of_dvd_256 hdvd 16 (by decide) (by omega)
  have hCi : Nat.card C * C.index = 256 := by rw [Subgroup.card_mul_index, hK]
  have h7 : Nat.card κ ≤ Nat.card (K ⧸ C) := by
    refine Nat.card_le_card_of_injective (fun i ↦ (QuotientGroup.mk (g i) : K ⧸ C)) ?_
    intro i j hij
    apply hg
    have hmem := QuotientGroup.eq.mp hij
    have hcen := (Subgroup.mem_centralizer_iff.mp hmem) c rfl
    change c * ((g i)⁻¹ * g j) = (g i)⁻¹ * g j * c at hcen
    change g i * c * (g i)⁻¹ = g j * c * (g j)⁻¹
    calc g i * c * (g i)⁻¹ = g i * (c * ((g i)⁻¹ * g j)) * (g j)⁻¹ := by group
      _ = g i * ((g i)⁻¹ * g j * c) * (g j)⁻¹ := by rw [hcen]
      _ = g j * c * (g j)⁻¹ := by group
  have hidx : 5 ≤ C.index := by
    rw [Subgroup.index]
    omega
  have hidvd : C.index ∣ 256 := ⟨Nat.card C, by rw [← hCi, mul_comm]⟩
  have hi8 : 8 ≤ C.index := ge_of_dvd_256 hidvd 4 (by decide) (by omega)
  by_contra hc
  have h64 : 64 ≤ Nat.card C := ge_of_dvd_256 hdvd 32 (by decide) (by omega)
  have : 64 * 8 ≤ Nat.card C * C.index := Nat.mul_le_mul h64 hi8
  omega

/-! ### Matrices with rational entries -/

/-- A real matrix of determinant one with rational entries. -/
def IsRatM (g : SL(2, ℝ)) : Prop := ∀ i j, ∃ q : ℚ, (g : Matrix (Fin 2) (Fin 2) ℝ) i j = q

theorem isRatM_mul {g h : SL(2, ℝ)} (hg : IsRatM g) (hh : IsRatM h) : IsRatM (g * h) := by
  intro i j
  obtain ⟨a, ha⟩ := hg i 0
  obtain ⟨b, hb⟩ := hg i 1
  obtain ⟨c, hc⟩ := hh 0 j
  obtain ⟨d, hd⟩ := hh 1 j
  refine ⟨a * c + b * d, ?_⟩
  rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd]
  push_cast
  ring

theorem isRatM_inv {g : SL(2, ℝ)} (hg : IsRatM g) : IsRatM g⁻¹ := by
  intro i j
  rw [coe_inv, adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · obtain ⟨q, hq⟩ := hg 1 1
    exact ⟨q, by simpa using hq⟩
  · obtain ⟨q, hq⟩ := hg 0 1
    exact ⟨-q, by simp [hq]⟩
  · obtain ⟨q, hq⟩ := hg 1 0
    exact ⟨-q, by simp [hq]⟩
  · obtain ⟨q, hq⟩ := hg 0 0
    exact ⟨q, by simpa using hq⟩

theorem isRatM_of_mem_K0 {g : SL(2, ℝ)} (hg : g ∈ K0) : IsRatM g := by
  intro i j
  obtain ⟨n, hn⟩ := int_entry hg i j
  exact ⟨n, by rw [hn]; push_cast; rfl⟩

theorem isRatM_of {g : SL(2, ℝ)} (a b c d : ℚ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d]) : IsRatM g := by
  intro i j
  rw [h]
  fin_cases i <;> fin_cases j
  · exact ⟨a, by simp⟩
  · exact ⟨b, by simp⟩
  · exact ⟨c, by simp⟩
  · exact ⟨d, by simp⟩

theorem irrational_s128 : Irrational s128 := by
  unfold s128
  rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have : r ≤ 12 := by nlinarith
  interval_cases r <;> omega

theorem not_isRatM_Yr : ¬ IsRatM Yr := by
  intro h
  obtain ⟨q, hq⟩ := h 1 1
  have e : (Yr : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = s128⁻¹ * 16 := by
    rw [coe_Yr]
    simp
  rw [e] at hq
  have hs := s128_ne_zero
  have hq0 : (q : ℝ) ≠ 0 := by
    rw [← hq]
    exact mul_ne_zero (inv_ne_zero hs) (by norm_num)
  apply irrational_s128.ne_rat (16 / q)
  push_cast
  rw [← hq]
  field_simp

/-- A class with rational matrix is never a rational class times `y`. -/
theorem psi_ne_mul_yN {a b : NK} (ha : IsRatM a) (hb : IsRatM b) : psi a ≠ psi (b * yN) := by
  intro h
  have hk := (psi_eq_iff a (b * yN)).mp h
  have hk' := isRatM_of_mem_K0 hk
  have hY : (Yr : SL(2, ℝ)) =
      ((b : SL(2, ℝ)))⁻¹ * (a : SL(2, ℝ)) * (((a : SL(2, ℝ)))⁻¹ * ((b * yN : NK) : SL(2, ℝ))) := by
    rw [Subgroup.coe_mul]
    change Yr = _ * _ * (_ * (_ * Yr))
    group
  exact not_isRatM_Yr (hY ▸ isRatM_mul (isRatM_mul (isRatM_inv hb) ha) hk')

/-! ### The diamond `δ = (43 1; 128 3)` -/

/-- The diamond matrix `δ = (43 1; 128 3)`, lower-right entry `3 ∉ Δ`. -/
def δr : SL(2, ℝ) :=
  ⟨!![43, 1; 128, 3], by rw [det_fin_two_of]; norm_num⟩

theorem coe_δr : (δr : Matrix (Fin 2) (Fin 2) ℝ) = !![43, 1; 128, 3] := rfl

theorem coe_δr_inv : ((δr⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![3, -1; -128, 43] := by
  rw [coe_inv, coe_δr, adjugate_fin_two_of]

/-- Conjugation by `δ^{±1}` preserves `Γ_Δ(128)`. -/
theorem δr_conj_mem {γ : SL(2, ℝ)} (hγ : γ ∈ K0) :
    δr * γ * δr⁻¹ ∈ K0 ∧ δr⁻¹ * γ * δr ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨c₀, hc₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp h0
  constructor
  · refine mem_K0_of _ (129 * h 0 0 - 5504 * h 0 1 + 384 * c₀ - 128 * h 1 1)
      (-43 * h 0 0 + 1849 * h 0 1 - 128 * c₀ + 43 * h 1 1)
      (128 * (3 * h 0 0 - 128 * h 0 1 + 9 * c₀ - 3 * h 1 1))
      (h 1 1 - 128 * (h 0 0 - 43 * h 0 1 + 3 * c₀ - h 1 1)) ?_ ?_ ?_ ?_
    · rw [hc₀] at hdetZ
      linear_combination hdetZ
    · rw [coe_mul, coe_mul, coe_δr, coe_δr_inv, coe_map, hc₀, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · push_cast
      rw [show (128 : ZMod 128) = 0 by decide]
      ring
    · push_cast
      rw [show (128 : ZMod 128) = 0 by decide, zero_mul, sub_zero]
      exact h1
  · refine mem_K0_of _ (129 * h 0 0 + 384 * h 0 1 - 5504 * c₀ - 128 * h 1 1)
      (3 * h 0 0 + 9 * h 0 1 - 128 * c₀ - 3 * h 1 1)
      (-128 * (43 * h 0 0 + 128 * h 0 1 - 1849 * c₀ - 43 * h 1 1))
      (h 1 1 - 128 * (h 0 0 + 3 * h 0 1 - 43 * c₀ - h 1 1)) ?_ ?_ ?_ ?_
    · rw [hc₀] at hdetZ
      linear_combination hdetZ
    · rw [coe_mul, coe_mul, coe_δr, coe_δr_inv, coe_map, hc₀, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · push_cast
      rw [show (128 : ZMod 128) = 0 by decide]
      ring
    · push_cast
      rw [show (128 : ZMod 128) = 0 by decide, zero_mul, sub_zero]
      exact h1

theorem δr_mem_normalizer : δr ∈ NK := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (δr_conj_mem hh).1, fun hh ↦ ?_⟩
  have := (δr_conj_mem hh).2
  simpa [mul_assoc] using this

/-- `δ` as an element of the normalizer. -/
def δN : NK := ⟨δr, δr_mem_normalizer⟩

/-- The modular automorphism induced by `δ` (a diamond operator). -/
def δAut : Analytic.Aut H := psi δN

theorem coe_δN : ((δN : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![43, 1; 128, 3] := rfl

/-! ### Rationality of `t`, `u`, `δ` -/

theorem isRatM_tu (i j : ℕ) : IsRatM ((tN ^ i * uN ^ j : NK) : SL(2, ℝ)) := by
  refine isRatM_of (1 - 2 * i * j) (i / 8) (-16 * j) 1 ?_
  rw [coe_tu]
  push_cast
  ring_nf

theorem isRatM_δN : IsRatM (δN : SL(2, ℝ)) :=
  isRatM_of 43 1 128 3 (by rw [coe_δN]; push_cast; rfl)

/-! ### `t⁴` and `y` do not commute -/

theorem coe_yN_tN4 : (((yN * tN ^ 4 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![0, -s128⁻¹; 128 * s128⁻¹, 80 * s128⁻¹] := by
  rw [Subgroup.coe_mul, coe_mul]
  change (Yr : Matrix (Fin 2) (Fin 2) ℝ) * _ = _
  rw [coe_Yr, coe_tN_pow, Matrix.smul_mul, mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem coe_tN4_yN : (((tN ^ 4 * yN : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![64 * s128⁻¹, 7 * s128⁻¹; 128 * s128⁻¹, 16 * s128⁻¹] := by
  rw [Subgroup.coe_mul, coe_mul]
  change _ * (Yr : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [coe_Yr, coe_tN_pow, Matrix.mul_smul, mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- **`y` does not commute with `t⁴`.** -/
theorem yAut_not_comm_t4 : yAut * tAut ^ 4 ≠ tAut ^ 4 * yAut := by
  intro h
  change psi yN * psi tN ^ 4 = psi tN ^ 4 * psi yN at h
  rw [← map_pow, ← map_mul, ← map_mul] at h
  obtain ⟨n01, -, -, h01, -, -, -, -⟩ := entries_of_psi_eq h coe_yN_tN4 coe_tN4_yN
  have hs : s128⁻¹ * s128⁻¹ = 1 / 128 := by
    rw [← mul_inv, s128_mul_self, one_div]
  have e : ((2 * n01 : ℤ) : ℝ) = ((9 : ℤ) : ℝ) := by
    push_cast
    rw [h01]
    linear_combination (1152 : ℝ) * hs
  have e' : 2 * n01 = 9 := by exact_mod_cast e
  omega

/-! ### Elements commuting with `y²` -/

theorem coe_comm_mem {X : NK} {a00 a01 a10 a11 b00 b01 b10 b11 : ℝ}
    (hA : (((X * yN ^ 2 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![a00, a01; a10, a11])
    (hB : (((yN ^ 2 * X : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![b00, b01; b10, b11])
    (n00 n01 n10 n11 : ℤ) (hdet : n00 * n11 - n01 * n10 = 1)
    (h00 : (n00 : ℝ) = a11 * b00 - a01 * b10) (h01 : (n01 : ℝ) = a11 * b01 - a01 * b11)
    (h10 : (n10 : ℝ) = -a10 * b00 + a00 * b10) (h11 : (n11 : ℝ) = -a10 * b01 + a00 * b11)
    (hc : ((n10 : ℤ) : ZMod 128) = 0) (hd : ((n11 : ℤ) : ZMod 128) ∈ S128) :
    Commute (psi X) (yAut ^ 2) := by
  change psi X * psi yN ^ 2 = psi yN ^ 2 * psi X
  rw [← map_pow, ← map_mul, ← map_mul, psi_eq_iff]
  refine mem_K0_of _ n00 n01 n10 n11 hdet ?_ hc hd
  rw [coe_inv_mul_of hA hB, h00, h01, h10, h11]

theorem t4_comm_y2 : Commute (tAut ^ 4) (yAut ^ 2) := by
  have hA : (((tN ^ 4 * yN ^ 2 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![7, 3 / 8; 16, 1] := by
    rw [Subgroup.coe_mul, coe_mul, coe_tN_pow, coe_yN_sq, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have hB : (((yN ^ 2 * tN ^ 4 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-1, -5 / 8; 16, 9] := by
    rw [Subgroup.coe_mul, coe_mul, coe_tN_pow, coe_yN_sq, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have := coe_comm_mem hA hB (-7) (-4) 128 73 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rwa [map_pow, psi_tN] at this

theorem u4_comm_y2 : Commute (uAut ^ 4) (yAut ^ 2) := by
  have hA : (((uN ^ 4 * yN ^ 2 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-1, -1 / 8; 80, 9] := by
    rw [Subgroup.coe_mul, coe_mul, coe_uN_pow, coe_yN_sq, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have hB : (((yN ^ 2 * uN ^ 4 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![7, -1 / 8; -48, 1] := by
    rw [Subgroup.coe_mul, coe_mul, coe_uN_pow, coe_yN_sq, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have := coe_comm_mem hA hB 57 (-1) (-512) 9 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rwa [map_pow] at this

theorem t3u3_comm_y2 : Commute (tAut ^ 3 * uAut ^ 3) (yAut ^ 2) := by
  have hA : (((tN ^ 3 * uN ^ 3 * yN ^ 2 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![23, 5 / 2; 64, 7] := by
    rw [Subgroup.coe_mul, coe_mul, coe_tu, coe_yN_sq, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have hB : (((yN ^ 2 * (tN ^ 3 * uN ^ 3) : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![23, -1 / 2; -320, 7] := by
    rw [Subgroup.coe_mul, coe_mul, coe_tu, coe_yN_sq, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have := coe_comm_mem hA hB 961 (-21) (-8832) 193 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rwa [map_mul, map_pow, map_pow, psi_tN] at this

theorem δ_comm_y2 : Commute δAut (yAut ^ 2) := by
  have hA : (((δN * yN ^ 2 : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-27, -35 / 8; -80, -13] := by
    rw [Subgroup.coe_mul, coe_mul, coe_δN, coe_yN_sq, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have hB : (((yN ^ 2 * δN : NK) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-59, -11 / 8; 816, 19] := by
    rw [Subgroup.coe_mul, coe_mul, coe_δN, coe_yN_sq, mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  exact coe_comm_mem hA hB 4337 101 (-26752) (-623) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

/-- The exponents `(i, j)` with `tⁱuʲ` commuting with `y²`. -/
def P : Fin 8 → Fin 8 × Fin 8 := ![(0, 0), (0, 4), (3, 3), (3, 7), (4, 0), (4, 4), (7, 3), (7, 7)]

theorem P_injective : Function.Injective P := by decide

theorem psi_tu (i j : ℕ) : psi (tN ^ i * uN ^ j) = tAut ^ i * uAut ^ j := by
  rw [map_mul, map_pow, map_pow, psi_tN]
  rfl

theorem tu_comm_y2 (k : Fin 8) :
    Commute (tAut ^ ((P k).1 : ℕ) * uAut ^ ((P k).2 : ℕ)) (yAut ^ 2) := by
  have hT := t4_comm_y2
  have hU := u4_comm_y2
  have hTU := t3u3_comm_y2
  fin_cases k
  · show Commute (tAut ^ 0 * uAut ^ 0) _
    rw [pow_zero, pow_zero, one_mul]
    exact Commute.one_left _
  · show Commute (tAut ^ 0 * uAut ^ 4) _
    rw [pow_zero, one_mul]
    exact hU
  · exact hTU
  · show Commute (tAut ^ 3 * uAut ^ 7) _
    have e : tAut ^ 3 * uAut ^ 7 = tAut ^ 3 * uAut ^ 3 * uAut ^ 4 := by group
    rw [e]
    exact hTU.mul_left hU
  · show Commute (tAut ^ 4 * uAut ^ 0) _
    rw [pow_zero, mul_one]
    exact hT
  · exact hT.mul_left hU
  · show Commute (tAut ^ 7 * uAut ^ 3) _
    have e : tAut ^ 7 * uAut ^ 3 = tAut ^ 4 * (tAut ^ 3 * uAut ^ 3) := by group
    rw [e]
    exact hT.mul_left hTU
  · show Commute (tAut ^ 7 * uAut ^ 7) _
    have e : tAut ^ 7 * uAut ^ 7 = tAut ^ 4 * (tAut ^ 3 * uAut ^ 3) * uAut ^ 4 := by group
    rw [e]
    exact (hT.mul_left hTU).mul_left hU

/-- The `17` elements of the normalizer. -/
def cyN : Option (Fin 8 × Bool) → NK
  | none => δN
  | some (k, false) => tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ)
  | some (k, true) => tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ) * yN

/-- `17` modular automorphisms commuting with `y²`. -/
def cy (x : Option (Fin 8 × Bool)) : Analytic.Aut H := psi (cyN x)

theorem cy_isModular (x : Option (Fin 8 × Bool)) : Analytic.IsModular (cy x) := psi_isModular _

theorem cy_comm (x : Option (Fin 8 × Bool)) : cy x * yAut ^ 2 = yAut ^ 2 * cy x := by
  rcases x with _ | ⟨k, _ | _⟩
  · exact δ_comm_y2.eq
  · show psi (tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ)) * yAut ^ 2 =
      yAut ^ 2 * psi (tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ))
    rw [psi_tu]
    exact (tu_comm_y2 k).eq
  · show psi (tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ) * yN) * yAut ^ 2 =
      yAut ^ 2 * psi (tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ) * yN)
    rw [map_mul, psi_tu]
    change _ * yAut * _ = _ * (_ * yAut)
    exact ((tu_comm_y2 k).mul_left (Commute.self_pow yAut 2)).eq

theorem δ_ne_tu (i j : Fin 8) : psi δN ≠ psi (tN ^ (i : ℕ) * uN ^ (j : ℕ)) := by
  intro h
  obtain ⟨n01, -, n11, h01, -, h11, -, hS⟩ := entries_of_psi_eq h coe_δN (coe_tu i j)
  have hi := i.isLt
  have e01 : 8 * n01 = 3 * (i : ℤ) - 8 := by
    have : ((8 * n01 : ℤ) : ℝ) = ((3 * (i : ℤ) - 8 : ℤ) : ℝ) := by
      push_cast
      rw [h01]
      ring
    exact_mod_cast this
  have hi0 : (i : ℕ) = 0 := by omega
  rw [hi0] at h11
  have e11 : n11 = 43 := by
    have : ((n11 : ℤ) : ℝ) = ((43 : ℤ) : ℝ) := by
      push_cast
      rw [h11]
      norm_num
    exact_mod_cast this
  rw [e11] at hS
  revert hS
  decide +kernel

theorem tu_inj {k k' : Fin 8}
    (h : psi (tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ)) =
      psi (tN ^ ((P k').1 : ℕ) * uN ^ ((P k').2 : ℕ))) : k = k' := by
  have := fz_injective (a₁ := some (P k)) (a₂ := some (P k')) h
  exact P_injective (Option.some_injective _ this)

theorem cy_injective : Function.Injective cy := by
  rintro (_ | ⟨k, _ | _⟩) (_ | ⟨k', _ | _⟩) h <;> simp only [cy, cyN] at h
  · rfl
  · exact absurd h (δ_ne_tu _ _)
  · exact absurd h (psi_ne_mul_yN isRatM_δN (isRatM_tu _ _))
  · exact absurd h.symm (δ_ne_tu _ _)
  · rw [tu_inj h]
  · exact absurd h (psi_ne_mul_yN (isRatM_tu _ _) (isRatM_tu _ _))
  · exact absurd h.symm (psi_ne_mul_yN isRatM_δN (isRatM_tu _ _))
  · exact absurd h.symm (psi_ne_mul_yN (isRatM_tu _ _) (isRatM_tu _ _))
  · have h' : psi (tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ)) =
        psi (tN ^ ((P k').1 : ℕ) * uN ^ ((P k').2 : ℕ)) := by
      have e := congrArg (fun z ↦ z * (psi yN)⁻¹) h
      simp only [map_mul (f := L128.psi) (tN ^ ((P k).1 : ℕ) * uN ^ ((P k).2 : ℕ)) yN,
        map_mul (f := L128.psi) (tN ^ ((P k').1 : ℕ) * uN ^ ((P k').2 : ℕ)) yN,
        mul_inv_cancel_right] at e
      exact e
    obtain rfl := tu_inj h'
    rfl

theorem card_cy_index : Nat.card (Option (Fin 8 × Bool)) = 17 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]

/-! ### The centralizer orders -/

/-- The group `G` of modular automorphisms of `X_Δ(128)`. -/
abbrev G : Subgroup (Analytic.Aut H) := Analytic.modularAutSubgroup H

theorem card_G : Nat.card G = 256 := modular_card

theorem tAut_mem : tAut ∈ G := tAut_isModular
theorem yAut_mem : yAut ∈ G := yAut_isModular
theorem t4_mem : tAut ^ 4 ∈ G := G.pow_mem tAut_mem 4
theorem y2_mem : yAut ^ 2 ∈ G := G.pow_mem yAut_mem 2

/-- **Remark 8.3 at `N = 128`: the centralizer of `t⁴` in `G` has order `128`.** -/
theorem card_centralizer_t4 :
    Nat.card (Subgroup.centralizer ({⟨tAut ^ 4, t4_mem⟩} : Set G)) = 128 := by
  refine card_centralizer_eq_128 card_G _ (le_of_eq card_fz_index.symm)
    (fun x ↦ (⟨fz x, fz_isModular x⟩ : G))
    (fun x y hxy ↦ fz_injective (congrArg Subtype.val hxy))
    (fun x ↦ Subtype.ext (fz_comm x)) ⟨yAut, yAut_mem⟩ ?_
  intro h
  exact yAut_not_comm_t4 (congrArg Subtype.val h)

/-- **Remark 8.3 at `N = 128`: the centralizer of `y²` in `G` has order `32`.** -/
theorem card_centralizer_y2 :
    Nat.card (Subgroup.centralizer ({⟨yAut ^ 2, y2_mem⟩} : Set G)) = 32 := by
  refine card_centralizer_eq_32 card_G _ (le_of_eq card_cy_index.symm)
    (fun x ↦ (⟨cy x, cy_isModular x⟩ : G))
    (fun x y hxy ↦ cy_injective (congrArg Subtype.val hxy))
    (fun x ↦ Subtype.ext (cy_comm x)) (le_of_eq card_gc_index.symm)
    (fun x ↦ (⟨gc x, gc_isModular x⟩ : G)) ?_
  intro x y hxy
  apply gc_conj_injective
  exact congrArg Subtype.val hxy

/-- The same orders for the centralizers in the full automorphism group (all `256` automorphisms
are modular, `Row39Full.card_aut`). -/
theorem card_centralizer_t4_aut :
    Nat.card (Subgroup.centralizer ({tAut ^ 4} : Set (Analytic.Aut H))) = 128 :=
  card_centralizer_eq_128 card_aut _ (le_of_eq card_fz_index.symm) fz fz_injective fz_comm yAut
    yAut_not_comm_t4

theorem card_centralizer_y2_aut :
    Nat.card (Subgroup.centralizer ({yAut ^ 2} : Set (Analytic.Aut H))) = 32 :=
  card_centralizer_eq_32 card_aut _ (le_of_eq card_cy_index.symm) cy cy_injective cy_comm
    (le_of_eq card_gc_index.symm) gc gc_conj_injective

/-- **Remark 8.3 (`rem:hurwitz`), the paragraph on `N = 128`, `Δ = ⟨±1, 25⟩`.**

* `g = 17`, `m = #G = 256`, and `n = #Aut ∈ {256, 768}` (only `768` remains beyond `m`), and for
  `n = 768` every ramification index `> 1` of `X → X/Aut` is `2`, `3` or `8`;
* `t`, induced by `(1 1/8; 0 1)`, is modular, has order `8` and fixes `∞`;
* `y`, induced by `(1/√128)(0 -1; 128 16)`, is modular, has order `4` and fixes the image of
  `(-1 + i)/16`;
* the centralizers of `t⁴` and `y²` in `G` have orders `128` and `32`;
* `n = m = 256`. -/
theorem remark83_level128 :
    Analytic.genus H = 17 ∧ Nat.card G = 256 ∧
      (Nat.card (Analytic.Aut H) = 256 ∨ Nat.card (Analytic.Aut H) = 768) ∧
      (Nat.card (Analytic.Aut H) = 768 → ∀ P : TauCeti.Place ℂ K128,
        1 < TauCeti.Place.ramificationIdx
          (IntermediateField.fixedField (⊤ : Subgroup (K128 ≃ₐ[ℂ] K128))) P →
        TauCeti.Place.ramificationIdx
          (IntermediateField.fixedField (⊤ : Subgroup (K128 ≃ₐ[ℂ] K128))) P ∈ ([2, 3, 8] : List ℕ)) ∧
      ((S 8 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1 / 8; 0, 1] ∧
      tAut = psi tN ∧ tAut ∈ G ∧ orderOf tAut = 8 ∧ tAut x0 = x0 ∧
      (Yr : Matrix (Fin 2) (Fin 2) ℝ) = (Real.sqrt 128)⁻¹ • !![0, -1; 128, 16] ∧
      yAut = psi yN ∧ yAut ∈ G ∧ orderOf yAut = 4 ∧
      (τ0 : ℂ) = (-1 + Complex.I) / 16 ∧ yAut x1 = x1 ∧
      Nat.card (Subgroup.centralizer ({⟨tAut ^ 4, t4_mem⟩} : Set G)) = 128 ∧
      Nat.card (Subgroup.centralizer ({⟨yAut ^ 2, y2_mem⟩} : Set G)) = 32 ∧
      Nat.card (Analytic.Aut H) = 256 := by
  refine ⟨genus_H, card_G, card_aut_cases, ramificationIdx_of_768, ?_, rfl, tAut_mem, orderOf_tAut, tAut_x0, coe_Yr, rfl,
    yAut_mem, orderOf_yAut, ?_, yAut_x1, card_centralizer_t4, card_centralizer_y2, card_aut⟩
  · rw [coe_S]
    norm_num
  · rw [coe_τ0]
    push_cast
    ring

end

end Paper60.RMRemark83

#print axioms Paper60.RMRemark83.card_centralizer_t4
#print axioms Paper60.RMRemark83.card_centralizer_y2
#print axioms Paper60.RMRemark83.card_centralizer_t4_aut
#print axioms Paper60.RMRemark83.card_centralizer_y2_aut
#print axioms Paper60.RMRemark83.remark83_level128
