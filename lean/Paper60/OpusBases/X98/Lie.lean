import Paper60.OpusBases.X98.Syz
import Paper60.OpusBases.X98.LieData

/-! # The Lie algebra of the del Pezzo surface and the canonical flag

`QSsp` is the span of the nine quadrics `QC 1, …, QC 9` of the singular sextic del Pezzo surface
`S`; every transport preserves it (`congr_mem`, from `X98.Syz`). Its Lie algebra
`L = {D : Dᵀ M + M D ∈ QSsp for M ∈ QSsp}` (`InL`) is five-dimensional with basis `Lm j`
(`X98.LieData`, `InL_complete`), and a transport normalizes it (`conj_InL`). The nilradical
`n = [L, L]` is spanned by `N a = Lm (a + 1)`, so transports normalize `n` (`normalizes`).

The kernels `ker n = ⟨e₀⟩`, `ker n² = ⟨e₀, e₁, e₂⟩` and `ker n³ = ⟨e₀, …, e₄⟩` are therefore
preserved: the matrix of every transport is block upper triangular for the flag `⟨e₀⟩ ⊂ F₃ ⊂ F₅`
(`flag0`, `flag3`, `flag5`). -/

namespace Paper60.OpusBases.X98

open Matrix Finset

/-- The span of the quadrics of the del Pezzo surface. -/
def QSsp : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) :=
  Submodule.span ℂ (Set.range fun l : Fin 9 => QC l.succ)

theorem QC_mem (l : Fin 9) : QC l.succ ∈ QSsp := Submodule.subset_span ⟨l, rfl⟩

/-- The congruence `M ↦ Aᵀ M A` as a linear map. -/
def congrL (A : Matrix (Fin 7) (Fin 7) ℂ) : Matrix (Fin 7) (Fin 7) ℂ →ₗ[ℂ] Matrix (Fin 7) (Fin 7) ℂ where
  toFun M := Aᵀ * M * A
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp

theorem span_le_of_gen {f : Matrix (Fin 7) (Fin 7) ℂ →ₗ[ℂ] Matrix (Fin 7) (Fin 7) ℂ}
    (h : ∀ l : Fin 9, f (QC l.succ) ∈ QSsp) {M : Matrix (Fin 7) (Fin 7) ℂ} (hM : M ∈ QSsp) :
    f M ∈ QSsp := by
  have : QSsp ≤ QSsp.comap f := by
    rw [QSsp, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact h l
  exact this hM

/-- **A transport preserves the quadrics of `S`.** -/
theorem congr_mem {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) {M : Matrix (Fin 7) (Fin 7) ℂ}
    (hM : M ∈ QSsp) : Aᵀ * M * A ∈ QSsp := by
  refine span_le_of_gen (f := congrL A) (fun l => ?_) hM
  change Aᵀ * QC l.succ * A ∈ QSsp
  have hT' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hT
  rw [hT' l.succ, Fin.sum_univ_succ, preserves_S hA hT l, zero_smul, zero_add]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (QC_mem m)

/-! ### The Lie algebra -/

/-- `D` lies in the Lie algebra of `S`. -/
def InL (D : Matrix (Fin 7) (Fin 7) ℂ) : Prop := ∀ M ∈ QSsp, Dᵀ * M + M * D ∈ QSsp

/-- The map `M ↦ Dᵀ M + M D`. -/
def lieL (D : Matrix (Fin 7) (Fin 7) ℂ) : Matrix (Fin 7) (Fin 7) ℂ →ₗ[ℂ] Matrix (Fin 7) (Fin 7) ℂ where
  toFun M := Dᵀ * M + M * D
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c M := by simp [smul_add]

theorem InL_of_gen {D : Matrix (Fin 7) (Fin 7) ℂ}
    (h : ∀ l : Fin 9, Dᵀ * QC l.succ + QC l.succ * D ∈ QSsp) : InL D :=
  fun _ hM => span_le_of_gen (f := lieL D) h hM

/-- **Transports normalize the Lie algebra.** -/
theorem conj_InL {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) {D : Matrix (Fin 7) (Fin 7) ℂ}
    (hD : InL D) : InL (A⁻¹ * D * A) := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAi : A⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det A hAu).ne_zero
  have hAt : IsUnit Aᵀ.det := by rw [det_transpose]; exact hAu
  have e1 : Aᵀ * (Aᵀ)⁻¹ = 1 := mul_nonsing_inv _ hAt
  have e2 : A⁻¹ * A = 1 := nonsing_inv_mul _ hAu
  intro M hM
  set M'' := (A⁻¹)ᵀ * M * A⁻¹
  have hM'' : M'' ∈ QSsp := congr_mem hAi (hT.inv hA) hM
  have e1' : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hAu, transpose_one]
  have k1 : Aᵀ * (Dᵀ * M'') * A = (A⁻¹ * D * A)ᵀ * M := by
    simp only [M'', transpose_mul, Matrix.mul_assoc]
    rw [e2, Matrix.mul_one]
  have k2 : Aᵀ * (M'' * D) * A = M * (A⁻¹ * D * A) := by
    simp only [M'', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᵀ (A⁻¹)ᵀ, e1', Matrix.one_mul]
  have key : (A⁻¹ * D * A)ᵀ * M + M * (A⁻¹ * D * A) = Aᵀ * (Dᵀ * M'' + M'' * D) * A := by
    rw [Matrix.mul_add, Matrix.add_mul, k1, k2]
  rw [key]
  exact congr_mem hA hT (hD M'' hM'')

/-! ### The basis of `L` and completeness -/

/-- The integral basis of `L`. -/
def Lm (j : Fin 5) : Matrix (Fin 7) (Fin 7) ℂ := (LZ j).map (Int.cast : ℤ → ℂ)

theorem Lm_apply (j : Fin 5) (a b : Fin 7) : Lm j a b = (LZ j a b : ℂ) := rfl

/-- `Lᵀ S + S L` for the basis, entrywise. -/
def lieZ (j : Fin 5) (l : Fin 9) (a b : Fin 7) : ℤ :=
  ∑ i, LZ j i a * QS9 l i b + ∑ i, QS9 l a i * LZ j i b

def lieRHS (j : Fin 5) (l : Fin 9) (a b : Fin 7) : ℤ := ∑ m, cL j l m * QS9 m a b

theorem lie_check : ∀ (j : Fin 5) (l : Fin 9) (a b : Fin 7), lieZ j l a b = lieRHS j l a b := by
  decide +kernel

theorem Lm_InL (j : Fin 5) : InL (Lm j) := by
  apply InL_of_gen
  intro l
  have e : (Lm j)ᵀ * QC l.succ + QC l.succ * Lm j = ∑ m, (cL j l m : ℂ) • QC m.succ := by
    ext a b
    have h := congrArg (Int.cast : ℤ → ℂ) (lie_check j l a b)
    simp only [lieZ, lieRHS, QS9, Int.cast_add, Int.cast_sum, Int.cast_mul] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Lm_apply, QC_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h]
  rw [e]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (QC_mem m)

/-- The entry equations of `Dᵀ S_l + S_l D = Σ_m c_lm S_m`. -/
def Mc (e : Fin 9 × Fin 7 × Fin 7) (v : (Fin 7 × Fin 7) ⊕ (Fin 9 × Fin 9)) : ℤ :=
  match v with
  | Sum.inl ij => (if ij.2 = e.2.1 then QS9 e.1 ij.1 e.2.2 else 0) +
      (if ij.2 = e.2.2 then QS9 e.1 e.2.1 ij.1 else 0)
  | Sum.inr lm => if lm.1 = e.1 then -QS9 lm.2 e.2.1 e.2.2 else 0

/-- The target of a completeness certificate. -/
def Tc (ij : Fin 7 × Fin 7) (d : ℤ) (cf : Fin 5 → ℤ) (v : (Fin 7 × Fin 7) ⊕ (Fin 9 × Fin 9)) : ℤ :=
  match v with
  | Sum.inl ab => (if ab = ij then d else 0) - ∑ f, if ab = FREE f then cf f else 0
  | Sum.inr _ => 0

theorem comp_check : ∀ t ∈ compCert, ∀ v,
    sdot t.2.1 (fun e => Mc e v) = Tc t.1 t.2.2.1 t.2.2.2 v := by
  decide +kernel

theorem comp_d : ∀ t ∈ compCert, t.2.2.1 ≠ 0 := by decide +kernel

theorem FREE_ne : ∀ t ∈ compCert, ∀ f, FREE f ≠ t.1 := by decide +kernel

theorem FREE_inj : ∀ f g, FREE f = FREE g → f = g := by decide

theorem comp_cover : ∀ i j : Fin 7, (∃ f, FREE f = (i, j)) ∨ ∃ t ∈ compCert, t.1 = (i, j) := by
  decide +kernel

theorem cf_check : ∀ t ∈ compCert, ∀ f, t.2.2.2 f * LD f = t.2.2.1 * LZ f t.1.1 t.1.2 := by
  decide +kernel

theorem LD_ne : ∀ f, LD f ≠ 0 := by decide

theorem LZ_free : ∀ f g, LZ f (FREE g).1 (FREE g).2 = if f = g then LD f else 0 := by
  decide +kernel

/-- **Completeness of the basis of `L`.** -/
theorem InL_complete {D : Matrix (Fin 7) (Fin 7) ℂ} (hD : InL D) :
    D = ∑ f, (D (FREE f).1 (FREE f).2 / LD f) • Lm f := by
  have hc : ∀ l : Fin 9, ∃ c : Fin 9 → ℂ, ∑ m, c m • QC m.succ = Dᵀ * QC l.succ + QC l.succ * D :=
    fun l => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hD _ (QC_mem l))
  choose c hc using hc
  set u : (Fin 7 × Fin 7) ⊕ (Fin 9 × Fin 9) → ℂ := Sum.elim (fun ij => D ij.1 ij.2)
    (fun lm => c lm.1 lm.2)
  have hu : ∀ e, ∑ v, (Mc e v : ℂ) * u v = 0 := by
    rintro ⟨l, a, b⟩
    have h := congrFun (congrFun (hc l) a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, QC_apply] at h
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Mc, u, Sum.elim_inl, Sum.elim_inr, Int.cast_add, Int.cast_ite, Int.cast_zero,
      Int.cast_neg, add_mul, ite_mul, zero_mul, neg_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [QS9]
    have e4 : ∑ x : Fin 9, ∑ y : Fin 9, (if x = l then -((QZ y.succ a b : ℂ) * c x y) else 0) =
        -∑ y, c l y * (QZ y.succ a b : ℂ) := by
      rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
      simp only [ite_true, Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e4, h]
    have e1 : ∑ x, (QZ (Fin.succ l) x b : ℂ) * D x a = ∑ x, D x a * (QZ (Fin.succ l) x b : ℂ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1]
    ring
  have hentry (t) (ht : t ∈ compCert) :
      (t.2.2.1 : ℂ) * D t.1.1 t.1.2 = ∑ f, (t.2.2.2 f : ℂ) * D (FREE f).1 (FREE f).2 := by
    have h := lin_cert' Mc t.2.1 (Tc t.1 t.2.2.1 t.2.2.2) (comp_check t ht) u hu
    rw [Fintype.sum_sum_type] at h
    simp only [Tc, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Int.cast_sub,
      Int.cast_ite, Int.cast_sum, sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, u, Sum.elim_inl] at h
    linear_combination h
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Lm_apply, smul_eq_mul]
  rcases comp_cover i j with ⟨f, hf⟩ | ⟨t, ht, htij⟩
  · have e (g : Fin 5) : D (FREE g).1 (FREE g).2 / (LD g : ℂ) * (LZ g i j : ℂ) =
        if g = f then D i j else 0 := by
      have := LZ_free g f
      rw [hf] at this
      rw [this]
      split_ifs with hg
      · subst hg
        have hL : (LD g : ℂ) ≠ 0 := by exact_mod_cast LD_ne g
        rw [hf]
        field_simp
      · simp
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hd : (t.2.2.1 : ℂ) ≠ 0 := by exact_mod_cast comp_d t ht
    have he := hentry t ht
    rw [htij] at he
    have e (g : Fin 5) : D (FREE g).1 (FREE g).2 / (LD g : ℂ) * (LZ g i j : ℂ) =
        (t.2.2.2 g : ℂ) * D (FREE g).1 (FREE g).2 / t.2.2.1 := by
      have h1 := congrArg (Int.cast : ℤ → ℂ) (cf_check t ht g)
      rw [htij] at h1
      push_cast at h1
      have hL : (LD g : ℂ) ≠ 0 := by exact_mod_cast LD_ne g
      rw [div_mul_eq_mul_div, div_eq_div_iff hL hd]
      linear_combination (-D (FREE g).1 (FREE g).2) * h1
    simp only [e, ← Finset.sum_div, ← he]
    field_simp


/-! ### The nilradical and its normalization -/

/-- The indices of the nilradical in the basis of `L`. -/
def nI : Fin 3 → Fin 5 := ![1, 2, 3]

/-- The basis `N₀, N₁, N₂` of `n = [L, L]`. -/
abbrev N (a : Fin 3) : Matrix (Fin 7) (Fin 7) ℂ := Lm (nI a)

/-- `[LZ i, LZ j]`, entrywise. -/
def brZ (i j : Fin 5) (p q : Fin 7) : ℤ := ∑ w, LZ i p w * LZ j w q - ∑ w, LZ j p w * LZ i w q

def brRHS (i j : Fin 5) (p q : Fin 7) : ℤ := ∑ a, brk i j a * LZ (nI a) p q

theorem brk_check : ∀ (i j : Fin 5) (p q : Fin 7), brZ i j p q = brRHS i j p q := by
  decide +kernel

theorem gam_check : ∀ (a : Fin 3) (p q : Fin 7),
    (gam a).2.2 * LZ (nI a) p q = brZ (gam a).1 (gam a).2.1 p q := by
  decide +kernel

theorem gam_ne : ∀ a, (gam a).2.2 ≠ 0 := by decide

theorem bracket_Lm (i j : Fin 5) :
    Lm i * Lm j - Lm j * Lm i = ∑ a, (brk i j a : ℂ) • N a := by
  ext p q
  have h := congrArg (Int.cast : ℤ → ℂ) (brk_check i j p q)
  simp only [brZ, brRHS, Int.cast_sub, Int.cast_sum, Int.cast_mul] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Lm_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, h]

theorem N_bracket (a : Fin 3) :
    ((gam a).2.2 : ℂ) • N a = Lm (gam a).1 * Lm (gam a).2.1 - Lm (gam a).2.1 * Lm (gam a).1 := by
  ext p q
  have h := congrArg (Int.cast : ℤ → ℂ) (gam_check a p q)
  simp only [brZ, Int.cast_sub, Int.cast_sum, Int.cast_mul] at h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Lm_apply, N, h]

theorem bracket_sum (μ ν : Fin 5 → ℂ) :
    (∑ k, μ k • Lm k) * (∑ l, ν l • Lm l) - (∑ l, ν l • Lm l) * (∑ k, μ k • Lm k) =
      ∑ b, (∑ k, ∑ l, μ k * ν l * (brk k l b : ℂ)) • N b := by
  have e1 : (∑ k, μ k • Lm k) * (∑ l, ν l • Lm l) = ∑ k, ∑ l, (μ k * ν l) • (Lm k * Lm l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e2 : (∑ l, ν l • Lm l) * (∑ k, μ k • Lm k) = ∑ k, ∑ l, (μ k * ν l) • (Lm l * Lm k) := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  have e3 : ∀ k l, (μ k * ν l) • (Lm k * Lm l) - (μ k * ν l) • (Lm l * Lm k) =
      ∑ b, (μ k * ν l * (brk k l b : ℂ)) • N b := by
    intro k l
    rw [← smul_sub, bracket_Lm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, e3]
  calc ∑ k, ∑ l, ∑ b, (μ k * ν l * (brk k l b : ℂ)) • N b
      = ∑ k, ∑ b, ∑ l, (μ k * ν l * (brk k l b : ℂ)) • N b :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ b, ∑ k, ∑ l, (μ k * ν l * (brk k l b : ℂ)) • N b := Finset.sum_comm
    _ = ∑ b, (∑ k, ∑ l, μ k * ν l * (brk k l b : ℂ)) • N b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_smul]

/-- **Transports normalize the nilradical.** -/
theorem normalizes {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) (a : Fin 3) :
    ∃ μ : Fin 3 → ℂ, A⁻¹ * N a * A = ∑ b, μ b • N b := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hi := InL_complete (conj_InL hA hT (Lm_InL (gam a).1))
  have hj := InL_complete (conj_InL hA hT (Lm_InL (gam a).2.1))
  have hc : ((gam a).2.2 : ℂ) ≠ 0 := by exact_mod_cast gam_ne a
  have key : ((gam a).2.2 : ℂ) • (A⁻¹ * N a * A) =
      (A⁻¹ * Lm (gam a).1 * A) * (A⁻¹ * Lm (gam a).2.1 * A) -
        (A⁻¹ * Lm (gam a).2.1 * A) * (A⁻¹ * Lm (gam a).1 * A) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, N_bracket]
    have e : A * A⁻¹ = 1 := mul_nonsing_inv _ hAu
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A (A⁻¹), e, Matrix.one_mul, ← Matrix.mul_assoc A (A⁻¹), e,
      Matrix.one_mul]
  rw [hi, hj, bracket_sum] at key
  refine ⟨fun b => ((gam a).2.2 : ℂ)⁻¹ * ∑ k, ∑ l,
    (A⁻¹ * Lm (gam a).1 * A) (FREE k).1 (FREE k).2 / LD k *
      ((A⁻¹ * Lm (gam a).2.1 * A) (FREE l).1 (FREE l).2 / LD l) * (brk k l b : ℂ), ?_⟩
  have := congrArg (fun M => ((gam a).2.2 : ℂ)⁻¹ • M) key
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul, Finset.smul_sum] at this
  rw [this]

/-! ### Kernels of the nilradical -/

theorem N_mulVec (a : Fin 3) (x : Fin 7 → ℂ) (i : Fin 7) :
    (N a *ᵥ x) i = ∑ v, (LZ (nI a) i v : ℂ) * x v := rfl

/-- The products `N_a N_b` as integer matrices. -/
def NN (a b : Fin 3) : Matrix (Fin 7) (Fin 7) ℤ := LZ (nI a) * LZ (nI b)

def NNN (a b c : Fin 3) : Matrix (Fin 7) (Fin 7) ℤ := LZ (nI a) * LZ (nI b) * LZ (nI c)

theorem NN_cast (a b : Fin 3) : N a * N b = (NN a b).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [NN, N, Lm, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem NNN_cast (a b c : Fin 3) :
    N a * N b * N c = (NNN a b c).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [NNN, N, Lm, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem N_col0 : ∀ (a : Fin 3) (i : Fin 7), LZ (nI a) i 0 = 0 := by decide +kernel
/-- Entries of the products, as integers. -/
def nnE (a b : Fin 3) (i j : Fin 7) : ℤ := NN a b i j
def nnnE (a b c : Fin 3) (i j : Fin 7) : ℤ := NNN a b c i j

theorem NN_col : ∀ (a b : Fin 3) (i j : Fin 7), j.val ≤ 2 → nnE a b i j = 0 := by decide +kernel
theorem NNN_col : ∀ (a b c : Fin 3) (i j : Fin 7), j.val ≤ 4 → nnnE a b c i j = 0 := by
  decide +kernel

/-- Equations of `ker n`: `(a, i) ↦ row i of N_a`. -/
def K1 (e : Fin 3 × Fin 7) (v : Fin 7) : ℤ := LZ (nI e.1) e.2 v
def K1cert : Fin 7 → List ((Fin 3 × Fin 7) × ℤ) × ℤ :=
  ![([], 1), ([((0, 0), 1)], 2), ([((1, 0), 1)], 5), ([((0, 2), 1)], -3),
    ([((0, 1), -3), ((0, 2), 4)], 3), ([((0, 3), 1)], 2), ([((0, 5), 1)], 1)]
theorem K1_check : ∀ (i : Fin 7) (v : Fin 7), i ≠ 0 →
    sdot (K1cert i).1 (fun e => K1 e v) = (K1cert i).2 * (if v = i then 1 else 0) := by
  decide +kernel

def K2 (e : Fin 3 × Fin 3 × Fin 7) (v : Fin 7) : ℤ := nnE e.1 e.2.1 e.2.2 v
def K2cert : Fin 7 → List ((Fin 3 × Fin 3 × Fin 7) × ℤ) × ℤ :=
  ![([], 1), ([], 1), ([], 1), ([((1, 0, 0), 1)], -15), ([((0, 0, 0), 15), ((1, 0, 0), -8)], -30),
    ([((0, 0, 2), 1)], -6), ([((0, 0, 3), 1)], 2)]
theorem K2_check : ∀ (i : Fin 7) (v : Fin 7), 3 ≤ i.val →
    sdot (K2cert i).1 (fun e => K2 e v) = (K2cert i).2 * (if v = i then 1 else 0) := by
  decide +kernel

def K3 (e : Fin 3 × Fin 3 × Fin 3 × Fin 7) (v : Fin 7) : ℤ := nnnE e.1 e.2.1 e.2.2.1 e.2.2.2 v
def K3cert : Fin 7 → List ((Fin 3 × Fin 3 × Fin 3 × Fin 7) × ℤ) × ℤ :=
  ![([], 1), ([], 1), ([], 1), ([], 1), ([], 1), ([((0, 0, 0, 0), 1)], -24),
    ([((0, 0, 0, 2), 1)], -6)]
theorem K3_check : ∀ (i : Fin 7) (v : Fin 7), 5 ≤ i.val →
    sdot (K3cert i).1 (fun e => K3 e v) = (K3cert i).2 * (if v = i then 1 else 0) := by
  decide +kernel

theorem Kcert_ne : (∀ i, (K1cert i).2 ≠ 0) ∧ (∀ i, (K2cert i).2 ≠ 0) ∧ (∀ i, (K3cert i).2 ≠ 0) := by
  decide

theorem sum_single_eq (x : Fin 7 → ℂ) (i : Fin 7) :
    ∑ v, ((if v = i then (1 : ℤ) else 0 : ℤ) : ℂ) * x v = x i := by
  simp

/-- `ker n = ⟨e₀⟩`. -/
theorem ker1 {x : Fin 7 → ℂ} (h : ∀ a, N a *ᵥ x = 0) (i : Fin 7) (hi : i ≠ 0) : x i = 0 := by
  have hu : ∀ e, ∑ v, (K1 e v : ℂ) * x v = 0 := fun e => by
    have := congrFun (h e.1) e.2
    simpa [N_mulVec, K1] using this
  have := lin_cert K1 (K1cert i).1 (K1cert i).2 _ (Kcert_ne.1 i) (fun v => K1_check i v hi) x hu
  rwa [sum_single_eq] at this

/-- `ker n² = ⟨e₀, e₁, e₂⟩`. -/
theorem ker2 {x : Fin 7 → ℂ} (h : ∀ a b, N a *ᵥ (N b *ᵥ x) = 0) (i : Fin 7) (hi : 3 ≤ i.val) :
    x i = 0 := by
  have hu : ∀ e, ∑ v, (K2 e v : ℂ) * x v = 0 := fun e => by
    have := congrFun (h e.1 e.2.1) e.2.2
    rw [mulVec_mulVec, NN_cast] at this
    simpa [K2, nnE, mulVec, dotProduct] using this
  have := lin_cert K2 (K2cert i).1 (K2cert i).2 _ (Kcert_ne.2.1 i) (fun v => K2_check i v hi) x hu
  rwa [sum_single_eq] at this

/-- `ker n³ = ⟨e₀, …, e₄⟩`. -/
theorem ker3 {x : Fin 7 → ℂ} (h : ∀ a b c, N a *ᵥ (N b *ᵥ (N c *ᵥ x)) = 0) (i : Fin 7)
    (hi : 5 ≤ i.val) : x i = 0 := by
  have hu : ∀ e, ∑ v, (K3 e v : ℂ) * x v = 0 := fun e => by
    have := congrFun (h e.1 e.2.1 e.2.2.1) e.2.2.2
    rw [mulVec_mulVec, mulVec_mulVec, NNN_cast] at this
    simpa [K3, nnnE, mulVec, dotProduct] using this
  have := lin_cert K3 (K3cert i).1 (K3cert i).2 _ (Kcert_ne.2.2 i) (fun v => K3_check i v hi) x hu
  rwa [sum_single_eq] at this


/-! ### The flag is preserved -/

theorem comm_N {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) (a : Fin 3) :
    ∃ μ : Fin 3 → ℂ, ∀ w, N a *ᵥ (A *ᵥ w) = A *ᵥ ∑ b, μ b • (N b *ᵥ w) := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  obtain ⟨μ, hμ⟩ := normalizes hA hT a
  refine ⟨μ, fun w => ?_⟩
  have e : N a * A = A * ∑ b, μ b • N b := by
    rw [← hμ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hAu, Matrix.one_mul]
  rw [mulVec_mulVec, e, ← mulVec_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

theorem N_single0 (b : Fin 3) : N b *ᵥ Pi.single 0 1 = 0 := by
  funext i
  simp [mulVec, dotProduct, Pi.single_apply, N, Lm, N_col0]

theorem NN_single (c d : Fin 3) (j : Fin 7) (hj : j.val ≤ 2) :
    N c *ᵥ (N d *ᵥ Pi.single j 1) = 0 := by
  rw [mulVec_mulVec, NN_cast]
  funext i
  have := NN_col c d i j hj
  simp only [nnE] at this
  simp [mulVec, dotProduct, Pi.single_apply, this]

theorem NNN_single (c d e : Fin 3) (j : Fin 7) (hj : j.val ≤ 4) :
    N c *ᵥ (N d *ᵥ (N e *ᵥ Pi.single j 1)) = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, NNN_cast]
  funext i
  have := NNN_col c d e i j hj
  simp only [nnnE] at this
  simp [mulVec, dotProduct, Pi.single_apply, this]

theorem col_eq (A : Matrix (Fin 7) (Fin 7) ℂ) (i j : Fin 7) : (A *ᵥ Pi.single j 1) i = A i j := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- **The vertex `e₀` is fixed**: `A i 0 = 0` for `i ≠ 0`. -/
theorem flag0 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) (i : Fin 7) (hi : i ≠ 0) :
    A i 0 = 0 := by
  rw [← col_eq A]
  apply ker1 _ i hi
  intro a
  obtain ⟨μ, hμ⟩ := comm_N hA hT a
  rw [hμ]
  simp only [N_single0, smul_zero, Finset.sum_const_zero, mulVec_zero]

/-- **`F₃ = ⟨e₀, e₁, e₂⟩` is preserved.** -/
theorem flag3 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) (i j : Fin 7) (hi : 3 ≤ i.val)
    (hj : j.val ≤ 2) : A i j = 0 := by
  rw [← col_eq A]
  apply ker2 _ i hi
  intro a b
  obtain ⟨ν, hν⟩ := comm_N hA hT b
  obtain ⟨μ, hμ⟩ := comm_N hA hT a
  rw [hν, hμ]
  simp only [mulVec_sum, mulVec_smul, NN_single _ _ j hj, smul_zero, Finset.sum_const_zero,
    mulVec_zero]

/-- **`F₅ = ⟨e₀, …, e₄⟩` is preserved.** -/
theorem flag5 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) (i j : Fin 7) (hi : 5 ≤ i.val)
    (hj : j.val ≤ 4) : A i j = 0 := by
  rw [← col_eq A]
  apply ker3 _ i hi
  intro a b c
  obtain ⟨κ, hκ⟩ := comm_N hA hT c
  obtain ⟨ν, hν⟩ := comm_N hA hT b
  obtain ⟨μ, hμ⟩ := comm_N hA hT a
  rw [hκ, hν, hμ]
  simp only [mulVec_sum, mulVec_smul, NNN_single _ _ _ j hj, smul_zero, Finset.sum_const_zero,
    mulVec_zero]

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.flag0
#print axioms Paper60.OpusBases.X98.flag3
#print axioms Paper60.OpusBases.X98.flag5

