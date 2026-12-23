import Paper60.OpusBases.T1R9.Forms

/-! # The six cusp forms on `Γ_Δ(31)` and the six quadrics

See `T1R9.Forms` for the overview. Here: the products `P_m = g · h_m` (`P`), their coefficient
tables (`tab_P`), cuspidality (`ct_P`), invariance under `Γ_Δ(31)` (`isH_P`), the coordinates
`x_i` (`x`, `tab_Y'`), the six quadrics (`x_quad`) and the independence statements. -/

namespace Paper60.OpusBases.T1R9

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Filter Topology ModularGroup
open Paper60.L21 (Q1)
open Paper60.OpusBases.T1R3 (Z5 toC5 mul5 toC5_mul5 toC5_add toC5_zero)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators Matrix

noncomputable section

set_option maxRecDepth 100000

/-! ### The weight-one forms and their tables -/

theorem lg_eq : ∀ n < 54, gdz5 lg n = zint (gdi rt1 n - gdi rt2 n) := by decide +kernel

theorem lth1_eq : ∀ n < 54, gdz5 lth1 n = zint (gdi rt1 n) := by decide +kernel

theorem toC5_zint (a : ℤ) : toC5 (zint a) = a := by simp [toC5, zint]

theorem tab_g : TabZ gF (gdz5 lg) := by
  intro n hn
  rw [lg_eq n hn, toC5_zint, gF, Q1, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_G1,
    map_sub]
  have h1 := tab_T1 n hn
  have h2 := tab_T2 n hn
  simp only [Q1] at h1 h2
  rw [h1, h2]
  push_cast
  ring

theorem tab_th1 : TabZ T1 (gdz5 lth1) := by
  intro n hn
  rw [lth1_eq n hn, toC5_zint]
  exact tab_T1 n hn

theorem hodd : ∀ k : Fin 4, ej k % 2 = 1 := by decide

/-- The weight-one forms `h = (g, θ₁, E 7, E 9, E 1, E 3)`. -/
def hF (m : Fin 6) : ModularForm G1 1 := ![gF, T1, E 7, E 9, E 1, E 3] m

theorem tab_E (k : Fin 4) : TabZ (E (ej k)) (gdz5 (lE k)) := by
  intro n hn
  rw [Q1, coeff_E (ej k) (hodd k) n, chk_E k n hn]

theorem tab_h (m : Fin 6) : TabZ (hF m) (gdz5 (lh m)) := by
  fin_cases m
  · exact tab_g
  · exact tab_th1
  · exact tab_E 0
  · exact tab_E 1
  · exact tab_E 2
  · exact tab_E 3

/-- The products `P_m = g · h_m`. -/
def P (m : Fin 6) : ModularForm G1 2 := gF.mul (hF m)

theorem tab_P (m : Fin 6) : TabZ (P m) (gdz5 (lP m)) :=
  tabZ_mul one_mem_G1 tab_g (tab_h m) (chk_P m)

/-! ### Cuspidality -/

theorem ct_P (m : Fin 6) (γ : SL(2, ℤ)) : constantTermAt γ (P m) = 0 := by
  change constantTermAt γ (gF.mul (hF m)) = 0
  rw [constantTermAt_mul, ct_g, zero_mul]

theorem zero_P (m : Fin 6) (s : SL(2, ℤ)) : IsZeroAtImInfty (⇑(P m) ∣[(2 : ℤ)] s) := by
  have hmem : P m ∈ cuspFormSubmodule G1 2 := by
    rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
    exact ct_P m
  obtain ⟨g, hg⟩ := hmem
  have h := CuspFormClass.zero_at_infty_slash g s
  have e : ⇑g = ⇑(P m) := congrArg (fun f : ModularForm G1 2 ↦ ⇑f) hg
  rwa [e] at h

/-! ### Invariance under `Γ_Δ(31)` -/

/-- The residues of `Δ = {1, 5, 6, 25, 26, 30}` (Table 1, row 9). -/
def S9 : Finset (ZMod 31) := {1, 5, 6, 25, 26, 30}

theorem mem_H_iff (γ : SL(2, ℤ)) (hγ : γ ∈ H) :
    γ ∈ Gamma0 31 ∧ ((γ 1 1 : ℤ) : ZMod 31) ∈ S9 := by
  refine ⟨gammaDelta_le_gamma0 31 _ hγ, ?_⟩
  obtain ⟨-, u, hu, he⟩ := mem_gammaDelta_entries_iff.mp hγ
  rw [OpusFour.Table1Mask.T1Row9.Da_eq, IndependentWork.GenusEnumeration.mem_maskSub] at hu
  have key : ∀ x : ZMod 31, (1174405218 : ℕ).testBit x.val = true → x ∈ S9 := by decide +kernel
  rw [← he]
  exact key _ hu

/-- The Legendre symbol `(d/31)` on `Δ`. -/
def sgn (d : ℕ) : ℤ := if d = 1 ∨ d = 5 ∨ d = 25 then 1 else -1

theorem jac_sgn : ∀ v ∈ ([1, 5, 6, 25, 26, 30] : List ℕ), jacobiSym (v : ℤ) 31 = sgn v := by
  intro v hv
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [sgn]

theorem prod_check : ∀ k : Fin 4, ∀ v ∈ ([1, 5, 6, 25, 26, 30] : List ℕ),
    sgn v • chiZ (ej k) v = one5 := by decide +kernel

theorem S9_val : ∀ x : ZMod 31, x ∈ S9 → x.val ∈ ([1, 5, 6, 25, 26, 30] : List ℕ) := by decide

theorem coprime_of_Gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 31) : (γ 1 1).gcd 31 = 1 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  have h0 : (31 : ℤ) ∣ γ 1 0 := by
    have := (Gamma0_mem.mp hγ)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have : IsCoprime (γ 1 1) 31 := by
    obtain ⟨c, hc⟩ := h0
    refine ⟨γ 0 0, -(γ 0 1 * c), ?_⟩
    rw [hc] at hdet
    linear_combination hdet
  exact Int.isCoprime_iff_gcd_eq_one.mp this

theorem jac_sq (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 31) :
    (jacobiSym (γ 1 1) 31 : ℂ) * (jacobiSym (γ 1 1) 31 : ℂ) = 1 := by
  have := jacobiSym.sq_one (a := γ 1 1) (b := 31) (coprime_of_Gamma0 γ hγ)
  rw [← sq]
  exact_mod_cast this

theorem char_E (k : Fin 4) (γ : SL(2, ℤ)) (hγ : γ ∈ H) :
    (jacobiSym (γ 1 1) 31 : ℂ) * (φ ^ ej k) (dd γ) = 1 := by
  have hS := (mem_H_iff γ hγ).2
  set x := dd γ
  have hv := S9_val x hS
  have hj : ej k ≠ 0 := by have := hodd k; omega
  have hx : x = ((x.val : ℕ) : ZMod 31) := (ZMod.natCast_zmod_val _).symm
  have hjac : jacobiSym (γ 1 1) 31 = jacobiSym ((x.val : ℕ) : ℤ) 31 := by
    rw [jacobiSym.mod_left (γ 1 1), jacobiSym.mod_left ((x.val : ℕ) : ℤ)]
    congr 1
    rw [show x = ((γ 1 1 : ℤ) : ZMod 31) from rfl, ZMod.val_intCast]
    push_cast
    omega
  have hφ : (φ ^ ej k) x = toC5 (chiZ (ej k) x.val) := by
    conv_lhs => rw [hx]
    exact φpow_natCast _ hj x.val
  rw [hjac, jac_sgn _ hv, hφ]
  have := congrArg toC5 (prod_check k _ hv)
  rw [toC5_zsmul, toC5_one] at this
  rw [← this]

/-- Weight-`k` invariance under `H = Γ_Δ(31)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

theorem slash_g (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 31) :
    ⇑gF ∣[(1 : ℤ)] γ = (jacobiSym (γ 1 1) 31 : ℂ) • ⇑gF := by
  have hF : ⇑gF = ⇑T1 - ⇑T2 := by rw [gF, FunLike.coe_sub]
  rw [hF, slash_sub_Gamma0 γ hγ]

/-- The character of `h_m` under `γ ∈ Γ₀(31)`. -/
def chH (m : Fin 6) (γ : SL(2, ℤ)) : ℂ :=
  ![(jacobiSym (γ 1 1) 31 : ℂ), (jacobiSym (γ 1 1) 31 : ℂ), (φ ^ 7) (dd γ), (φ ^ 9) (dd γ),
    (φ ^ 1) (dd γ), (φ ^ 3) (dd γ)] m

theorem slash_h (m : Fin 6) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 31) :
    ⇑(hF m) ∣[(1 : ℤ)] γ = chH m γ • ⇑(hF m) := by
  fin_cases m
  · exact slash_g γ hγ
  · exact bg1.slash_theta γ hγ
  all_goals (rw [ModularForm.SL_slash]; exact slash_E _ γ hγ)

theorem char_P (m : Fin 6) (γ : SL(2, ℤ)) (hγ : γ ∈ H) :
    (jacobiSym (γ 1 1) 31 : ℂ) * chH m γ = 1 := by
  have h0 := H_le hγ
  fin_cases m
  · exact jac_sq γ h0
  · exact jac_sq γ h0
  · exact char_E 0 γ hγ
  · exact char_E 1 γ hγ
  · exact char_E 2 γ hγ
  · exact char_E 3 γ hγ

theorem isH_P (m : Fin 6) : IsH 2 ⇑(P m) := fun γ hγ ↦ by
  have hγ0 : γ ∈ Gamma0 31 := H_le hγ
  change (⇑gF * ⇑(hF m)) ∣[(1 + 1 : ℤ)] γ = ⇑gF * ⇑(hF m)
  rw [mul_slash_SL2, slash_g γ hγ0, slash_h m γ hγ0, smul_mul_smul_comm, char_P m γ hγ,
    one_smul]

theorem G1_le_HG : G1 ≤ HG := Subgroup.map_mono (gamma1_le_gammaDelta 31 Da)

instance : G1.IsFiniteRelIndex HG := inferInstance

/-- An `H`-invariant form on `Γ₁(31)` as a form on `Γ_Δ(31)`. -/
def toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ModularForm HG k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    exact hf γ hγ
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' hc.of_isFiniteRelIndex

/-- The products on `Γ_Δ(31)`. -/
def PH (m : Fin 6) : ModularForm HG 2 := toH (P m) (isH_P m)

/-- A modular form on `Γ_Δ(31)` all of whose `SL₂(ℤ)`-slashes vanish at `i∞`, as a cusp form. -/
def cuspOf (f : ModularForm HG 2) (h : ∀ s : SL(2, ℤ), IsZeroAtImInfty (⇑f ∣[(2 : ℤ)] s)) :
    CuspForm HG 2 where
  toSlashInvariantForm := f.toSlashInvariantForm
  holo' := f.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ h γ

/-- The products as cusp forms on `Γ_Δ(31)`. -/
def PC (m : Fin 6) : CuspForm HG 2 := cuspOf (PH m) (zero_P m)

/-! ### The six coordinates -/

/-- **The six cusp forms** `x_i = Σ_m (cnum_im / cden_i) P_m` on `Γ_Δ(31)`. -/
def x (i : Fin 6) : CuspForm HG 2 := ∑ m, (toC5 (cnum i m) / cden i) • PC m

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 6) : ModularForm HG 2 := CuspForm.toModularFormₗ (x j)

theorem Y'_eq (j : Fin 6) : Y' j = ∑ m, (toC5 (cnum j m) / cden j) • PH m := by
  simp only [Y', x, map_sum, map_smul]
  rfl

theorem cden_ne (i : Fin 6) : (cden i : ℂ) ≠ 0 := by
  fin_cases i <;> norm_num [cden]

theorem tab_Y' (i : Fin 6) : Tab (Y' i) (jx i) := by
  intro n hn
  rw [← cf_apply, Y'_eq, map_sum]
  simp only [map_smul, smul_eq_mul, cf_apply]
  have hP (m : Fin 6) : Q1 ⇑(PH m) n = toC5 (gdz5 (lP m) n) := tab_P m n hn
  simp only [hP]
  have he := congrArg toC5 (chk_x i n hn)
  rw [toC5_sum, toC5_zint] at he
  simp only [toC5_mul5] at he
  push_cast at he
  have hc := cden_ne i
  have key : ∑ m, toC5 (cnum i m) / (cden i : ℂ) * toC5 (gdz5 (lP m) n) =
      (∑ m, toC5 (cnum i m) * toC5 (gdz5 (lP m) n)) / (cden i : ℂ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [key, he, mul_div_cancel_left₀ _ hc]

theorem x_apply (i : Fin 6) (τ : ℍ) : x i τ = Y' i τ := rfl

/-- `x₀ = q + …` is not zero. -/
theorem x0_ne : x 0 ≠ 0 := by
  intro h
  have e := tab_Y' 0 1 (by norm_num)
  have h0 : Y' 0 = 0 := by rw [Y', h, map_zero]
  rw [h0, ← cf_apply, map_zero] at e
  have : jx 0 1 = 1 := by decide
  rw [this] at e
  norm_num at e

theorem tab2 (a b : Fin 6) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  (tab_mul one_mem_HG (tab_Y' a) (tab_Y' b)).congr fun n ↦ jq_check a b n

/-! ### The six quadrics -/

/-- The `k`-th quadric in the forms, `Σ_{ab} QZ_k[a,b] x_a x_b`. -/
def quadForm (k : Fin 6) : ModularForm HG 4 := ∑ a, ∑ b, (QZ k a b : ℂ) • (Y' a).mul (Y' b)

theorem quadForm_eq_zero (k : Fin 6) : quadForm k = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_HG]
  change cf 4 n (quadForm k) = cf 4 n 0
  have h (a b : Fin 6) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n hn
  simp only [quadForm, map_sum, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check k ⟨n, hn⟩)
  push_cast at hz
  exact hz

/-- Evaluation at `τ` as a linear map. -/
def evAt (τ : ℍ) : ModularForm HG 4 →ₗ[ℂ] ℂ where
  toFun F := F τ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The six quadrics** for the cusp forms. -/
theorem x_quad (k : Fin 6) (τ : ℍ) : ∑ a, ∑ b, (QZ k a b : ℂ) * (x a τ * x b τ) = 0 := by
  have h := congrArg (evAt τ) (quadForm_eq_zero k)
  rw [map_zero, quadForm, map_sum] at h
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h

/-! ### Independence -/

/-- A scaled integral right inverse of a sample matrix of coefficients certifies independence. -/
theorem independent_of_samples {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm HG k) (s : ι → ℕ) (V W : ι → ι → ℤ) {D : ℤ} (hD : D ≠ 0)
    (hv : ∀ j t, Q1 (m j) (s t) = (V j t : ℂ))
    (hw : ∀ i j, ∑ t, V i t * W t j = if i = j then D else 0) : LinearIndependent ℂ m := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have hc (t : ι) : ∑ j, c j * (V j t : ℂ) = 0 := by
    have e := congrArg (cf k (s t)) h
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, cf_apply, hv] at e
    exact e
  have hi (j : ι) : ∑ t, (V j t : ℂ) * (W t i : ℂ) = if j = i then (D : ℂ) else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (hw j i)
    push_cast at e
    rw [e]
  have hzero : (∑ t, (∑ j, c j * (V j t : ℂ)) * (W t i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp only [← Finset.mul_sum, hi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast hD)

theorem sections_independent : LinearIndependent ℂ Y' :=
  independent_of_samples Y' secSample (fun j t ↦ jx j (secSample t)) secInv
    (by decide : secD ≠ 0) (fun j t ↦ tab_Y' j _ (secSample_lt t)) secCheck

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 15 ↦ (Y' (pairs a).1).mul (Y' (pairs a).2)) :=
  independent_of_samples _ prodSample prodVal prodInv (by decide : prodD ≠ 0)
    (fun j t ↦ (tab2 _ _ _ (prodSample_lt t)).trans (by exact_mod_cast prodVal_check j t))
    prodCheck

end

end Paper60.OpusBases.T1R9
