import Paper60.CharacterHeckeWork.Hecke510.Eta51
import Paper60.IndependentWork.HeckeInclusion.Result

/-! # Stage Hecke510 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(510)))`

Proposition 4.1(a) at the residual level `N = 510`, `ℓ = 7`: the strict inequality
`(ℓ + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(510)))` for the **actual** space `S₂(Γ₀(510))` and the actual
operator `HeckeInclusion.heckeGamma0 510 7` (Tau Ceti's `T₇` on `S₂(Γ₁(510))`, restricted).
The separate CM condition of Proposition 4.1(a) is **not** part of this statement.

Proof (old forms from level 17, via level 51).
1. `Eta51.lean`: two explicit cusp forms `F51, G51 ∈ S₂(Γ₀(51))` (combinations of 37 eta
   quotients) whose `q`-expansions through `q⁸⁴` are those of `f₁₇` and `f₁₇(3τ)`.
2. `T51_F51`, `T51_G51`: `T₇ F = 4F`, `T₇ G = 4G` on `S₂(Γ₀(51))`, by the Hecke coefficient
   formula `coeff_hecke` and the Sturm bound (`[SL₂(ℤ) : Γ₀(51)] = 72`, bound `12`).
3. `V d`: Tau Ceti's degeneracy operator `f ↦ f(dτ)`, `S₂(Γ₀(51)) → S₂(Γ₀(510))`, `d ∣ 10`;
   `hecke_V`: it commutes with `T₇` (`heckeTCuspNat_levelRaise`).
4. `v i`, `i < 8`: `V_d F51, V_d G51` for `d ∈ {1, 2, 5, 10}`, i.e. `f₁₇(eτ)` for
   `e ∈ {1, 2, 5, 10, 3, 6, 15, 30}`; they lie in the `4`-eigenspace `W` of `T₇` and are linearly
   independent (`v_linearIndependent`: the coefficient matrix at `q¹,q²,q³,q⁵,q⁶,q¹⁰,q¹⁵,q³⁰` is
   invertible).
5. `T₇² = 16` on `W`, `dim W ≥ 8`, so `tr(T₇² | W) ≥ 128`; Petersson monotonicity
   (`HeckeInclusion.trace_restrict_le`, `T₇` self-adjoint since diamonds are trivial on `Γ₀`)
   gives `Re tr(T₇² | S₂(Γ₀(510))) ≥ 128 > 64`. -/

namespace Paper60.CharacterHeckeWork.Hecke510

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

/-- The actual space `S₂(Γ₀(510))`. -/
abbrev S510 := SH (Gamma0 510)

/-- The actual `T₇` on `S₂(Γ₀(51))`. -/
abbrev T51 : Module.End ℂ S51 := heckeGamma0 51 7

/-- The actual `T₇` on `S₂(Γ₀(510))` (the operator of the stage target). -/
abbrev T510 : Module.End ℂ S510 := heckeGamma0 510 7

/-! ### Generic facts on `S₂(Γ₀(N))` -/

/-- Diamond operators fix (the restriction to `Γ₁(N)` of) a form for `Γ₀(N)`. -/
theorem diamond_gamma0 {N : ℕ} [NeZero N] (d : (ZMod N)ˣ) (f : SH (Gamma0 N)) :
    diamondOpCusp 2 d (resH (Gamma1_le_Gamma0 N) f) = resH (Gamma1_le_Gamma0 N) f := by
  obtain ⟨b, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  exact (mem_range_resH_iff (Gamma1_le_Gamma0 N) le_rfl _).mp ⟨f, rfl⟩ b b.2

/-- The diamond operators are trivial on `S₂(Γ₀(N))`. -/
theorem diamondH_gamma0 {N : ℕ} [NeZero N] (d : (ZMod N)ˣ) (f : SH (Gamma0 N)) :
    diamondH (Gamma1_le_Gamma0 N) le_rfl d f = f := by
  apply resH_injective (Gamma1_le_Gamma0 N)
  rw [resH_diamondH, diamond_gamma0]

/-- **Fourier coefficients of `Tₚ f`** for `f ∈ S₂(Γ₀(N))`, `p ∤ N` prime. -/
theorem coeff_hecke {N : ℕ} [NeZero N] {p : ℕ} [NeZero p] (hp : p.Prime) (hpN : p.Coprime N)
    (f : SH (Gamma0 N)) (m : ℕ) :
    (qExpansion 1 (heckeGamma0 N p f : ℍ → ℂ)).coeff m =
      (qExpansion 1 (f : ℍ → ℂ)).coeff (p * m) +
        if p ∣ m then (p : ℂ) * (qExpansion 1 (f : ℍ → ℂ)).coeff (m / p) else 0 := by
  change (qExpansion 1 (resH (Gamma1_le_Gamma0 N) (heckeGamma0 N p f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (resH (Gamma1_le_Gamma0 N) f : ℍ → ℂ)).coeff (p * m) +
      if p ∣ m then (p : ℂ) * (qExpansion 1 (resH (Gamma1_le_Gamma0 N) f : ℍ → ℂ)).coeff (m / p)
      else 0
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH (Gamma1_le_Gamma0 N) f) m
  rw [diamondOpCuspNat_of_coprime 2 hpN, diamond_gamma0] at he
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- The `n`-th Fourier coefficient (width one) as a linear functional on `S₂(Γ₀(N))`. -/
def coeffLin (N n : ℕ) : SH (Gamma0 N) →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp <|
    (TauCeti.ModularForm.qExpansionLinearMap one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N) (2 : ℤ)).comp CuspForm.toModularFormₗ

theorem coeffLin_apply (N n : ℕ) (f : SH (Gamma0 N)) :
    coeffLin N n f = (qExpansion 1 (f : ℍ → ℂ)).coeff n := by
  simp [coeffLin]
  rfl

/-! ### Level 51: Sturm bound and the eigen-relations -/

theorem index_G51 : Nat.card (𝒮ℒ ⧸ ((Gamma0 51).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 72 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (51 : ℕ) = 3 * 17 by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num), Gamma0_prime_index 3 (by norm_num),
    Gamma0_prime_index 17 (by norm_num)]

/-- Sturm bound on `S₂(Γ₀(51))`: coefficients `0, …, 12` determine a form. -/
theorem eq_of_coeff51 (f g : S51)
    (h : ∀ n ≤ 12, (qExpansion 1 (f : ℍ → ℂ)).coeff n = (qExpansion 1 (g : ℍ → ℂ)).coeff n) :
    f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G51] at hi
  have hi' : i ≤ 12 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- A form on `Γ₀(51)` whose coefficients through `q⁸⁴` satisfy the `T₇`-relation with
eigenvalue `4` (checked through the Sturm bound) is a `T₇`-eigenform with eigenvalue `4`. -/
theorem T51_eigen (f : S51) (a : List ℤ)
    (hf : ∀ m ≤ 84, (qExpansion 1 (f : ℍ → ℂ)).coeff m = (a.getD m 0 : ℂ))
    (ha : HeckeList a) : T51 f = (4 : ℂ) • f := by
  apply eq_of_coeff51
  intro n hn
  rw [← coeffLin_apply 51 n ((4 : ℂ) • f), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), hf (7 * n) (by omega), hf n (by omega),
    hf (n / 7) (by omega)]
  have hk := ha ⟨n, by omega⟩
  simp only at hk
  split_ifs with h7
  · rw [if_pos h7] at hk
    exact_mod_cast hk
  · rw [if_neg h7] at hk
    exact_mod_cast hk

/-- **`T₇ F51 = 4 F51`** on `S₂(Γ₀(51))`. -/
theorem T51_F51 : T51 F51 = (4 : ℂ) • F51 :=
  T51_eigen F51 f17L (fun _ hm ↦ coeff_F51 hm) hecke_f17

/-- **`T₇ G51 = 4 G51`** on `S₂(Γ₀(51))`. -/
theorem T51_G51 : T51 G51 = (4 : ℂ) • G51 :=
  T51_eigen G51 gL (fun _ hm ↦ coeff_G51 hm) hecke_g

/-! ### Degeneracy maps `S₂(Γ₀(51)) → S₂(Γ₀(510))` -/

/-- Tau Ceti's degeneracy operator `V_d : f ↦ f(d τ)`, for `d * 51 ∣ 510`. -/
def V (d : ℕ) [NeZero d] (h : d * 51 ∣ 510) : S51 →ₗ[ℂ] S510 :=
  TauCeti.CuspForm.levelRaiseₗ d (Gamma0_map_le_conjAct_scaleGL_of_dvd h)

theorem V_apply (d : ℕ) [NeZero d] (h : d * 51 ∣ 510) (f : S51) (τ : ℍ) :
    V d h f τ = f (scaleGL d • τ) := by
  simp [V]

/-- **`V_d` commutes with `T₇`.** -/
theorem hecke_V (d : ℕ) [NeZero d] (h : d * 51 ∣ 510) (f : S51) :
    T510 (V d h f) = V d h (T51 f) := by
  apply resH_injective (Gamma1_le_Gamma0 510)
  rw [resH_heckeH]
  have hV : ∀ g : S51, TauCeti.CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
      (resH (Gamma1_le_Gamma0 51) g) = resH (Gamma1_le_Gamma0 510) (V d h g) := fun g ↦
    _root_.CuspForm.ext fun τ ↦ by
      rw [TauCeti.CuspForm.levelRaise_apply, coe_resH, coe_resH, V_apply]
  have key := heckeTCuspNat_levelRaise 2 h (p := 7) (by norm_num) (by norm_num)
    (resH (Gamma1_le_Gamma0 51) f)
  rw [hV, ← resH_heckeH (Gamma1_le_Gamma0 51) le_rfl 7 f, hV] at key
  exact key

theorem coeff_V (d : ℕ) [NeZero d] (h : d * 51 ∣ 510) (f : S51) (n : ℕ) :
    (qExpansion 1 (V d h f : ℍ → ℂ)).coeff n =
      if d ∣ n then (qExpansion 1 (f : ℍ → ℂ)).coeff (n / d) else 0 :=
  TauCeti.CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma0_map 51) _ f n

theorem coeff_V_of (d : ℕ) [NeZero d] (h : d * 51 ∣ 510) (f : S51) (a : List ℤ)
    (hf : ∀ m ≤ 84, (qExpansion 1 (f : ℍ → ℂ)).coeff m = (a.getD m 0 : ℂ)) {n : ℕ}
    (hn : n ≤ 84) :
    (qExpansion 1 (V d h f : ℍ → ℂ)).coeff n =
      ((if d ∣ n then a.getD (n / d) 0 else 0 : ℤ) : ℂ) := by
  rw [coeff_V]
  split_ifs with hd
  · exact hf _ (le_trans (Nat.div_le_self _ _) hn)
  · simp

theorem eigen_V (d : ℕ) [NeZero d] (h : d * 51 ∣ 510) {f : S51} (hf : T51 f = (4 : ℂ) • f) :
    T510 (V d h f) = (4 : ℂ) • V d h f := by
  rw [hecke_V, hf, map_smul]

theorem h1 : 1 * 51 ∣ 510 := by norm_num
theorem h2 : 2 * 51 ∣ 510 := by norm_num
theorem h5 : 5 * 51 ∣ 510 := by norm_num
theorem h10 : 10 * 51 ∣ 510 := by norm_num

/-- **The eight old forms** `f₁₇(eτ)`, `e ∈ {1, 2, 5, 10, 3, 6, 15, 30}`, in `S₂(Γ₀(510))`. -/
def v : Fin 8 → S510 :=
  ![V 1 h1 F51, V 2 h2 F51, V 5 h5 F51, V 10 h10 F51,
    V 1 h1 G51, V 2 h2 G51, V 5 h5 G51, V 10 h10 G51]

theorem v_eigen (i : Fin 8) : T510 (v i) = (4 : ℂ) • v i := by
  fin_cases i
  · exact eigen_V 1 h1 T51_F51
  · exact eigen_V 2 h2 T51_F51
  · exact eigen_V 5 h5 T51_F51
  · exact eigen_V 10 h10 T51_F51
  · exact eigen_V 1 h1 T51_G51
  · exact eigen_V 2 h2 T51_G51
  · exact eigen_V 5 h5 T51_G51
  · exact eigen_V 10 h10 T51_G51

/-! ### Linear independence of the eight forms -/

/-- The test exponents. -/
def Ex : Fin 8 → ℕ := ![1, 2, 3, 5, 6, 10, 15, 30]

theorem Ex_le (j : Fin 8) : Ex j ≤ 84 := by fin_cases j <;> decide

def dd : Fin 8 → ℕ := ![1, 2, 5, 10, 1, 2, 5, 10]

def al : Fin 8 → List ℤ := ![f17L, f17L, f17L, f17L, gL, gL, gL, gL]

/-- The coefficient matrix `(a_{Ex j}(v i))`. -/
def Mv : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j ↦
  (((if dd i ∣ Ex j then (al i).getD (Ex j / dd i) 0 else 0 : ℤ)) : ℚ)

/-- One Gauss–Jordan step on an augmented matrix (unverified helper). -/
def gaussStep (M : List (List ℚ)) (c : ℕ) : List (List ℚ) :=
  match (M.drop c).findIdx? (fun row ↦ row.getD c 0 != 0) with
  | none => M
  | some k =>
    let prow := M.getD (c + k) []
    let piv := prow.getD c 0
    let prow' := prow.map (· / piv)
    let M1 := (M.set (c + k) (M.getD c [])).set c prow'
    M1.mapIdx fun i row ↦ if i = c then row else
      List.zipWith (fun x y ↦ x - row.getD c 0 * y) row prow'

/-- Gauss–Jordan inverse of an `8 × 8` list matrix (unverified helper). -/
def gaussInv (A : List (List ℚ)) : List (List ℚ) :=
  ((List.range 8).foldl gaussStep
    (A.mapIdx fun i row ↦ row ++ (List.range 8).map fun j ↦ if i = j then 1 else 0)).map
    (·.drop 8)

def MvL : List (List ℚ) := (List.finRange 8).map fun i ↦ (List.finRange 8).map fun j ↦ Mv i j

/-- A candidate inverse, computed by Gauss–Jordan; it is *checked* by `Mv_mul_inv`. -/
def MvInv : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j ↦ ((gaussInv MvL).getD i []).getD j 0

theorem Mv_mul_inv : Mv * MvInv = 1 := by
  decide +kernel

/-- The coefficient vector at the test exponents. -/
def coeffVec : S510 →ₗ[ℂ] (Fin 8 → ℂ) := LinearMap.pi fun j : Fin 8 ↦ coeffLin 510 (Ex j)

theorem coeffVec_v (i j : Fin 8) :
    coeffVec (v i) j = ((if dd i ∣ Ex j then (al i).getD (Ex j / dd i) 0 else 0 : ℤ) : ℂ) := by
  simp only [coeffVec, LinearMap.pi_apply, coeffLin_apply]
  fin_cases i
  · exact coeff_V_of 1 h1 F51 f17L (fun _ hm ↦ coeff_F51 hm) (Ex_le j)
  · exact coeff_V_of 2 h2 F51 f17L (fun _ hm ↦ coeff_F51 hm) (Ex_le j)
  · exact coeff_V_of 5 h5 F51 f17L (fun _ hm ↦ coeff_F51 hm) (Ex_le j)
  · exact coeff_V_of 10 h10 F51 f17L (fun _ hm ↦ coeff_F51 hm) (Ex_le j)
  · exact coeff_V_of 1 h1 G51 gL (fun _ hm ↦ coeff_G51 hm) (Ex_le j)
  · exact coeff_V_of 2 h2 G51 gL (fun _ hm ↦ coeff_G51 hm) (Ex_le j)
  · exact coeff_V_of 5 h5 G51 gL (fun _ hm ↦ coeff_G51 hm) (Ex_le j)
  · exact coeff_V_of 10 h10 G51 gL (fun _ hm ↦ coeff_G51 hm) (Ex_le j)

/-- **Linear independence** of the eight old forms at level 510. -/
theorem v_linearIndependent : LinearIndependent ℂ v := by
  have hU : IsUnit (Mv.map (Rat.castHom ℂ)) := by
    have h : Mv.map (Rat.castHom ℂ) * MvInv.map (Rat.castHom ℂ) = 1 := by
      rw [← Matrix.map_mul, Mv_mul_inv]
      simp
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h)
  have hrow := Matrix.linearIndependent_rows_of_isUnit hU
  apply LinearIndependent.of_comp coeffVec
  convert hrow using 1
  funext i j
  rw [Function.comp_apply, coeffVec_v]
  simp only [Mv, Rat.coe_castHom]
  split_ifs with hc <;> simp [hc]

/-! ### The eigenspace and the trace -/

/-- The `4`-eigenspace of `T₇` on `S₂(Γ₀(510))`. -/
def W : Submodule ℂ S510 := LinearMap.ker (T510 - (4 : ℂ) • LinearMap.id)

theorem mem_W {f : S510} : f ∈ W ↔ T510 f = (4 : ℂ) • f := by
  simp [W, sub_eq_zero]

theorem W_stable : ∀ w ∈ W, T510 w ∈ W := by
  intro w hw
  rw [mem_W] at hw ⊢
  rw [hw, map_smul, hw]

theorem restrict_sq :
    (T510 * T510).restrict (fun w hw ↦ W_stable _ (W_stable w hw)) =
      (16 : ℂ) • (LinearMap.id : W →ₗ[ℂ] W) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change T510 (T510 (x : S510)) = (16 : ℂ) • (x : S510)
  have hx := mem_W.mp x.2
  rw [hx, map_smul, hx, smul_smul]
  norm_num

/-- `T₇` is Petersson-self-adjoint on `S₂(Γ₀(510))`. -/
theorem T510_adj (x y : S510) :
    (peterssonCoreH (Gamma1_le_Gamma0 510)).inner (T510 x) y =
      (peterssonCoreH (Gamma1_le_Gamma0 510)).inner x (T510 y) := by
  have h := peterssonCoreH_adj (Gamma1_le_Gamma0 510) le_rfl (p := 7) (by norm_num) x y
  rw [Module.End.mul_apply, diamondH_gamma0] at h
  exact h

/-- `dim W ≥ 8`. -/
theorem eight_le_finrank_W : 8 ≤ Module.finrank ℂ W := by
  have hmem : ∀ i, v i ∈ W := fun i ↦ mem_W.mpr (v_eigen i)
  let w : Fin 8 → W := fun i ↦ ⟨v i, hmem i⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp (v := w) W.subtype v_linearIndependent
  simpa using hw.fintype_card_le_finrank

/-- **Endpoint.** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(510)))` for the actual space and the actual
Hecke operator `HeckeInclusion.heckeGamma0 510 7`. (The CM condition of Proposition 4.1(a) is a
separate input and is not asserted here.) -/
theorem result :
    64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 510 7) ^ 2)).re := by
  have : (Gamma0 510).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 510)
  have : FiniteDimensional ℂ S510 := finiteDimensional_SH
  obtain ⟨hle, -⟩ := trace_restrict_le (peterssonCoreH (Gamma1_le_Gamma0 510)) T510 T510
    T510_adj W W_stable W_stable
  rw [restrict_sq, map_smul, LinearMap.trace_id, smul_eq_mul] at hle
  have h8 := eight_le_finrank_W
  have hre : ((16 : ℂ) * (Module.finrank ℂ W : ℂ)).re = 16 * (Module.finrank ℂ W : ℝ) := by
    simp
  rw [hre] at hle
  have h8' : (8 : ℝ) ≤ Module.finrank ℂ W := by exact_mod_cast h8
  rw [pow_two]
  linarith

/-- **Corollary: every `X_Δ(510)`.** For every `Δ ≤ (ℤ/510)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(510)))` (`HeckeInclusion.sumSqOp`) satisfies `64 < Re S₇`, and
`Im S₇ = 0`. This is the trace half of Proposition 4.1(a) at `ℓ = 7`; the (CM) half is a separate
input, not asserted here. -/
theorem result_Delta (Δ : Subgroup (ZMod 510)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 510 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 510 Δ) (Paper60.gammaDelta_le_gamma0 510 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 510 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 510 Δ) (Paper60.gammaDelta_le_gamma0 510 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 510) dvd_rfl (Paper60.gamma1_le_gammaDelta 510 Δ)
    (Paper60.gammaDelta_le_gamma0 510 Δ) (p := 7) (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

end

end Paper60.CharacterHeckeWork.Hecke510
