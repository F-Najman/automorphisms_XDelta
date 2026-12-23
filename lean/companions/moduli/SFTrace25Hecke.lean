import SFTrace25Space

/-! # SFTrace25Hecke · `⟨2⟩⁻¹T₂²` on `S₂(25, χ)`, `χ` of order 5 (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026.

* `sumSq1 N ℓ h = ⟨ℓ⟩⁻¹ T_ℓ²` on `S₂(Γ₁(N))`, built from Tau Ceti's `diamondOpCusp` and
  `heckeTCuspNat`. The library's `HeckeInclusion.sumSqOp` on `S₂(H)` (the `S_ℓ` operator of
  `RMScan.Prop41`) is its restriction (`resH_sumSqOp`).
* `traceChi N ℓ hp h χ = tr(⟨ℓ⟩⁻¹T_ℓ² | S₂(N, χ))`, with `S₂(N, χ) = cuspFormCharSpace 2 χ`.
* `T2_R`: `T₂ P_k = λ_k P_k` (`T₂` preserves the line `ℂ·P_k`, by `mem_span_R_of_diamond`), and
  `λ_k a₁(P_k) = a₂(P_k)` by Tau Ceti's coefficient recurrence. With the certified coefficients
  `a₁, a₂ ∈ ℤ[ζ₂₀]` of `T1R3.Data` (`a₁ · adj = 50`, `a₂² = a₁² (2z + z³ + z⁴)`, `z = ζ₅^{e5 k}`):
  `⟨2⟩⁻¹T₂² P_k = (2 + z² + z³) P_k` (`sumSq1_R`).
* `trace_S2`: `tr(⟨2⟩⁻¹T₂² | S₂(25, χ)) = 2 + χ(2)² + χ(2)³` whenever `χ(2) = ζ₅^{e5 k}`.
* `scan_trace_25`: `tr(sumSqOp | S₂(Γ_Δ(25))) = 6` at `ℓ = 2` (the scan's `S₂` for Table 1 row 3).
-/

set_option autoImplicit false

namespace Paper60.SFTrace25

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti HeckeRing.GL2 ModularForm
open Paper60.OpusBases.T1R3 Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups ModularForm

noncomputable section

/-! ### `⟨ℓ⟩⁻¹T_ℓ²` on `S₂(Γ₁(N))` and on `S₂(N, χ)` -/

/-- **`⟨ℓ⟩⁻¹T_ℓ²` on `S₂(Γ₁(N))`** (Tau Ceti's operators). -/
def sumSq1 (N : ℕ) [NeZero N] (ℓ : ℕ) [NeZero ℓ] (h : ℓ.Coprime N) : Module.End ℂ (S1 N) :=
  diamondOpCusp 2 (ZMod.unitOfCoprime ℓ h)⁻¹ * heckeTCuspNat 2 ℓ * heckeTCuspNat 2 ℓ

/-- The library's `sumSqOp` on `S₂(H)` is the restriction of `sumSq1`. -/
theorem resH_sumSqOp {N : ℕ} [NeZero N] {H' : Subgroup SL(2, ℤ)} (g1 : Gamma1 N ≤ H')
    (g0 : H' ≤ Gamma0 N) (ℓ : ℕ) [NeZero ℓ] (h : ℓ.Coprime N) (f : SH H') :
    resH g1 (sumSqOp g1 g0 ℓ h f) = sumSq1 N ℓ h (resH g1 f) := by
  simp only [sumSqOp, sumSq1, mul_apply_eq_comp, resH_diamondH, resH_heckeH]

/-- `⟨ℓ⟩⁻¹T_ℓ²` preserves `S₂(N, χ)` for a prime `ℓ`. -/
theorem sumSq1_mem {N : ℕ} [NeZero N] (ℓ : ℕ) [NeZero ℓ] (hp : ℓ.Prime) (h : ℓ.Coprime N)
    (χ : (ZMod N)ˣ →* ℂˣ) (f : S1 N) (hf : f ∈ cuspFormCharSpace 2 χ) :
    sumSq1 N ℓ h f ∈ cuspFormCharSpace 2 χ := by
  have hT : heckeTCuspNat 2 ℓ f ∈ cuspFormCharSpace 2 χ :=
    heckeTCuspNat_mem_cuspFormCharSpace 2 χ hp hf
  have hTT : heckeTCuspNat 2 ℓ (heckeTCuspNat 2 ℓ f) ∈ cuspFormCharSpace 2 χ :=
    heckeTCuspNat_mem_cuspFormCharSpace 2 χ hp hT
  simp only [sumSq1, mul_apply_eq_comp]
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 χ _ hTT]
  exact Submodule.smul_mem _ _ hTT

/-- **`tr(⟨ℓ⟩⁻¹T_ℓ² | S₂(N, χ))`** for a Dirichlet character `χ` mod `N` and a prime `ℓ ∤ N`, with
`S₂(N, χ) = cuspFormCharSpace 2 χ` (forms on `Γ₁(N)` with `⟨d⟩ f = χ(d) f` for all `d`). -/
def traceChi (N : ℕ) [NeZero N] (ℓ : ℕ) [NeZero ℓ] (hp : ℓ.Prime) (h : ℓ.Coprime N)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  LinearMap.trace ℂ (cuspFormCharSpace 2 χ.toUnitHom)
    ((sumSq1 N ℓ h).restrict (sumSq1_mem ℓ hp h χ.toUnitHom))

/-! ### `T₂` on the products -/

/-- The `n`-th `q`-coefficient on `S₂(Γ₁(25))`. -/
def c1 (n : ℕ) : S1 25 →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G1
    (2 : ℤ)).comp CuspForm.toModularFormₗ)

theorem c1_apply (n : ℕ) (f : S1 25) : c1 n f = (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff n :=
  rfl

theorem c1_R (k : Fin 4) (n : ℕ) (hn : n < 76) : c1 n (R k) = toC20 (gdz20 (lp k) n) :=
  tab_P k n hn

/-- `a₁(T₂ f) = a₂(f)`. -/
theorem c1_T2 (f : S1 25) : c1 1 (heckeTCuspNat 2 2 f) = c1 2 f := by
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime (N := 25) 2
    Nat.prime_two f 1
  rw [c1_apply, c1_apply]
  exact he.trans (by norm_num)

theorem cop : Nat.Coprime 2 25 := by norm_num

/-- `T₂ P_k` is a multiple of `P_k`. -/
theorem T2_mem_span (k : Fin 4) : heckeTCuspNat 2 2 (R k) ∈ Submodule.span ℂ {R k} := by
  apply mem_span_R_of_diamond k
  · exact hecke_mem_range h1 h0 2 (R k) ⟨PC k, rfl⟩
  · have hc := LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 2 u2).eq (R k)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diamond2_R, map_smul] at hc
    exact hc.symm

/-- `a₁ · adj = 50` in `ℤ[ζ₂₀]`: the leading coefficients `a₁(P_k)` are nonzero. -/
def adj : Fin 4 → Z20 :=
  ![((1, 1, 0, 1), (-1, 0, 0, 0)), ((0, -1, -1, 0), (1, 0, 0, 0)),
    ((1, 1, 1, 0), (1, 0, 0, 0)), ((0, -1, 0, -1), (-1, 0, 0, 0))]

theorem adj_check : ∀ k : Fin 4, mul20 (gdz20 (lp k) 1) (adj k) = ((50, 0, 0, 0), 0) := by
  decide +kernel

/-- `χ(2)(2 + χ(2)² + χ(2)³) = 2z + z³ + z⁴`, `z = ζ^{ek k}`, in `ℤ[ζ₂₀]`. -/
def s20 (k : Fin 4) : Z20 :=
  zpw (ek k * 1) + zpw (ek k * 1) + zpw (ek k * 3) + zpw (ek k * 4)

/-- **`a₂(P_k)² = a₁(P_k)² · z(2 + z² + z³)`** in `ℤ[ζ₂₀]`. -/
theorem a2_check : ∀ k : Fin 4, mul20 (gdz20 (lp k) 2) (gdz20 (lp k) 2) =
    mul20 (mul20 (gdz20 (lp k) 1) (gdz20 (lp k) 1)) (s20 k) := by
  decide +kernel

theorem a1_ne (k : Fin 4) : toC20 (gdz20 (lp k) 1) ≠ 0 := by
  intro h
  have e := congrArg toC20 (adj_check k)
  rw [toC20_mul20, h, zero_mul, show (((50, 0, 0, 0), 0) : Z20) = ((50, 0, 0, 0), 0) from rfl,
    toC20_int] at e
  norm_num at e

theorem toC20_s20 (k : Fin 4) :
    toC20 (s20 k) = ζ5 ^ e5 k * (2 + (ζ5 ^ e5 k) ^ 2 + (ζ5 ^ e5 k) ^ 3) := by
  simp only [s20, toC20_add, ← ζ_pow, ζ_pow_ek]
  ring

/-- The eigenvalue `2 + z² + z³` of `⟨2⟩⁻¹T₂²` on `P_k`, `z = ζ₅^{e5 k}`. -/
def tk (k : Fin 4) : ℂ := 2 + (ζ5 ^ e5 k) ^ 2 + (ζ5 ^ e5 k) ^ 3

/-- **`⟨2⟩⁻¹T₂² P_k = (2 + z² + z³) P_k`.** -/
theorem sumSq1_R (k : Fin 4) : sumSq1 25 2 cop (R k) = tk k • R k := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (T2_mem_span k)
  -- `a · a₁ = a₂`
  have hc := congrArg (c1 1) ha
  rw [map_smul, c1_T2, c1_R k 1 (by norm_num), c1_R k 2 (by norm_num), smul_eq_mul] at hc
  -- `a² = z (2 + z² + z³)`
  have hsq : a ^ 2 = ζ5 ^ e5 k * tk k := by
    have e := congrArg toC20 (a2_check k)
    rw [toC20_mul20, toC20_mul20, toC20_mul20, toC20_s20, ← hc] at e
    have h1 := a1_ne k
    apply mul_left_cancel₀ (pow_ne_zero 2 h1)
    rw [tk]
    linear_combination e
  have hne : ζ5 ^ e5 k ≠ 0 := pow_ne_zero _ (ζ5_prim.ne_zero (by norm_num))
  have hu : (ZMod.unitOfCoprime 2 cop) = u2 := rfl
  simp only [sumSq1, mul_apply_eq_comp]
  rw [← ha, map_smul, ← ha, smul_smul, map_smul, hu, diamond2inv_R, smul_smul, ← sq, hsq,
    mul_comm (ζ5 ^ e5 k) (tk k), mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-! ### The trace on `S₂(25, χ)` -/

/-- **`tr(⟨2⟩⁻¹T₂² | S₂(25, χ)) = 2 + χ(2)² + χ(2)³`** for every Dirichlet character `χ` mod `25`
with `χ(2) = ζ₅^{e5 k}`. -/
theorem trace_S2 (χ : DirichletCharacter ℂ 25) (k : Fin 4) (h2 : χ 2 = ζ5 ^ e5 k) :
    traceChi 25 2 Nat.prime_two cop χ = 2 + χ 2 ^ 2 + χ 2 ^ 3 := by
  have hfin : Module.Finite ℂ (S2 χ) :=
    Module.finite_of_finrank_pos (by rw [finrank_S2 χ k h2]; norm_num)
  have hres : (sumSq1 25 2 cop).restrict (sumSq1_mem 2 Nat.prime_two cop χ.toUnitHom) =
      tk k • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨f, hf⟩
    apply Subtype.ext
    have hf' : f ∈ Submodule.span ℂ {R k} := S2_eq_span χ k h2 ▸ hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf'
    rw [LinearMap.coe_restrict_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_smul, map_smul, sumSq1_R, smul_comm]
  rw [traceChi, hres, map_smul, LinearMap.trace_id, finrank_S2 χ k h2, tk, h2]
  simp

/-! ### The scan's `S₂` for Table 1 row 3 -/

/-- `sumSqOp` on the basis `P_k` of `S₂(Γ_Δ(25))`. -/
theorem sumSqOp_PC (k : Fin 4) : sumSqOp h1 h0 2 cop (PC k) = tk k • PC k := by
  apply resH_injective h1
  rw [resH_sumSqOp, map_smul]
  exact sumSq1_R k

theorem sum_tk : ∑ k, tk k = 6 := by
  have h5 := ζ5_pow_five
  have hs := ζ5_sum
  simp only [Fin.sum_univ_four, tk, e5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (ζ5 ^ 3 + ζ5 ^ 2 * (ζ5 ^ 5 + 1) + 2 * ζ5 + ζ5 ^ 4) * h5 + 2 * hs

/-- **The scan's `S₂` at `N = 25`, `Δ = {1, 7, 18, 24}`:** `tr(⟨2⟩⁻¹T₂² | S₂(Γ_Δ(25))) = 6`,
with the library's `sumSqOp` (the `S_ℓ` of `RMScan.Prop41`). -/
theorem scan_trace_25 :
    LinearMap.trace ℂ (SH (gammaDelta 25 Da)) (sumSqOp h1 h0 2 cop) = 6 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ basisPC, Matrix.trace]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans sum_tk
  rw [Matrix.diag, LinearMap.toMatrix_apply, basisPC_apply, sumSqOp_PC, ← basisPC_apply,
    map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one]

end

end Paper60.SFTrace25

#print axioms Paper60.SFTrace25.resH_sumSqOp
#print axioms Paper60.SFTrace25.traceChi
#print axioms Paper60.SFTrace25.sumSq1_R
#print axioms Paper60.SFTrace25.trace_S2
#print axioms Paper60.SFTrace25.scan_trace_25
