import Mathlib
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
import TauCeti.NumberTheory.ModularForms.Petersson.Normal
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # Stage Trace105: the Hecke operator `T₁₁` on `S₂(Γ₀(105))`

Contents.

* `S` is the actual space `S₂(Γ₀(105))` of weight-two cusp forms, and `T` is the actual Hecke
  operator `T₁₁` on it. It is obtained by restricting Tau Ceti's `heckeTCuspNat 2 11` on
  `S₂(Γ₁(105))` to the image of `S₂(Γ₀(105))`. That image is exactly the subspace fixed by all
  diamond operators (`fixed_diamond_iff_mem_range`).
* `coeff_T_full`: `a_m(T₁₁ f) = a_{11m}(f) + [11 ∣ m] · 11 · a_{m/11}(f)`.
* `repr_eq_pivot`, `toMatrix_T_apply`: in any basis with echelon pivots, the matrix of `T₁₁` is
  read from Fourier coefficients.
* `cuspC`, `ambientT11`, `cuspT11`: Sage's sign-`+` modular-symbol witness, with
  `cuspC_mul_ambient` (`C * A = T * C`), `cuspC_pivot` (so `C` has rank 13) and
  `trace_cuspT11_sq` (`tr(T²) = 148`).
* `trace_T_sq_of_toMatrix_eq`: if some basis of `S` carries `T₁₁` to the transpose of the Sage
  matrix, then `tr(T₁₁² | S₂(Γ₀(105))) = 148`.
* `peterssonInnerCosets_T`: `T₁₁` is self-adjoint for the actual Petersson product on `S`.
  `re_trace_sq_restrict_le` is a general linear-algebra fact. Together they give
  `re_trace_T_sq_restrict_le`: `re tr(T₁₁² | W) ≤ re tr(T₁₁² | S)` for every `T₁₁`-stable `W ≤ S`.
* `le_re_trace_T_sq_of_subspace`, `lt_re_trace_T_sq_of_subspace`: if some `T₁₁`-stable subspace
  of `S` has a basis carrying `T₁₁` to the transpose of Sage's matrix, then
  `re tr(T₁₁² | S) ≥ 148 > 144`. This needs **no upper bound on `dim S`**.

The final endpoint `result` is **not** declared here. That would need explicit cusp forms in `S`
spanning a `T₁₁`-stable subspace with the Sage matrix (for the lower bound), or in addition
`dim S ≤ 13` (for the equality). See `HANDOFF.md`.
-/

namespace Paper60.IndependentWork.Trace105

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

/-- `Γ₀(105)` inside `GL₂(ℝ)`. -/
abbrev G0 : Subgroup (GL (Fin 2) ℝ) := (Gamma0 105).map (mapGL ℝ)
/-- `Γ₁(105)` inside `GL₂(ℝ)`. -/
abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 105).map (mapGL ℝ)

/-- The actual space `S₂(Γ₀(105))` (trivial character). -/
abbrev S := CuspForm G0 2
/-- The actual space `S₂(Γ₁(105))`. -/
abbrev S1 := CuspForm G1 2

theorem g1_le : G1 ≤ G0 := Subgroup.map_mono (Gamma1_le_Gamma0 105)

/-- Restriction `S₂(Γ₀(105)) → S₂(Γ₁(105))`, which is the identity on functions. -/
def restrictGammaOne : S →ₗ[ℂ] S1 where
  toFun := CuspForm.restrict g1_le
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictGammaOne_injective : Function.Injective restrictGammaOne :=
  CuspForm.restrict_injective g1_le

theorem coe_restrictGammaOne (f : S) : ⇑(restrictGammaOne f) = ⇑f := rfl

/-- The trivial-character comparison: a `Γ₁(105)` cusp form comes from `Γ₀(105)` exactly when
every diamond operator fixes it. -/
theorem fixed_diamond_iff_mem_range (f : S1) :
    (∀ d : (ZMod 105)ˣ, diamondOpCusp 2 d f = f) ↔ f ∈ LinearMap.range restrictGammaOne := by
  constructor
  · intro h
    let g : S := {
      toFun := f
      holo' := f.holo'
      slash_action_eq' := fun u hu ↦ by
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hu
        have he := congrArg (fun z : S1 ↦ (z : ℍ → ℂ))
          (h ((Gamma0Map 105).toHomUnits ⟨a, ha⟩))
        change ⇑(diamondOpCusp 2 ((Gamma0Map 105).toHomUnits ⟨a, ha⟩) f) = ⇑f at he
        rw [coe_diamondOpCusp 2 _ ⟨a, ha⟩ rfl] at he
        exact he
      zero_at_cusps' := fun {c} hc ↦ f.zero_at_cusps'
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G1).mpr
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z G0).mp hc)) }
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩ d
    obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d
    have he := g.slash_action_eq' (mapGL ℝ (b : SL(2, ℤ))) (Subgroup.mem_map_of_mem _ b.2)
    apply DFunLike.coe_injective
    rw [coe_diamondOpCusp 2 d b hb]
    exact he

/-- Tau Ceti's `T₁₁` on `S₂(Γ₁(105))`. -/
def T1 : Module.End ℂ S1 := heckeTCuspNat 2 11

theorem T1_mem_range (f : S1) (hm : f ∈ LinearMap.range restrictGammaOne) :
    T1 f ∈ LinearMap.range restrictGammaOne := by
  apply (fixed_diamond_iff_mem_range _).mp
  intro d
  have hf := (fixed_diamond_iff_mem_range _).mpr hm d
  have hc := LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 11 d).eq f
  change T1 (diamondOpCusp 2 d f) = diamondOpCusp 2 d (T1 f) at hc
  rw [hf] at hc
  exact hc.symm

private def r : S ≃ₗ[ℂ] LinearMap.range restrictGammaOne :=
  LinearEquiv.ofInjective restrictGammaOne restrictGammaOne_injective

/-- **The actual Hecke operator `T₁₁` on `S₂(Γ₀(105))`.** -/
def T : Module.End ℂ S :=
  r.symm.toLinearMap.comp ((T1.restrict T1_mem_range).comp r.toLinearMap)

/-- `T` is the restriction of Tau Ceti's `T₁₁` on `S₂(Γ₁(105))`. -/
theorem restrict_T (f : S) : restrictGammaOne (T f) = T1 (restrictGammaOne f) :=
  congrArg Subtype.val (r.apply_symm_apply ((T1.restrict T1_mem_range) (r f)))

/-- Forms from `Γ₀(105)` are fixed by the diamond operator at 11. -/
theorem diamond11_restrict (f : S) :
    diamondOpCuspNat 2 11 (restrictGammaOne f) = restrictGammaOne f := by
  have hc : Nat.Coprime 11 105 := by decide
  rw [diamondOpCuspNat_of_coprime 2 hc]
  exact (fixed_diamond_iff_mem_range _).mpr ⟨f, rfl⟩ _

/-- **Fourier coefficients of `T₁₁ f`** for `f ∈ S₂(Γ₀(105))`. -/
theorem coeff_T_full (f : S) (m : ℕ) :
    (qExpansion 1 (T f : ℍ → ℂ)).coeff m = (qExpansion 1 (f : ℍ → ℂ)).coeff (11 * m) +
      if 11 ∣ m then (11 : ℂ) * (qExpansion 1 (f : ℍ → ℂ)).coeff (m / 11) else 0 := by
  change (qExpansion 1 (restrictGammaOne (T f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (restrictGammaOne f : ℍ → ℂ)).coeff (11 * m) +
      if 11 ∣ m then (11 : ℂ) * (qExpansion 1 (restrictGammaOne f : ℍ → ℂ)).coeff (m / 11)
      else 0
  rw [restrict_T]
  have hp : Nat.Prime 11 := by norm_num
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (restrictGammaOne f) m
  rw [diamond11_restrict] at he
  norm_num [T1, heckeTCuspNat] at he ⊢
  exact he

/-- Below index 11 the action reads the coefficient at eleven times the index. -/
theorem coeff_T (f : S) {m : ℕ} (hm : 0 < m) (hm' : m < 11) :
    (qExpansion 1 (T f : ℍ → ℂ)).coeff m = (qExpansion 1 (f : ℍ → ℂ)).coeff (11 * m) := by
  have hndvd : ¬ 11 ∣ m := fun h ↦ (not_le_of_gt hm') (Nat.le_of_dvd hm h)
  simpa [hndvd] using coeff_T_full f m

/-- The `n`-th Fourier coefficient (at width one) as a linear functional on `S₂(Γ₀(105))`. -/
def coeffLinear (n : ℕ) : S →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp <|
    ((TauCeti.ModularForm.qExpansionLinearMap one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map 105) (2 : ℤ)).comp
      CuspForm.toModularFormₗ).comp restrictGammaOne

theorem coeffLinear_apply (n : ℕ) (f : S) :
    coeffLinear n f = (qExpansion 1 (f : ℍ → ℂ)).coeff n := by
  simp [coeffLinear]
  rfl

/-- In a basis of `S₂(Γ₀(105))` with echelon pivots, coordinates are pivot coefficients. -/
theorem repr_eq_pivot {n : ℕ} (b : Module.Basis (Fin n) ℂ S) (pivot : Fin n → ℕ)
    (hb : ∀ i j, (qExpansion 1 (b j : ℍ → ℂ)).coeff (pivot i) = if j = i then 1 else 0)
    (f : S) (i : Fin n) :
    b.repr f i = (qExpansion 1 (f : ℍ → ℂ)).coeff (pivot i) := by
  have he := congrArg (coeffLinear (pivot i)) (b.sum_repr f)
  simp only [map_sum, map_smul, coeffLinear_apply, hb, smul_eq_mul] at he
  simpa using he

/-- The matrix of the actual `T₁₁` in an echelon basis, read from Fourier coefficients. -/
theorem toMatrix_T_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ S) (pivot : Fin n → ℕ)
    (hb : ∀ i j, (qExpansion 1 (b j : ℍ → ℂ)).coeff (pivot i) = if j = i then 1 else 0)
    (i j : Fin n) :
    LinearMap.toMatrix b b T i j =
      (qExpansion 1 (b j : ℍ → ℂ)).coeff (11 * pivot i) +
        if 11 ∣ pivot i then (11 : ℂ) * (qExpansion 1 (b j : ℍ → ℂ)).coeff (pivot i / 11)
        else 0 := by
  rw [LinearMap.toMatrix_apply, repr_eq_pivot b pivot hb, coeff_T_full]

/-! ## Sage's sign-`+` modular-symbol witness (row-vector convention) -/

/-- Ambient `T₁₁` on the 20-dimensional plus modular symbols of level 105. -/
def ambientT11 : Matrix (Fin 20) (Fin 20) ℤ := !![
  12,4,2,0,-6,4,-4,4,2,-4,-6,0,0,-4,4,2,-2,0,-4,4;
  0,-1,3,0,1,-1,5,-2,-5,4,-2,-2,1,-1,2,3,-4,1,-4,4;
  0,3,2,0,1,1,-1,3,-3,-2,0,2,-2,-2,2,3,-3,0,0,0;
  0,0,2,4,1,0,1,1,-3,-2,2,0,2,-1,-1,1,-2,1,-1,1;
  0,0,3,2,1,-1,0,1,-3,-1,1,1,1,-3,1,2,-3,1,-1,1;
  0,1,1,0,-1,1,-1,4,3,0,2,2,1,-3,0,1,-2,1,0,0;
  0,4,0,0,0,4,6,0,0,3,0,0,-2,1,1,-3,4,-1,1,-1;
  0,2,1,1,0,5,1,2,1,0,3,2,0,0,-2,-2,3,-1,3,-3;
  0,-1,-2,-1,-1,3,1,1,4,1,2,1,-1,0,0,-2,3,-1,1,-1;
  0,-1,2,-2,-1,-1,3,1,1,6,-2,0,2,-4,2,3,-3,0,-4,4;
  0,1,0,-1,3,3,-1,1,4,0,2,3,1,-3,-1,-1,-1,2,0,0;
  0,2,1,0,-2,4,0,1,0,-1,0,0,3,4,5,1,1,-2,1,-1;
  0,0,-1,1,0,1,-1,0,-1,2,1,4,4,2,2,0,1,-1,1,-1;
  0,2,0,0,-2,2,0,-2,-2,-2,-2,0,2,6,4,0,2,-2,0,0;
  0,3,-1,-1,2,4,1,-2,1,-2,1,4,2,3,3,-2,2,0,2,-2;
  0,-2,2,2,-2,-2,-2,2,0,1,-2,0,2,-3,1,7,0,5,-3,3;
  0,-2,-2,0,-2,-2,0,0,2,2,-2,0,0,0,0,4,4,4,0,0;
  0,5,-2,0,1,5,1,-1,-1,-4,2,0,0,2,-2,1,5,6,2,-2;
  0,-3,-1,1,-1,-2,0,1,-2,-2,1,4,-2,-4,2,3,-2,-1,7,5;
  0,-4,0,0,-2,-4,4,-2,-2,4,-2,0,-2,-2,4,6,-4,-2,4,8]

/-- Rows: Sage's basis of the cuspidal plus subspace, in ambient Manin coordinates. -/
def cuspC : Matrix (Fin 13) (Fin 20) ℤ := !![
  0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1;
  0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0;
  0,0,0,0,0,1,0,0,0,0,0,0,0,1,-1,0,0,0,0,0;
  0,0,0,0,0,0,1,0,0,0,0,0,0,1,-1,0,0,0,1,-1;
  0,0,0,0,0,0,0,1,0,0,0,0,0,1,-1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,1,-1,0,-1,1,0,0;
  0,0,0,0,0,0,0,0,0,1,0,0,0,1,-1,0,0,0,1,-1;
  0,0,0,0,0,0,0,0,0,0,1,0,0,1,-1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0]

/-- Sage's `T₁₁` on the 13-dimensional cuspidal plus subspace (row-vector convention). -/
def cuspT11 : Matrix (Fin 13) (Fin 13) ℤ := !![
  -7,2,1,-1,-6,0,2,-2,4,-3,2,1,3;
  -4,2,0,-2,-6,-2,4,0,4,-4,2,-2,6;
  -7,2,4,-2,-7,0,2,0,4,-2,0,2,4;
  -7,3,2,-2,-8,-1,2,0,5,-3,1,1,5;
  0,2,1,-5,-1,-2,4,0,0,-1,-2,1,3;
  4,0,2,-3,4,1,3,-3,-3,0,0,-2,-4;
  1,2,2,-4,3,0,2,-2,0,0,-2,0,0;
  5,-1,0,-2,8,1,0,-2,-5,3,-3,-1,-3;
  -1,2,0,-4,-1,-2,4,-2,0,-2,0,2,2;
  0,1,0,-1,1,-2,1,1,0,-1,-1,1,1;
  -1,2,1,-4,0,-1,3,-1,1,-1,-4,1,3;
  -3,0,2,-2,-3,-2,2,-2,4,0,0,2,2;
  -7,4,2,-3,-7,-3,3,1,5,-4,0,2,6]

/-- The cuspidal rows span a `T₁₁`-stable subspace, with induced matrix `cuspT11`. -/
theorem cuspC_mul_ambient : cuspC * ambientT11 = cuspT11 * cuspC := by
  decide +kernel

/-- Columns `1, …, 12, 15` of `cuspC` form the identity, so `cuspC` has rank 13. -/
def cuspPivot : Fin 13 → Fin 20 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15]

theorem cuspC_pivot : cuspC.submatrix id cuspPivot = 1 := by
  decide +kernel

/-- **The arithmetic witness:** `tr(T₁₁²) = 148` on Sage's cuspidal plus matrix. -/
theorem trace_cuspT11_sq : (cuspT11 * cuspT11).trace = 148 := by
  decide +kernel

/-- Consistency with PARI: `tr(T₁₁²) - 11 · 13 = 5 = tr(T₁₂₁)`. -/
theorem trace_cuspT11_sq_sub : (cuspT11 * cuspT11).trace - 11 * 13 = 5 := by
  rw [trace_cuspT11_sq]; norm_num

/-! ## Transfer from a matrix identification to the actual space -/

/-- If `T₁₁` on `S₂(Γ₀(105))` has matrix `M` in some basis, then
`tr(T₁₁²) = tr(M²)`. -/
theorem trace_T_sq_of_toMatrix {n : ℕ} (b : Module.Basis (Fin n) ℂ S)
    (M : Matrix (Fin n) (Fin n) ℤ) (h : LinearMap.toMatrix b b T = M.map (Int.cast : ℤ → ℂ)) :
    LinearMap.trace ℂ S (T * T) = ((M * M).trace : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul, h]
  have hm : M.map (Int.cast : ℤ → ℂ) * M.map Int.cast = (M * M).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [hm, Matrix.trace, Matrix.trace]
  simp

/-- **The residual comparison, stated precisely.** If some basis of the actual
`S₂(Γ₀(105))` carries the actual `T₁₁` to the transpose of Sage's cuspidal plus matrix (the
transpose accounts for Sage's row-vector convention), then `tr(T₁₁² | S₂(Γ₀(105))) = 148`. -/
theorem trace_T_sq_of_toMatrix_eq (b : Module.Basis (Fin 13) ℂ S)
    (h : LinearMap.toMatrix b b T = Matrix.transpose (cuspT11.map (Int.cast : ℤ → ℂ))) :
    LinearMap.trace ℂ S (T * T) = 148 := by
  have h' : LinearMap.toMatrix b b T = (Matrix.transpose cuspT11).map (Int.cast : ℤ → ℂ) := by
    rw [h, Matrix.transpose_map]
  rw [trace_T_sq_of_toMatrix b _ h', ← Matrix.transpose_mul, Matrix.trace_transpose,
    trace_cuspT11_sq]
  norm_num

/-! ## Petersson positivity: monotonicity of `tr(T²)` under restriction

Since `T₁₁` is Petersson-self-adjoint on `S₂(Γ₀(105))`, the trace of `T₁₁²` on any
`T₁₁`-stable subspace is at most its trace on the whole space. A lower bound for the actual
trace therefore needs only an explicit stable subspace, and no upper bound on `dim S`. -/

/-- **Linear algebra.** On a finite-dimensional complex inner product space, if `A` is
symmetric and `W` is `A`-stable, then `re tr(A² | W) ≤ re tr(A²)`. -/
theorem re_trace_sq_restrict_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (W : Submodule ℂ E)
    (hW : ∀ x ∈ W, A x ∈ W) :
    (LinearMap.trace ℂ W (A.restrict hW * A.restrict hW)).re ≤
      (LinearMap.trace ℂ E (A * A)).re := by
  set g : E →ₗ[ℂ] W := (W.orthogonalProjectionOnto : E →L[ℂ] W).toLinearMap with hg
  set f : W →ₗ[ℂ] E := W.subtype with hf
  have hgf : g ∘ₗ f = LinearMap.id := by
    ext w
    simp [hg, hf, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have h1 : A.restrict hW * A.restrict hW = g ∘ₗ ((A * A) ∘ₗ f) := by
    ext w
    have hm : A (A w) ∈ W := hW _ (hW _ w.2)
    have he : g (A (A w)) = ⟨A (A w), hm⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A (A w), hm⟩
    change A (A w) = (g (A (A w)) : E)
    rw [he]
  have hPP : (f ∘ₗ g) * (f ∘ₗ g) = f ∘ₗ g := by
    apply LinearMap.ext
    intro x
    change f (g (f (g x))) = f (g x)
    rw [show g (f (g x)) = g x from LinearMap.congr_fun hgf (g x)]
  set Q : E →ₗ[ℂ] E := 1 - f ∘ₗ g with hQ
  have hQQ : Q * Q = Q := by
    rw [hQ, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPP]
    abel
  have hfg (x : E) : f (g x) = W.starProjection x := by
    rw [Submodule.starProjection_apply]; rfl
  have hQs : Q.IsSymmetric := by
    intro x y
    have hP := W.starProjection_isSymmetric x y
    simp only [ContinuousLinearMap.coe_coe] at hP
    simp only [hQ, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply, hfg,
      inner_sub_left, inner_sub_right, hP]
  have hsplit : A * A = (A * A) * (f ∘ₗ g) + (A * A) * Q := by
    rw [hQ, mul_sub, mul_one]; abel
  have htr : LinearMap.trace ℂ E (A * A) =
      LinearMap.trace ℂ W (A.restrict hW * A.restrict hW) +
        LinearMap.trace ℂ E (Q * (A * A) * Q) := by
    conv_lhs => rw [hsplit]
    rw [map_add, h1, LinearMap.trace_comp_comm', ← hQQ, ← mul_assoc,
      LinearMap.trace_mul_comm ℂ (A * A * Q) Q, hQQ, ← mul_assoc]
    rfl
  have hpos : 0 ≤ (LinearMap.trace ℂ E (Q * (A * A) * Q)).re := by
    let b := stdOrthonormalBasis ℂ E
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have he : inner ℂ (b i) ((Q * (A * A) * Q) (b i)) = inner ℂ (A (Q (b i))) (A (Q (b i))) := by
      simp only [mul_apply_eq_comp]
      rw [← hQs, hA]
    rw [he]
    exact inner_self_nonneg (𝕜 := ℂ)
  rw [htr, Complex.add_re]
  linarith

/-- The Petersson product on `S₂(Γ₀(105))`, from Tau Ceti's coset Petersson pairing. -/
abbrev petCore : InnerProductSpace.Core ℂ S :=
  CuspForm.peterssonInnerCosetsCore (Γ := Gamma0 105) (k := 2)

theorem relIndex_ne_zero :
    ((Gamma1 105).withCenter.relIndex (Gamma0 105).withCenter : ℂ) ≠ 0 := by
  have : (Gamma1 105).withCenter.FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1 105).le_withCenter
  have hle : (Gamma1 105).withCenter ≤ (Gamma0 105).withCenter :=
    Subgroup.withCenter_le_iff.mpr
      ⟨(Gamma1_le_Gamma0 105).trans (Gamma0 105).le_withCenter, (Gamma0 105).center_le_withCenter⟩
  have hm := Subgroup.relIndex_mul_index hle
  have hi : (Gamma1 105).withCenter.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  exact_mod_cast fun h0 ↦ hi (by rw [← hm, h0, zero_mul])

/-- **`T₁₁` is Petersson-self-adjoint on `S₂(Γ₀(105))`.** -/
theorem peterssonInnerCosets_T (f g : S) :
    CuspForm.peterssonInnerCosets (T f) g = CuspForm.peterssonInnerCosets f (T g) := by
  have hc := relIndex_ne_zero
  have hn : Nat.Coprime 11 105 := by decide
  have h1 := CuspForm.peterssonInnerCosets_restrict_restrict (Γ := Gamma0 105) (Γ' := Gamma1 105)
    (k := 2) g1_le (T f) g
  have h2 := CuspForm.peterssonInnerCosets_restrict_restrict (Γ := Gamma0 105) (Γ' := Gamma1 105)
    (k := 2) g1_le f (T g)
  have hT := HeckeRing.GL2.peterssonInnerCosets_heckeTCuspNat_right (N := 105) (n := 11) 2 hn
    (restrictGammaOne f) (restrictGammaOne g)
  change CuspForm.peterssonInnerCosets (restrictGammaOne f) (T1 (restrictGammaOne g)) =
    CuspForm.peterssonInnerCosets (diamondOpCusp 2 (ZMod.unitOfCoprime 11 hn)⁻¹
      (T1 (restrictGammaOne f))) (restrictGammaOne g) at hT
  rw [← restrict_T, ← restrict_T,
    (fixed_diamond_iff_mem_range _).mpr ⟨T f, rfl⟩] at hT
  change CuspForm.peterssonInnerCosets (restrictGammaOne (T f)) (restrictGammaOne g) = _ at h1
  change CuspForm.peterssonInnerCosets (restrictGammaOne f) (restrictGammaOne (T g)) = _ at h2
  apply mul_left_cancel₀ hc
  rw [← h1, ← h2, hT]

/-- **Petersson monotonicity on the actual space.** For every `T₁₁`-stable subspace `W` of
`S₂(Γ₀(105))`, `re tr(T₁₁² | W) ≤ re tr(T₁₁² | S₂(Γ₀(105)))`. -/
theorem re_trace_T_sq_restrict_le (W : Submodule ℂ S) (hW : ∀ f ∈ W, T f ∈ W) :
    (LinearMap.trace ℂ W (T.restrict hW * T.restrict hW)).re ≤
      (LinearMap.trace ℂ S (T * T)).re := by
  let _ : NormedAddCommGroup S := @InnerProductSpace.Core.toNormedAddCommGroup ℂ S _ _ _ petCore
  let _ : InnerProductSpace ℂ S := InnerProductSpace.ofCore petCore.toCore
  exact re_trace_sq_restrict_le T (fun f g ↦ peterssonInnerCosets_T f g) W hW

/-- The trace of a square in a basis carrying the operator to an integer matrix. -/
theorem trace_sq_of_toMatrix {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (A : Module.End ℂ V) (M : Matrix (Fin n) (Fin n) ℤ)
    (h : LinearMap.toMatrix b b A = M.map (Int.cast : ℤ → ℂ)) :
    LinearMap.trace ℂ V (A * A) = ((M * M).trace : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul, h]
  have hm : M.map (Int.cast : ℤ → ℂ) * M.map Int.cast = (M * M).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [hm, Matrix.trace, Matrix.trace]
  simp

/-- **Conditional lower bound on the actual space.** If some `T₁₁`-stable subspace of
`S₂(Γ₀(105))` has a basis carrying `T₁₁` to the transpose of Sage's cuspidal plus matrix, then
`re tr(T₁₁² | S₂(Γ₀(105))) ≥ 148 > 144`. No upper bound on `dim S₂(Γ₀(105))` is needed. -/
theorem le_re_trace_T_sq_of_subspace (W : Submodule ℂ S) (hW : ∀ f ∈ W, T f ∈ W)
    (b : Module.Basis (Fin 13) ℂ W)
    (h : LinearMap.toMatrix b b (T.restrict hW) =
      Matrix.transpose (cuspT11.map (Int.cast : ℤ → ℂ))) :
    148 ≤ (LinearMap.trace ℂ S (T * T)).re := by
  have h' : LinearMap.toMatrix b b (T.restrict hW) =
      (Matrix.transpose cuspT11).map (Int.cast : ℤ → ℂ) := by
    rw [h, Matrix.transpose_map]
  have hW148 := trace_sq_of_toMatrix b _ _ h'
  rw [← Matrix.transpose_mul, Matrix.trace_transpose, trace_cuspT11_sq] at hW148
  have := re_trace_T_sq_restrict_le W hW
  rw [hW148] at this
  simpa using this

/-- The same, in the form `144 < tr`. -/
theorem lt_re_trace_T_sq_of_subspace (W : Submodule ℂ S) (hW : ∀ f ∈ W, T f ∈ W)
    (b : Module.Basis (Fin 13) ℂ W)
    (h : LinearMap.toMatrix b b (T.restrict hW) =
      Matrix.transpose (cuspT11.map (Int.cast : ℤ → ℂ))) :
    144 < (LinearMap.trace ℂ S (T * T)).re :=
  lt_of_lt_of_le (by norm_num) (le_re_trace_T_sq_of_subspace W hW b h)

end
end Paper60.IndependentWork.Trace105
