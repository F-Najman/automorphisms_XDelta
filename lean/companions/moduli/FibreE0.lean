import FibreE1728

/-!
# The fibre over `j = 0`: model with good reduction and reduction of torsion

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item E4 of
`queue/HANDOFF.md`.

Over `L = ℚbar(X)(E[M], w)` with `w⁶ = X`, the variable change `⟨w, -m²/12, -m/2, m³/24⟩`
(`m = w⁶ - 1728`) carries the generic curve `ofJNe0Or1728 X` to the integral short model
`Y² = X³ - (w² m³/48)·X + m⁵/864` (`model0_eq`). At a place `W₀` over `j = 0` it has good
reduction `E^ex_0 : Y² = X³ - 2·1728⁴` (`j = 0`). `exists_red0`: reduction on torsion, injective on
`M`-torsion, with explicit coordinates. Galois helpers (`sigma_fix_KgenG`, `sigmaBG`,
`evalAt_sigmaG`, `algEquiv_eq_of_genG`) are stated for any radical polynomial `p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

/-- `T⁶ - X`. -/
def p0 : Polynomial Kgen := Polynomial.X ^ 6 - Polynomial.C RatFunc.X

theorem p0_ne_zero : p0 ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [p0, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero]
    at this
  norm_num at this

/-- The reduced model `E^ex_0 : Y² = X³ - 2·1728⁴` over `ℚbar`. -/
def Eex0 : WeierstrassCurve ℚbar := ⟨0, 0, 0, 0, -2 * 1728 ^ 4⟩

theorem Eex0_Δ : Eex0.Δ ≠ 0 := by
  simp only [Eex0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

variable (M : ℕ) [NeZero M]

theorem exists_w0 : ∃ w : MR M p0, w ^ 6 = tR M p0 := by
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 6 - Polynomial.C (algebraMap Kgen Ogen RatFunc.X) : Polynomial Ogen)
    (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hw₀
  have hmem : w₀ ∈ p0.rootSet Ogen := by
    rw [Polynomial.mem_rootSet]
    refine ⟨p0_ne_zero, ?_⟩
    simp only [p0, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact hw₀
  refine ⟨⟨w₀, rootSet_subset_fieldMR M _ hmem⟩, Subtype.ext ?_⟩
  show w₀ ^ 6 = algebraMap Kgen Ogen RatFunc.X
  exact sub_eq_zero.1 hw₀

section GaloisG

variable {M} {p : Polynomial Kgen}

local notation "KtG" => IntermediateField.adjoin ℚbar ({tR M p} : Set (MR M p))

theorem sigma_fix_KgenG (σ : MR M p ≃ₐ[KtG] MR M p) (r : Kgen) :
    σ (algebraMap Kgen (MR M p) r) = algebraMap Kgen (MR M p) r := by
  have hmem : algebraMap Kgen (MR M p) r ∈ (KtG : IntermediateField ℚbar (MR M p)) := by
    rw [adjoin_tR_eq]
    exact ⟨r, rfl⟩
  exact σ.commutes ⟨_, hmem⟩

theorem algebraMap_BaseJ_MRG (b : BaseJ) :
    algebraMap BaseJ (MR M p) b = algebraMap Kgen (MR M p) (b : Kgen) :=
  Subtype.ext (IsScalarTower.algebraMap_apply BaseJ Kgen Ogen b)

def sigmaBG (σ : MR M p ≃ₐ[KtG] MR M p) : MR M p →ₐ[BaseJ] MR M p :=
  { σ.toRingEquiv.toRingHom with
    commutes' := fun b => by
      show σ (algebraMap BaseJ _ b) = algebraMap BaseJ _ b
      rw [algebraMap_BaseJ_MRG]
      exact sigma_fix_KgenG σ _ }

theorem evalAt_sigmaG (W₀ : Place ℚbar (MR M p)) (hrat : W₀.IsRational)
    (σ : MR M p ≃ₐ[KtG] MR M p)
    (hσ : SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀) {z : MR M p}
    (hz : z ∈ W₀.toValuationSubring) :
    σ z ∈ W₀.toValuationSubring ∧ W₀.evalAt (σ z) = W₀.evalAt z := by
  obtain ⟨hmem, hval⟩ := evalAt_semilinear_smul (SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar))
    W₀ hrat hz
  rw [hσ] at hmem hval
  rw [SemilinearAut.baseAut_ofAlgAut] at hval
  exact ⟨hmem, hval⟩

theorem algEquiv_eq_of_genG (σ τ : MR M p ≃ₐ[KtG] MR M p)
    (hgen : ∀ z (hz : z ∈ torsCoords M ∪ p.rootSet Ogen),
      σ ⟨z, IntermediateField.subset_adjoin _ _ hz⟩ = τ ⟨z, IntermediateField.subset_adjoin _ _ hz⟩) :
    σ = τ := by
  ext ⟨z, hz⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact congrArg Subtype.val (hgen x hx)
  | algebraMap r =>
    have h1 := sigma_fix_KgenG σ r
    have h2 := sigma_fix_KgenG τ r
    exact congrArg Subtype.val (h1.trans h2.symm)
  | add x y hx hy ihx ihy =>
    have hxy : (⟨x + y, add_mem hx hy⟩ : MR M p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hxy, map_add, map_add]
    exact congrArg₂ (· + ·) (Subtype.ext ihx) (Subtype.ext ihy) ▸ rfl
  | inv x hx ihx =>
    have hx' : (⟨x⁻¹, inv_mem hx⟩ : MR M p) = (⟨x, hx⟩ : MR M p)⁻¹ := rfl
    rw [hx', map_inv₀, map_inv₀]
    exact congrArg (fun t : MR M p => ((t⁻¹ : MR M p) : Ogen)) (Subtype.ext ihx)
  | mul x y hx hy ihx ihy =>
    have hxy : (⟨x * y, mul_mem hx hy⟩ : MR M p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [hxy, map_mul, map_mul]
    exact congrArg₂ (fun a b : MR M p => ((a * b : MR M p) : Ogen))
      (Subtype.ext ihx) (Subtype.ext ihy)

end GaloisG

section Model

variable {M} (w : MR M p0) (hw : w ^ 6 = tR M p0)

include hw in
theorem w0_ne_zero : w ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by norm_num)] at hw
  have h1 : algebraMap Kgen (MR M p0) RatFunc.X = algebraMap Kgen (MR M p0) 0 := by
    rw [map_zero]
    exact hw.symm
  exact RatFunc.X_ne_zero ((algebraMap Kgen (MR M p0)).injective h1)

/-- The variable change `⟨w, -m²/12, -m/2, m³/24⟩`, `m = w⁶ - 1728`. -/
def vc0 (hw0 : w ≠ 0) : VariableChange (MR M p0) :=
  ⟨Units.mk0 w hw0, -(w ^ 6 - 1728) ^ 2 / 12, -(w ^ 6 - 1728) / 2, (w ^ 6 - 1728) ^ 3 / 24⟩

/-- The integral short model over `L`. -/
def model0 : WeierstrassCurve (MR M p0) :=
  ⟨0, 0, 0, -(w ^ 2 * (w ^ 6 - 1728) ^ 3) / 48, (w ^ 6 - 1728) ^ 5 / 864⟩

open scoped Classical in
include hw in
theorem model0_eq (hw0 : w ≠ 0) :
    vc0 w hw0 • genericCurve.baseChange (MR M p0) = model0 w := by
  rw [genericCurve_baseChange_eq, algebraMap_jVariable_MR, ← hw]
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · simp only [variableChange_a₁, vc0, model0, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    ring
  · simp only [variableChange_a₂, vc0, model0, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    ring
  · simp only [variableChange_a₃, vc0, model0, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    ring
  · simp only [variableChange_a₄, vc0, model0, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    have hw4 : w⁻¹ ^ 4 * w ^ 4 = 1 := by
      rw [inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hw0)
    linear_combination (-(w ^ 2 * (w ^ 6 - 1728) ^ 3) / 48) * hw4
  · simp only [variableChange_a₆, vc0, model0, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    have hw6 : w⁻¹ ^ 6 * w ^ 6 = 1 := by
      rw [inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hw0)
    linear_combination ((w ^ 6 - 1728) ^ 5 / 864) * hw6

end Model

section Red

variable {M} (w : MR M p0) (hw : w ^ 6 = tR M p0)

include hw in
theorem w0_mem {W₀ : Place ℚbar (MR M p0)}
    (hW₀ : 0 < W₀.ord (tR M p0 - algebraMap ℚbar (MR M p0) 0)) :
    ∃ hwA : w ∈ W₀.toValuationSubring,
      (⟨w, hwA⟩ : W₀.toValuationSubring) ∈ maximalIdeal W₀.toValuationSubring := by
  have h6 : W₀.ord (w ^ 6) = 6 * W₀.ord w := by
    have := Place.ord_zpow W₀ w 6
    simpa using this
  rw [map_zero, sub_zero, ← hw, h6] at hW₀
  exact Place.mem_and_maximal_of_ord_pos W₀ (by omega)

open scoped Classical in
include hw in
/-- **Reduction at a place over `j = 0`.** -/
theorem exists_red0 (hw0 : w ≠ 0) (W₀ : Place ℚbar (MR M p0))
    (hW₀ : 0 < W₀.ord (tR M p0 - algebraMap ℚbar (MR M p0) 0)) :
    ∃ Red : (genericCurve.baseChange (MR M p0)).toAffine.Point →+
        (Eex0.baseChange ℚbar).toAffine.Point,
      (∀ P Q, M • P = 0 → M • Q = 0 → Red P = Red Q → P = Q) ∧
      ∀ (x y : MR M p0) (h : (genericCurve.baseChange (MR M p0)).toAffine.Nonsingular x y),
        M • (Point.some x y h : (genericCurve.baseChange (MR M p0)).toAffine.Point) = 0 →
        ∃ (hx : vcXInv (vc0 w hw0) x ∈ W₀.toValuationSubring)
          (hy : vcYInv (vc0 w hw0) x y ∈ W₀.toValuationSubring)
          (h' : (Eex0.baseChange ℚbar).toAffine.Nonsingular
            (W₀.evalAt (vcXInv (vc0 w hw0) x)) (W₀.evalAt (vcYInv (vc0 w hw0) x y))),
          Red (.some x y h) = .some (W₀.evalAt (vcXInv (vc0 w hw0) x))
            (W₀.evalAt (vcYInv (vc0 w hw0) x y)) h' := by
  set A := W₀.toValuationSubring with hA
  set C := vc0 w hw0 with hC
  obtain ⟨hwA, hwmax⟩ := w0_mem w hw hW₀
  let wA : A := ⟨w, hwA⟩
  have hres_w : residue A wA = 0 := (residue_eq_zero_iff _).2 hwmax
  let c48 : A := algebraMap ℚbar A (1 / 48)
  let c864 : A := algebraMap ℚbar A (1 / 864)
  let WA : WeierstrassCurve A :=
    ⟨0, 0, 0, -(wA ^ 2 * (wA ^ 6 - 1728) ^ 3) * c48, (wA ^ 6 - 1728) ^ 5 * c864⟩
  have hc48 : ((c48 : A) : MR M p0) = 1 / 48 := by
    show algebraMap ℚbar (MR M p0) (1 / 48) = 1 / 48
    rw [map_div₀, map_one, map_ofNat]
  have hc864 : ((c864 : A) : MR M p0) = 1 / 864 := by
    show algebraMap ℚbar (MR M p0) (1 / 864) = 1 / 864
    rw [map_div₀, map_one, map_ofNat]
  have hWsub : C • genericCurve.baseChange (MR M p0) = WA.map A.subtype := by
    rw [model0_eq w hw hw0]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [model0, WA]
    · simp [model0, WA]
    · simp [model0, WA]
    · show -(w ^ 2 * (w ^ 6 - 1728) ^ 3) / 48 =
        A.subtype (-(wA ^ 2 * (wA ^ 6 - 1728) ^ 3) * c48)
      rw [map_mul, map_neg, map_mul, map_pow, map_pow, map_sub, map_pow, map_ofNat]
      show _ = -(w ^ 2 * (w ^ 6 - 1728) ^ 3) * ((c48 : A) : MR M p0)
      rw [hc48]
      ring
    · show (w ^ 6 - 1728) ^ 5 / 864 = A.subtype ((wA ^ 6 - 1728) ^ 5 * c864)
      rw [map_mul, map_pow, map_sub, map_pow, map_ofNat]
      show _ = (w ^ 6 - 1728) ^ 5 * ((c864 : A) : MR M p0)
      rw [hc864]
      ring
  have hrc : ∀ c : ℚbar, residue A (algebraMap ℚbar A c) = algebraMap ℚbar (ResidueField A) c :=
    fun c => rfl
  have hWres : WA.map (residue A) = Eex0.baseChange (ResidueField A) := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [WA, Eex0]
    · simp [WA, Eex0]
    · simp [WA, Eex0]
    · show residue A (-(wA ^ 2 * (wA ^ 6 - 1728) ^ 3) * c48) = algebraMap ℚbar (ResidueField A) 0
      rw [map_mul, map_neg, map_mul, map_pow, hres_w, zero_pow (by norm_num), zero_mul, neg_zero,
        zero_mul, map_zero]
    · show residue A ((wA ^ 6 - 1728) ^ 5 * c864) =
        algebraMap ℚbar (ResidueField A) (-2 * 1728 ^ 4)
      rw [map_mul, map_pow, map_sub, map_pow, hres_w, hrc, map_ofNat,
        ← map_ofNat (algebraMap ℚbar (ResidueField A)) 1728, zero_pow (by norm_num), zero_sub,
        ← map_neg, ← map_pow, ← map_mul]
      norm_num
  have hinj : Function.Injective (algebraMap ℚbar (ResidueField A)) :=
    (algebraMap ℚbar (ResidueField A)).injective
  have hΔ : (WA.map (residue A)).Δ ≠ 0 := by
    rw [hWres]
    change (Eex0.map (algebraMap ℚbar (ResidueField A))).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ hinj).2 Eex0_Δ
  have hN : ((M : ℕ) : ResidueField A) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚbar (ResidueField A))]
    exact (map_ne_zero_iff _ hinj).2 (Nat.cast_ne_zero.2 (NeZero.ne M))
  obtain ⟨e₁, he₁, -, -⟩ := exists_pointEquiv_orbitPolyW M ⊤ hWsub
  obtain ⟨e₂, he₂, -, -⟩ := exists_pointEquiv_orbitPolyW M ⊤ hWres
  have hbij : Function.Bijective (algebraMap ℚbar (ResidueField A)) :=
    ⟨hinj, placeR_isRational M p0 W₀⟩
  let τ : ResidueField A ≃ₐ[ℚbar] ℚbar :=
    (AlgEquiv.ofBijective (Algebra.ofId ℚbar (ResidueField A)) hbij).symm
  have hτ : ∀ z, W₀.residueInv z = τ z := by
    intro z
    apply hinj
    rw [W₀.algebraMap_residueInv (placeR_isRational M p0 W₀) z]
    exact ((AlgEquiv.ofBijective (Algebra.ofId ℚbar (ResidueField A)) hbij).apply_symm_apply z).symm
  let Ψ₀ : (genericCurve.baseChange (MR M p0)).toAffine.Point →+
      (C • genericCurve.baseChange (MR M p0)).toAffine.Point :=
    { toFun := Point.vcInvFun C (genericCurve.baseChange (MR M p0)).toAffine
      map_zero' := rfl
      map_add' := Point.vcInvFun_add C _ }
  have hΨ₀inj : Function.Injective Ψ₀ :=
    (Point.vcFun_rightInverse (C := C)
      (W := (genericCurve.baseChange (MR M p0)).toAffine)).injective
  let Red : (genericCurve.baseChange (MR M p0)).toAffine.Point →+
      (Eex0.baseChange ℚbar).toAffine.Point :=
    (Point.map (τ : ResidueField A →ₐ[ℚbar] ℚbar)).comp
      (e₂.toAddMonoidHom.comp ((reduceHom hΔ).comp (e₁.toAddMonoidHom.comp Ψ₀)))
  refine ⟨Red, ?_, ?_⟩
  · intro P Q hP hQ hPQ
    have h1 : e₂ (reduceHom hΔ (e₁ (Ψ₀ P))) = e₂ (reduceHom hΔ (e₁ (Ψ₀ Q))) :=
      Point.map_injective _ hPQ
    have h2 := e₂.injective h1
    have h3 := P2MW.S_WeierstrassCurve_eq_of_reduceHom_eq_of_nsmul_eq_zero.solution hΔ hN
      (by rw [← map_nsmul, ← map_nsmul, hP, map_zero, map_zero])
      (by rw [← map_nsmul, ← map_nsmul, hQ, map_zero, map_zero]) h2
    exact hΨ₀inj (e₁.injective h3)
  · intro x y h hPt
    have hΨ : Ψ₀ (.some x y h) = .some (vcXInv C x) (vcYInv C x y)
        ((nonsingular_variableChange_iff (vcXInv C x) (vcYInv C x y)).mpr
          (by rwa [vcX_vcXInv, vcY_vcYInv])) := rfl
    obtain ⟨h₁, hh₁⟩ := he₁ _ _ ((nonsingular_variableChange_iff (vcXInv C x) (vcYInv C x y)).mpr
      (by rwa [vcX_vcXInv, vcY_vcYInv]))
    have htors : M • (Point.some (vcXInv C x) (vcYInv C x y) h₁ :
        (WA.map A.subtype).toAffine.Point) = 0 := by
      rw [← hh₁, ← hΨ, ← map_nsmul, ← map_nsmul, hPt, map_zero, map_zero]
    have hx : vcXInv C x ∈ A := X_mem_of_nsmul_eq_zero' WA hN h₁ htors
    have hy : vcYInv C x y ∈ A := Affine.Y_mem_of_X_mem WA h₁.1 hx
    obtain ⟨hns, hred⟩ : ∃ hns, reducePoint hΔ (Point.some _ _ h₁) =
        Point.some (residue A ⟨_, hx⟩) (residue A ⟨_, hy⟩) hns :=
      ⟨_, reducePoint_some_of_mem hΔ h₁ hx⟩
    obtain ⟨h₂, hh₂⟩ := he₂ _ _ hns
    have hevx : W₀.evalAt (vcXInv C x) = τ (residue A ⟨_, hx⟩) := by
      rw [Place.evalAt_of_mem W₀ hx, hτ]
    have hevy : W₀.evalAt (vcYInv C x y) = τ (residue A ⟨_, hy⟩) := by
      rw [Place.evalAt_of_mem W₀ hy, hτ]
    obtain ⟨h₃, hh₃⟩ : ∃ h₃, Point.map (τ : ResidueField A →ₐ[ℚbar] ℚbar) (Point.some _ _ h₂) =
        Point.some (τ (residue A ⟨_, hx⟩)) (τ (residue A ⟨_, hy⟩)) h₃ := ⟨_, Point.map_some _ h₂⟩
    refine ⟨hx, hy, by rw [hevx, hevy]; exact h₃, ?_⟩
    show Point.map (τ : ResidueField A →ₐ[ℚbar] ℚbar)
      (e₂ (reduceHom hΔ (e₁ (Ψ₀ (.some x y h))))) = _
    rw [hΨ, hh₁]
    have hred' : reduceHom hΔ (Point.some (vcXInv C x) (vcYInv C x y) h₁) =
        Point.some (residue A ⟨_, hx⟩) (residue A ⟨_, hy⟩) hns := hred
    rw [hred', hh₂, hh₃]
    congr 1
    · exact hevx.symm
    · exact hevy.symm

end Red

section Galois0

variable {M} (w : MR M p0) (hw : w ^ 6 = tR M p0)

local notation "Kt0" => IntermediateField.adjoin ℚbar ({tR M p0} : Set (MR M p0))

include hw in
theorem exists_zeta0 (hw0 : w ≠ 0) (σ : MR M p0 ≃ₐ[Kt0] MR M p0) :
    ∃ ζ : ℚbar, ζ ^ 6 = 1 ∧ σ w = algebraMap ℚbar (MR M p0) ζ * w := by
  have h6 : (σ w) ^ 6 = w ^ 6 := by
    rw [← map_pow, hw, show σ (tR M p0) = tR M p0 from sigma_fix_KgenG σ RatFunc.X]
  have hρ : (σ w * w⁻¹) ^ 6 = 1 := by
    rw [mul_pow, h6, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
  obtain ⟨ζ, hζ6, hζ⟩ := exists_const_of_pow_eq_one (by norm_num) hρ
  refine ⟨ζ, hζ6, ?_⟩
  rw [hζ, mul_assoc, inv_mul_cancel₀ hw0, mul_one]

include hw in
theorem vcXInv_sigma0 (hw0 : w ≠ 0) (σ : MR M p0 ≃ₐ[Kt0] MR M p0) {ζ : ℚbar}
    (hσw : σ w = algebraMap ℚbar (MR M p0) ζ * w) (x : MR M p0) :
    vcXInv (vc0 w hw0) (σ x) = algebraMap ℚbar (MR M p0) (ζ ^ 2) * σ (vcXInv (vc0 w hw0) x) := by
  set z := algebraMap ℚbar (MR M p0) ζ with hzdef
  have hw6 : σ (w ^ 6) = w ^ 6 := by
    rw [hw]
    exact sigma_fix_KgenG σ RatFunc.X
  have hz0 : z ≠ 0 := by
    intro h
    have : σ w = 0 := by rw [hσw, h, zero_mul]
    exact hw0 ((map_eq_zero_iff σ σ.injective).1 this)
  simp only [vcXInv, vc0, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hσr : σ (-(w ^ 6 - 1728) ^ 2 / 12) = -(w ^ 6 - 1728) ^ 2 / 12 := by
    rw [map_div₀, map_neg, map_pow, map_sub, hw6, map_ofNat, map_ofNat]
  have hσexp : σ (w⁻¹ ^ 2 * (x - -(w ^ 6 - 1728) ^ 2 / 12)) =
      (z * w)⁻¹ ^ 2 * (σ x - -(w ^ 6 - 1728) ^ 2 / 12) := by
    rw [map_mul, map_sub, hσr, map_pow, map_inv₀, hσw]
  rw [hσexp, map_pow]
  have key : z ^ 2 * (z * w)⁻¹ ^ 2 = w⁻¹ ^ 2 := by
    field_simp
  rw [← mul_assoc, key]

include hw in
theorem vcYInv_sigma0 (hw0 : w ≠ 0) (σ : MR M p0 ≃ₐ[Kt0] MR M p0) {ζ : ℚbar}
    (hσw : σ w = algebraMap ℚbar (MR M p0) ζ * w) (x y : MR M p0) :
    vcYInv (vc0 w hw0) (σ x) (σ y) =
      algebraMap ℚbar (MR M p0) (ζ ^ 3) * σ (vcYInv (vc0 w hw0) x y) := by
  set z := algebraMap ℚbar (MR M p0) ζ with hzdef
  have hw6 : σ (w ^ 6) = w ^ 6 := by
    rw [hw]
    exact sigma_fix_KgenG σ RatFunc.X
  have hz0 : z ≠ 0 := by
    intro h
    have : σ w = 0 := by rw [hσw, h, zero_mul]
    exact hw0 ((map_eq_zero_iff σ σ.injective).1 this)
  simp only [vcYInv, vc0, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hσr : σ (-(w ^ 6 - 1728) ^ 2 / 12) = -(w ^ 6 - 1728) ^ 2 / 12 := by
    rw [map_div₀, map_neg, map_pow, map_sub, hw6, map_ofNat, map_ofNat]
  have hσt : σ ((w ^ 6 - 1728) ^ 3 / 24) = (w ^ 6 - 1728) ^ 3 / 24 := by
    rw [map_div₀, map_pow, map_sub, hw6, map_ofNat, map_ofNat]
  have hσs : σ (-(w ^ 6 - 1728) / 2) = -(w ^ 6 - 1728) / 2 := by
    rw [map_div₀, map_neg, map_sub, hw6, map_ofNat, map_ofNat]
  have hσexp : σ (w⁻¹ ^ 3 * (y - (w ^ 6 - 1728) ^ 3 / 24 -
      -(w ^ 6 - 1728) / 2 * (x - -(w ^ 6 - 1728) ^ 2 / 12))) =
      (z * w)⁻¹ ^ 3 * (σ y - (w ^ 6 - 1728) ^ 3 / 24 -
        -(w ^ 6 - 1728) / 2 * (σ x - -(w ^ 6 - 1728) ^ 2 / 12)) := by
    rw [map_mul, map_sub, map_sub, map_mul, map_sub, hσr, hσt, hσs, map_pow, map_inv₀, hσw]
  rw [hσexp, map_pow]
  have key : z ^ 3 * (z * w)⁻¹ ^ 3 = w⁻¹ ^ 3 := by
    field_simp
  rw [← mul_assoc, key]

end Galois0

end Paper60.Descent

#print axioms Paper60.Descent.model0_eq
#print axioms Paper60.Descent.exists_red0
#print axioms Paper60.Descent.vcYInv_sigma0
