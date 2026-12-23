import FibreFieldR

/-!
# The fibre over `j = 1728`: model with good reduction and reduction of torsion

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item E3 of
`queue/HANDOFF.md`.

Over `L = ℚbar(X)(E[M], w)` with `w⁴ = X - 1728`, the variable change
`⟨w³, -m²/12, -m/2, m³/24⟩` (`m = w⁴`) carries the generic curve `ofJNe0Or1728 X` to the integral
short model `Y² = X³ - (X/48)·X + (X w²/864)` (`model1728_eq`). At a place `W₀` over `j = 1728`
it has good reduction `E^ex : Y² = X³ - 36X` (`j = 1728`). `exists_red1728`: the reduction map
`Red` on torsion is injective on `M`-torsion, with explicit coordinates
`Red (x, y) = (W₀(x''), W₀(y''))`, `x'' = w⁻⁶ (x - r₀)`, `y'' = w⁻⁹ (y - t₀ - s₀ (x - r₀))`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

/-- `T⁴ - (X - 1728)`. -/
def p1728 : Polynomial Kgen := Polynomial.X ^ 4 - Polynomial.C (RatFunc.X - 1728)

theorem p1728_ne_zero : p1728 ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [p1728, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero]
    at this
  norm_num at this

/-- The reduced model `E^ex : Y² = X³ - 36 X` over `ℚbar`. -/
def Eex1728 : WeierstrassCurve ℚbar := ⟨0, 0, 0, -36, 0⟩

theorem Eex1728_Δ : Eex1728.Δ ≠ 0 := by
  simp only [Eex1728, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

variable (M : ℕ) [NeZero M]

theorem exists_w1728 : ∃ w : MR M p1728, w ^ 4 = tR M p1728 - 1728 := by
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 4 - Polynomial.C (algebraMap Kgen Ogen (RatFunc.X - 1728)) : Polynomial Ogen)
    (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hw₀
  have hmem : w₀ ∈ p1728.rootSet Ogen := by
    rw [Polynomial.mem_rootSet]
    refine ⟨p1728_ne_zero, ?_⟩
    simp only [p1728, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [← map_sub]
    exact hw₀
  refine ⟨⟨w₀, rootSet_subset_fieldMR M _ hmem⟩, Subtype.ext ?_⟩
  show w₀ ^ 4 = algebraMap Kgen Ogen RatFunc.X - 1728
  rw [sub_eq_zero.1 hw₀, map_sub, map_ofNat]

theorem algebraMap_jVariable_MR (p : Polynomial Kgen) :
    algebraMap BaseJ (MR M p) jVariable = tR M p := by
  apply Subtype.ext
  show algebraMap BaseJ Ogen jVariable = algebraMap Kgen Ogen RatFunc.X
  rw [IsScalarTower.algebraMap_apply BaseJ Kgen Ogen]
  rfl

section Model

variable {M} (w : MR M p1728) (hw : w ^ 4 = tR M p1728 - 1728)

include hw in
theorem w1728_ne_zero : w ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by norm_num), eq_comm, sub_eq_zero] at hw
  have h1 : algebraMap Kgen (MR M p1728) RatFunc.X =
      algebraMap Kgen (MR M p1728) (algebraMap ℚbar Kgen 1728) := by
    rw [map_ofNat (algebraMap ℚbar Kgen), map_ofNat (algebraMap Kgen (MR M p1728))]
    exact hw
  have h2 := (algebraMap Kgen (MR M p1728)).injective h1
  apply RatFunc.transcendental_X (K := ℚbar)
  rw [h2]
  exact isAlgebraic_algebraMap _

/-- The variable change `⟨w³, -m²/12, -m/2, m³/24⟩`, `m = w⁴`. -/
def vc1728 (hw0 : w ≠ 0) : VariableChange (MR M p1728) :=
  ⟨Units.mk0 (w ^ 3) (pow_ne_zero _ hw0), -(w ^ 4) ^ 2 / 12, -(w ^ 4) / 2, (w ^ 4) ^ 3 / 24⟩

/-- The integral short model over `L`. -/
def model1728 : WeierstrassCurve (MR M p1728) :=
  ⟨0, 0, 0, -(w ^ 4 + 1728) / 48, (w ^ 4 + 1728) * w ^ 2 / 864⟩

open scoped Classical in
include hw in
theorem model1728_eq (hw0 : w ≠ 0) :
    vc1728 w hw0 • genericCurve.baseChange (MR M p1728) = model1728 w := by
  rw [genericCurve_baseChange_eq, algebraMap_jVariable_MR]
  have ht : tR M p1728 = w ^ 4 + 1728 := by rw [hw]; ring
  rw [ht]
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · simp only [variableChange_a₁, vc1728, model1728, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    ring
  · simp only [variableChange_a₂, vc1728, model1728, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    ring
  · simp only [variableChange_a₃, vc1728, model1728, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    ring
  · simp only [variableChange_a₄, vc1728, model1728, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    have hw3 : (w ^ 3)⁻¹ ^ 4 * w ^ 12 = 1 := by
      rw [inv_pow, ← pow_mul]
      exact inv_mul_cancel₀ (pow_ne_zero _ hw0)
    linear_combination (-36 - w ^ 4 / 48) * hw3
  · simp only [variableChange_a₆, vc1728, model1728, WeierstrassCurve.ofJNe0Or1728,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    have hw3 : (w ^ 3)⁻¹ ^ 6 * w ^ 18 = 1 := by
      rw [inv_pow, ← pow_mul]
      exact inv_mul_cancel₀ (pow_ne_zero _ hw0)
    linear_combination (2 * w ^ 2 + w ^ 6 / 864) * hw3

end Model

section Red

variable {M} (w : MR M p1728) (hw : w ^ 4 = tR M p1728 - 1728)

include hw in
theorem w1728_mem {W₀ : Place ℚbar (MR M p1728)}
    (hW₀ : 0 < W₀.ord (tR M p1728 - algebraMap ℚbar (MR M p1728) 1728)) :
    ∃ hwA : w ∈ W₀.toValuationSubring,
      (⟨w, hwA⟩ : W₀.toValuationSubring) ∈ maximalIdeal W₀.toValuationSubring := by
  have h4 : W₀.ord (w ^ 4) = 4 * W₀.ord w := by
    have := Place.ord_zpow W₀ w 4
    simpa using this
  rw [hw, ← map_ofNat (algebraMap ℚbar (MR M p1728)) 1728] at h4
  rw [h4] at hW₀
  exact Place.mem_and_maximal_of_ord_pos W₀ (by omega)

open scoped Classical in
include hw in
/-- **Reduction at a place over `j = 1728`.** -/
theorem exists_red1728 (hw0 : w ≠ 0) (W₀ : Place ℚbar (MR M p1728))
    (hW₀ : 0 < W₀.ord (tR M p1728 - algebraMap ℚbar (MR M p1728) 1728)) :
    ∃ Red : (genericCurve.baseChange (MR M p1728)).toAffine.Point →+
        (Eex1728.baseChange ℚbar).toAffine.Point,
      (∀ P Q, M • P = 0 → M • Q = 0 → Red P = Red Q → P = Q) ∧
      ∀ (x y : MR M p1728) (h : (genericCurve.baseChange (MR M p1728)).toAffine.Nonsingular x y),
        M • (Point.some x y h : (genericCurve.baseChange (MR M p1728)).toAffine.Point) = 0 →
        ∃ (hx : vcXInv (vc1728 w hw0) x ∈ W₀.toValuationSubring)
          (hy : vcYInv (vc1728 w hw0) x y ∈ W₀.toValuationSubring)
          (h' : (Eex1728.baseChange ℚbar).toAffine.Nonsingular
            (W₀.evalAt (vcXInv (vc1728 w hw0) x)) (W₀.evalAt (vcYInv (vc1728 w hw0) x y))),
          Red (.some x y h) = .some (W₀.evalAt (vcXInv (vc1728 w hw0) x))
            (W₀.evalAt (vcYInv (vc1728 w hw0) x y)) h' := by
  set A := W₀.toValuationSubring with hA
  set C := vc1728 w hw0 with hC
  obtain ⟨hwA, hwmax⟩ := w1728_mem w hw hW₀
  let wA : A := ⟨w, hwA⟩
  have hres_w : residue A wA = 0 := (residue_eq_zero_iff _).2 hwmax
  let c48 : A := algebraMap ℚbar A (1 / 48)
  let c864 : A := algebraMap ℚbar A (1 / 864)
  let WA : WeierstrassCurve A := ⟨0, 0, 0, -(wA ^ 4 + 1728) * c48, (wA ^ 4 + 1728) * wA ^ 2 * c864⟩
  have hc48 : ((c48 : A) : MR M p1728) = 1 / 48 := by
    show algebraMap ℚbar (MR M p1728) (1 / 48) = 1 / 48
    rw [map_div₀, map_one, map_ofNat]
  have hc864 : ((c864 : A) : MR M p1728) = 1 / 864 := by
    show algebraMap ℚbar (MR M p1728) (1 / 864) = 1 / 864
    rw [map_div₀, map_one, map_ofNat]
  have hWsub : C • genericCurve.baseChange (MR M p1728) = WA.map A.subtype := by
    rw [model1728_eq w hw hw0]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [model1728, WA]
    · simp [model1728, WA]
    · simp [model1728, WA]
    · show -(w ^ 4 + 1728) / 48 = A.subtype (-(wA ^ 4 + 1728) * c48)
      rw [map_mul, map_neg, map_add, map_pow, map_ofNat]
      show _ = -(w ^ 4 + 1728) * ((c48 : A) : MR M p1728)
      rw [hc48]
      ring
    · show (w ^ 4 + 1728) * w ^ 2 / 864 = A.subtype ((wA ^ 4 + 1728) * wA ^ 2 * c864)
      rw [map_mul, map_mul, map_add, map_pow, map_pow, map_ofNat]
      show _ = (w ^ 4 + 1728) * w ^ 2 * ((c864 : A) : MR M p1728)
      rw [hc864]
      ring
  have hrc : ∀ c : ℚbar, residue A (algebraMap ℚbar A c) = algebraMap ℚbar (ResidueField A) c :=
    fun c => rfl
  have hWres : WA.map (residue A) = Eex1728.baseChange (ResidueField A) := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [WA, Eex1728]
    · simp [WA, Eex1728]
    · simp [WA, Eex1728]
    · show residue A (-(wA ^ 4 + 1728) * c48) = algebraMap ℚbar (ResidueField A) (-36)
      rw [map_mul, map_neg, map_add, map_pow, hres_w, hrc, map_ofNat]
      rw [← map_ofNat (algebraMap ℚbar (ResidueField A)) 1728, zero_pow (by norm_num), zero_add,
        ← map_neg, ← map_mul]
      norm_num
    · show residue A ((wA ^ 4 + 1728) * wA ^ 2 * c864) = algebraMap ℚbar (ResidueField A) 0
      rw [map_mul, map_mul, map_pow, hres_w, zero_pow (by norm_num), mul_zero, zero_mul, map_zero]
  have hinj : Function.Injective (algebraMap ℚbar (ResidueField A)) :=
    (algebraMap ℚbar (ResidueField A)).injective
  have hΔ : (WA.map (residue A)).Δ ≠ 0 := by
    rw [hWres]
    change (Eex1728.map (algebraMap ℚbar (ResidueField A))).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ hinj).2 Eex1728_Δ
  have hN : ((M : ℕ) : ResidueField A) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚbar (ResidueField A))]
    exact (map_ne_zero_iff _ hinj).2 (Nat.cast_ne_zero.2 (NeZero.ne M))
  obtain ⟨e₁, he₁, -, -⟩ := exists_pointEquiv_orbitPolyW M ⊤ hWsub
  obtain ⟨e₂, he₂, -, -⟩ := exists_pointEquiv_orbitPolyW M ⊤ hWres
  have hbij : Function.Bijective (algebraMap ℚbar (ResidueField A)) :=
    ⟨hinj, placeR_isRational M p1728 W₀⟩
  let τ : ResidueField A ≃ₐ[ℚbar] ℚbar :=
    (AlgEquiv.ofBijective (Algebra.ofId ℚbar (ResidueField A)) hbij).symm
  have hτ : ∀ z, W₀.residueInv z = τ z := by
    intro z
    apply hinj
    rw [W₀.algebraMap_residueInv (placeR_isRational M p1728 W₀) z]
    exact ((AlgEquiv.ofBijective (Algebra.ofId ℚbar (ResidueField A)) hbij).apply_symm_apply z).symm
  let Ψ₀ : (genericCurve.baseChange (MR M p1728)).toAffine.Point →+
      (C • genericCurve.baseChange (MR M p1728)).toAffine.Point :=
    { toFun := Point.vcInvFun C (genericCurve.baseChange (MR M p1728)).toAffine
      map_zero' := rfl
      map_add' := Point.vcInvFun_add C _ }
  have hΨ₀inj : Function.Injective Ψ₀ :=
    (Point.vcFun_rightInverse (C := C)
      (W := (genericCurve.baseChange (MR M p1728)).toAffine)).injective
  let Red : (genericCurve.baseChange (MR M p1728)).toAffine.Point →+
      (Eex1728.baseChange ℚbar).toAffine.Point :=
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
    show Point.map (τ : ResidueField A →ₐ[ℚbar] ℚbar) (e₂ (reduceHom hΔ (e₁ (Ψ₀ (.some x y h))))) = _
    rw [hΨ, hh₁]
    have hred' : reduceHom hΔ (Point.some (vcXInv C x) (vcYInv C x y) h₁) =
        Point.some (residue A ⟨_, hx⟩) (residue A ⟨_, hy⟩) hns := hred
    rw [hred', hh₂, hh₃]
    congr 1
    · exact hevx.symm
    · exact hevy.symm

end Red

section Galois

variable {M} (w : MR M p1728) (hw : w ^ 4 = tR M p1728 - 1728)

/-- An element of `L ⊇ ℚbar` with `ρⁿ = 1` is a constant root of unity. -/
theorem exists_const_of_pow_eq_one {L : Type*} [Field L] [Algebra ℚbar L] {ρ : L} {n : ℕ}
    (hn : 0 < n) (hρ : ρ ^ n = 1) : ∃ ζ : ℚbar, ζ ^ n = 1 ∧ algebraMap ℚbar L ζ = ρ := by
  have hint : IsIntegral ℚbar ρ := ⟨Polynomial.X ^ n - Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [hρ]⟩
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible ℚbar (minpoly.irreducible hint)
  obtain ⟨ζ, hζ⟩ := (minpoly.degree_eq_one_iff).1 hdeg
  refine ⟨ζ, ?_, hζ⟩
  apply (algebraMap ℚbar L).injective
  rw [map_pow, hζ, hρ, map_one]

local notation "Kt" => IntermediateField.adjoin ℚbar ({tR M p1728} : Set (MR M p1728))

theorem sigma_fix_Kgen (σ : MR M p1728 ≃ₐ[Kt] MR M p1728) (r : Kgen) :
    σ (algebraMap Kgen (MR M p1728) r) = algebraMap Kgen (MR M p1728) r := by
  have hmem : algebraMap Kgen (MR M p1728) r ∈ (Kt : IntermediateField ℚbar (MR M p1728)) := by
    rw [adjoin_tR_eq]
    exact ⟨r, rfl⟩
  exact σ.commutes ⟨_, hmem⟩

theorem algebraMap_BaseJ_MR (b : BaseJ) :
    algebraMap BaseJ (MR M p1728) b = algebraMap Kgen (MR M p1728) (b : Kgen) :=
  Subtype.ext (IsScalarTower.algebraMap_apply BaseJ Kgen Ogen b)

/-- An automorphism over `ℚbar⟮t⟯` as an algebra map over `ℚ(X)`. -/
def sigmaB (σ : MR M p1728 ≃ₐ[Kt] MR M p1728) : MR M p1728 →ₐ[BaseJ] MR M p1728 :=
  { σ.toRingEquiv.toRingHom with
    commutes' := fun b => by
      show σ (algebraMap BaseJ _ b) = algebraMap BaseJ _ b
      rw [algebraMap_BaseJ_MR]
      exact sigma_fix_Kgen σ _ }

theorem sigmaB_apply (σ : MR M p1728 ≃ₐ[Kt] MR M p1728) (z : MR M p1728) :
    sigmaB σ z = σ z := rfl

include hw in
theorem exists_zeta1728 (hw0 : w ≠ 0) (σ : MR M p1728 ≃ₐ[Kt] MR M p1728) :
    ∃ ζ : ℚbar, ζ ^ 4 = 1 ∧ σ w = algebraMap ℚbar (MR M p1728) ζ * w := by
  have h4 : (σ w) ^ 4 = w ^ 4 := by
    rw [← map_pow, hw, map_sub, map_ofNat,
      show σ (tR M p1728) = tR M p1728 from sigma_fix_Kgen σ RatFunc.X]
  have hρ : (σ w * w⁻¹) ^ 4 = 1 := by
    rw [mul_pow, h4, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
  obtain ⟨ζ, hζ4, hζ⟩ := exists_const_of_pow_eq_one (by norm_num) hρ
  refine ⟨ζ, hζ4, ?_⟩
  rw [hζ, mul_assoc, inv_mul_cancel₀ hw0, mul_one]

/-- Values are invariant under the stabilizer of a rational place. -/
theorem evalAt_sigma (W₀ : Place ℚbar (MR M p1728)) (hrat : W₀.IsRational)
    (σ : MR M p1728 ≃ₐ[Kt] MR M p1728)
    (hσ : SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀) {z : MR M p1728}
    (hz : z ∈ W₀.toValuationSubring) :
    σ z ∈ W₀.toValuationSubring ∧ W₀.evalAt (σ z) = W₀.evalAt z := by
  obtain ⟨hmem, hval⟩ := evalAt_semilinear_smul (SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar))
    W₀ hrat hz
  rw [hσ] at hmem hval
  rw [SemilinearAut.baseAut_ofAlgAut] at hval
  exact ⟨hmem, hval⟩

include hw in
theorem vcXInv_sigma (hw0 : w ≠ 0) (σ : MR M p1728 ≃ₐ[Kt] MR M p1728) {ζ : ℚbar}
    (hζ4 : ζ ^ 4 = 1) (hσw : σ w = algebraMap ℚbar (MR M p1728) ζ * w) (x : MR M p1728) :
    vcXInv (vc1728 w hw0) (σ x) =
      algebraMap ℚbar (MR M p1728) (ζ ^ 2) * σ (vcXInv (vc1728 w hw0) x) := by
  set z := algebraMap ℚbar (MR M p1728) ζ with hzdef
  have hz4 : z ^ 4 = 1 := by rw [hzdef, ← map_pow, hζ4, map_one]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz4
    norm_num at hz4
  have hw4 : σ (w ^ 4) = w ^ 4 := by rw [map_pow, hσw, mul_pow, hz4, one_mul]
  simp only [vcXInv, vc1728, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hσu : σ ((w ^ 3)⁻¹ ^ 2) = ((z * w) ^ 3)⁻¹ ^ 2 := by
    rw [map_pow, map_inv₀, map_pow, hσw]
  have hσr : σ (-(w ^ 4) ^ 2 / 12) = -(w ^ 4) ^ 2 / 12 := by
    rw [map_div₀, map_neg, map_pow, hw4, map_ofNat]
  have hσexp : σ ((w ^ 3)⁻¹ ^ 2 * (x - -(w ^ 4) ^ 2 / 12)) =
      ((z * w) ^ 3)⁻¹ ^ 2 * (σ x - -(w ^ 4) ^ 2 / 12) := by
    rw [map_mul, map_sub, hσu, hσr]
  rw [hσexp, map_pow]
  have key : z ^ 2 * ((z * w) ^ 3)⁻¹ ^ 2 = (w ^ 3)⁻¹ ^ 2 := by
    field_simp
    linear_combination (-1 : MR M p1728) * hz4
  rw [← mul_assoc, key]

include hw in
theorem vcYInv_sigma (hw0 : w ≠ 0) (σ : MR M p1728 ≃ₐ[Kt] MR M p1728) {ζ : ℚbar}
    (hζ4 : ζ ^ 4 = 1) (hσw : σ w = algebraMap ℚbar (MR M p1728) ζ * w) (x y : MR M p1728) :
    vcYInv (vc1728 w hw0) (σ x) (σ y) =
      algebraMap ℚbar (MR M p1728) ζ * σ (vcYInv (vc1728 w hw0) x y) := by
  set z := algebraMap ℚbar (MR M p1728) ζ with hzdef
  have hz4 : z ^ 4 = 1 := by rw [hzdef, ← map_pow, hζ4, map_one]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz4
    norm_num at hz4
  have hw4 : σ (w ^ 4) = w ^ 4 := by rw [map_pow, hσw, mul_pow, hz4, one_mul]
  simp only [vcYInv, vc1728, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hσu : σ ((w ^ 3)⁻¹ ^ 3) = ((z * w) ^ 3)⁻¹ ^ 3 := by
    rw [map_pow, map_inv₀, map_pow, hσw]
  have hσr : σ (-(w ^ 4) ^ 2 / 12) = -(w ^ 4) ^ 2 / 12 := by
    rw [map_div₀, map_neg, map_pow, hw4, map_ofNat]
  have hσt : σ ((w ^ 4) ^ 3 / 24) = (w ^ 4) ^ 3 / 24 := by
    rw [map_div₀, map_pow, hw4, map_ofNat]
  have hσs : σ (-w ^ 4 / 2) = -w ^ 4 / 2 := by
    rw [map_div₀, map_neg, hw4, map_ofNat]
  have hσexp : σ ((w ^ 3)⁻¹ ^ 3 * (y - (w ^ 4) ^ 3 / 24 - -w ^ 4 / 2 * (x - -(w ^ 4) ^ 2 / 12))) =
      ((z * w) ^ 3)⁻¹ ^ 3 *
        (σ y - (w ^ 4) ^ 3 / 24 - -w ^ 4 / 2 * (σ x - -(w ^ 4) ^ 2 / 12)) := by
    rw [map_mul, map_sub, map_sub, map_mul, map_sub, hσu, hσr, hσt, hσs]
  rw [hσexp]
  have key : z * ((z * w) ^ 3)⁻¹ ^ 3 = (w ^ 3)⁻¹ ^ 3 := by
    field_simp
    linear_combination (-(z ^ 4 + 1)) * hz4
  rw [← mul_assoc, key]

/-- Two automorphisms agreeing on the generators of `ℚbar(X)(E[M], w)` coincide. -/
theorem algEquiv_eq_of_gen (σ τ : MR M p1728 ≃ₐ[Kt] MR M p1728)
    (hgen : ∀ z (hz : z ∈ torsCoords M ∪ p1728.rootSet Ogen),
      σ ⟨z, IntermediateField.subset_adjoin _ _ hz⟩ = τ ⟨z, IntermediateField.subset_adjoin _ _ hz⟩) :
    σ = τ := by
  ext ⟨z, hz⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact congrArg Subtype.val (hgen x hx)
  | algebraMap r =>
    have h1 := sigma_fix_Kgen σ r
    have h2 := sigma_fix_Kgen τ r
    exact congrArg Subtype.val (h1.trans h2.symm)
  | add x y hx hy ihx ihy =>
    have hxy : (⟨x + y, add_mem hx hy⟩ : MR M p1728) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hxy, map_add, map_add]
    exact congrArg₂ (· + ·) (Subtype.ext ihx) (Subtype.ext ihy) ▸ rfl
  | inv x hx ihx =>
    have hx' : (⟨x⁻¹, inv_mem hx⟩ : MR M p1728) = (⟨x, hx⟩ : MR M p1728)⁻¹ := rfl
    rw [hx', map_inv₀, map_inv₀]
    exact congrArg (fun t : MR M p1728 => ((t⁻¹ : MR M p1728) : Ogen)) (Subtype.ext ihx)
  | mul x y hx hy ihx ihy =>
    have hxy : (⟨x * y, mul_mem hx hy⟩ : MR M p1728) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [hxy, map_mul, map_mul]
    exact congrArg₂ (fun a b : MR M p1728 => ((a * b : MR M p1728) : Ogen))
      (Subtype.ext ihx) (Subtype.ext ihy)

end Galois

end Paper60.Descent

#print axioms Paper60.Descent.model1728_eq
#print axioms Paper60.Descent.exists_red1728
