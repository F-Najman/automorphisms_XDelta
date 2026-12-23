import FibreDiamond
import Theorems.Thm_WeierstrassCurve_Affine_Point_vcInvFun_add

/-!
# Exceptional markings at `j = 0` and `j = 1728`

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items E1 and E2 of
`queue/HANDOFF.md`.

* `exists_scaleAut`: a scaling variable change `⟨u, 0, 0, 0⟩` fixing a curve gives an additive
  automorphism `(x, y) ↦ (u⁻² x, u⁻³ y)` of its points (FLT's `vcInvFun`, additive by
  `vcInvFun_add`).
* `E_0 = ofJ 0` (`Y² + Y = X³`) has `ω : (x, y) ↦ (ζ x, y)`, `ζ` a primitive cube root of unity,
  with `ω³ = 1`; `E_1728 = ofJ 1728` (`Y² = X³ + X`) has `ι : (x, y) ↦ (-x, i y)` with
  `ι² = -1`. Together with `-1` they generate `Aut(E) ≅ μ₆`, resp. `μ₄`.
* `markingMap`: an additive automorphism acts on the markings `±H·P`.
* E2. `exceptional_stabilizer_zero`: for every marking `s` of `E_0`, either `ω s = s`
  (`Aut(E, s)/±1` has order `e = 3`, orbit `{s}`), or `s, ω s, ω² s` are distinct
  (`e = 1`, orbit of size 3). `exceptional_stabilizer_1728`: either `ι s = s` (`e = 2`) or
  `ι s ≠ s` with `ι (ι s) = s` (`e = 1`, orbit of size 2). Hence `e(P) ∈ {1, 2, 3}` and
  `|orbit| · e = |Aut(E)/±1|`. The case of points of order 2 (`M = 2`) is included: the
  dichotomy holds for every marking.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq image_orb exists_of_mem_Hpm
    mem_Hpm_of_mem neg_one_mem_Hpm val_mul_nsmul val_neg_one_nsmul nsmul_val_nsmul_eq_zero)

local notation "ℚbar" => AlgebraicClosure ℚ

section Scale

variable {K : Type*} [Field K] [DecidableEq K]

/-- **Scaling automorphisms.** -/
theorem exists_scaleAut (W : WeierstrassCurve K) (u : Kˣ)
    (h : (⟨u, 0, 0, 0⟩ : VariableChange K) • W = W) :
    ∃ α : W.toAffine.Point ≃+ W.toAffine.Point,
      ∀ (x y : K) (hxy : W.toAffine.Nonsingular x y), ∃ h',
        α (.some x y hxy) = .some (((u⁻¹ : Kˣ) : K) ^ 2 * x) (((u⁻¹ : Kˣ) : K) ^ 3 * y) h' := by
  set C : VariableChange K := ⟨u, 0, 0, 0⟩ with hC
  obtain ⟨e, he, -, -⟩ := exists_pointEquiv_orbitPolyW 1 ⊤ h
  let f : W.toAffine.Point →+ (C • W).toAffine.Point :=
    { toFun := Point.vcInvFun C W.toAffine
      map_zero' := rfl
      map_add' := Point.vcInvFun_add C W.toAffine }
  have hbij : Function.Bijective f :=
    ⟨(Point.vcFun_rightInverse (C := C) (W := W.toAffine)).injective,
      (Point.vcFun_leftInverse (C := C) (W := W.toAffine)).surjective⟩
  refine ⟨(AddEquiv.ofBijective f hbij).trans e, fun x y hxy => ?_⟩
  have hf : f (.some x y hxy) = .some (vcXInv C x) (vcYInv C x y)
      ((nonsingular_variableChange_iff (vcXInv C x) (vcYInv C x y)).mpr
        (by rwa [vcX_vcXInv, vcY_vcYInv])) := rfl
  obtain ⟨h', hh'⟩ := he _ _ ((nonsingular_variableChange_iff (vcXInv C x) (vcYInv C x y)).mpr
    (by rwa [vcX_vcXInv, vcY_vcYInv]))
  have hx : vcXInv C x = ((u⁻¹ : Kˣ) : K) ^ 2 * x := by simp [vcXInv, hC]
  have hy : vcYInv C x y = ((u⁻¹ : Kˣ) : K) ^ 3 * y := by simp [vcYInv, hC]
  refine ⟨hx ▸ hy ▸ h', ?_⟩
  show e (f (.some x y hxy)) = _
  rw [hf, hh']
  congr 1 <;> assumption

end Scale

section Markings

variable {A : Type*} [AddCommGroup A] {M : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- An additive automorphism acts on the classes `±H·P`. -/
def markingMap (α : A ≃+ A) (s : XH A M H) : XH A M H :=
  ⟨α '' s.1, α s.2.choose, by rw [AddEquiv.addOrderOf_eq, s.2.choose_spec.1], by
    have h := s.2.choose_spec.2
    calc α '' s.1 = α '' orb H s.2.choose := by rw [← h]
      _ = orb H (α s.2.choose) := image_orb H (α : A →+ A) _⟩

theorem markingMap_val (α : A ≃+ A) (s : XH A M H) : (markingMap H α s).1 = α '' s.1 := rfl

theorem markingMap_comp (α β : A ≃+ A) (s : XH A M H) :
    markingMap H α (markingMap H β s) = markingMap H (β.trans α) s := by
  apply Subtype.ext
  simp only [markingMap_val, Set.image_image]
  rfl

/-- `-1` acts trivially on the classes `±H·P`. -/
theorem markingMap_neg (s : XH A M H) : markingMap H (AddEquiv.neg A) s = s := by
  apply Subtype.ext
  obtain ⟨P, hP, hsP⟩ := s.2
  rw [markingMap_val, hsP]
  ext T
  constructor
  · rintro ⟨T', hT', rfl⟩
    obtain ⟨v, hv, rfl⟩ := hT'
    refine ⟨v * (-1), Subgroup.mul_mem _ hv (neg_one_mem_Hpm H), ?_⟩
    have hP0 := nsmul_of_addOrderOf_eq hP
    rw [Units.val_mul, mul_comm, val_mul_nsmul hP0, Units.val_neg, Units.val_one,
      val_neg_one_nsmul (nsmul_val_nsmul_eq_zero hP0 _)]
    rfl
  · intro hT
    refine ⟨-T, ?_, neg_neg T⟩
    obtain ⟨v, hv, rfl⟩ := hT
    refine ⟨v * (-1), Subgroup.mul_mem _ hv (neg_one_mem_Hpm H), ?_⟩
    have hP0 := nsmul_of_addOrderOf_eq hP
    rw [Units.val_mul, mul_comm, val_mul_nsmul hP0, Units.val_neg, Units.val_one,
      val_neg_one_nsmul (nsmul_val_nsmul_eq_zero hP0 _)]

/-- **E2 (order 3).** If `α³ = 1` then a marking is either fixed by `α` or has an orbit of three
distinct markings. -/
theorem stabilizer_order_three (α : A ≃+ A) (hα : ∀ P, α (α (α P)) = P) (s : XH A M H) :
    markingMap H α s = s ∨
      (markingMap H α s ≠ s ∧ markingMap H α (markingMap H α s) ≠ s ∧
        markingMap H α (markingMap H α s) ≠ markingMap H α s) := by
  have h3 : ∀ t : XH A M H, markingMap H α (markingMap H α (markingMap H α t)) = t := by
    intro t
    apply Subtype.ext
    simp only [markingMap_val, Set.image_image]
    ext T
    constructor
    · rintro ⟨T', hT', rfl⟩
      show α (α (α T')) ∈ t.1
      rw [hα T']
      exact hT'
    · intro hT
      exact ⟨T, hT, hα T⟩
  by_cases hs : markingMap H α s = s
  · exact Or.inl hs
  · refine Or.inr ⟨hs, fun h2 => hs ?_, fun h21 => hs ?_⟩
    · have := congrArg (markingMap H α) h2
      rw [h3] at this
      exact this.symm
    · have h := congrArg (markingMap H α) h21
      rw [h3] at h
      exact (h.trans h21).symm

/-- **E2 (order 2 on markings).** If `α² = -1` then `α` is an involution on markings. -/
theorem stabilizer_order_two (α : A ≃+ A) (hα : ∀ P, α (α P) = -P) (s : XH A M H) :
    markingMap H α (markingMap H α s) = s := by
  rw [markingMap_comp]
  have : α.trans α = AddEquiv.neg A := by
    ext P
    exact hα P
  rw [this, markingMap_neg]

end Markings

section Curves

open scoped Classical

theorem fibreCurve_zero : (fibreCurve 0).baseChange ℚbar = WeierstrassCurve.ofJ0 ℚbar := by
  change (WeierstrassCurve.ofJ 0).map (algebraMap ℚbar ℚbar) = _
  rw [Algebra.algebraMap_self, WeierstrassCurve.map_id,
    WeierstrassCurve.ofJ_0_of_three_ne_zero (by norm_num)]

theorem fibreCurve_1728 : (fibreCurve 1728).baseChange ℚbar = WeierstrassCurve.ofJ1728 ℚbar := by
  change (WeierstrassCurve.ofJ 1728).map (algebraMap ℚbar ℚbar) = _
  rw [Algebra.algebraMap_self, WeierstrassCurve.map_id,
    WeierstrassCurve.ofJ_1728_of_two_ne_zero (by norm_num)]

/-- A primitive cube root of unity in `ℚbar`. -/
theorem exists_cube_root : ∃ ζ : ℚbar, ζ ^ 3 = 1 ∧ ζ ≠ 1 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root
    (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1 :
      Polynomial ℚbar)
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, one_mul] at hζ
  refine ⟨ζ, by linear_combination (ζ - 1) * hζ, fun h => ?_⟩
  rw [h] at hζ
  norm_num at hζ

/-- A square root of `-1` in `ℚbar`. -/
theorem exists_sqrt_neg_one : ∃ i : ℚbar, i ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root
    (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 1 :
      Polynomial ℚbar)
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, one_mul, zero_mul, add_zero] at hi
  exact ⟨i, by linear_combination hi⟩

/-- **E1, `j = 0`.** The automorphism `ω : (x, y) ↦ (ζ x, y)` of `E_0` with `ω³ = 1`, `ω ≠ 1`. -/
theorem exists_omega :
    ∃ (ζ : ℚbar) (ω : ((fibreCurve 0).baseChange ℚbar).toAffine.Point ≃+
        ((fibreCurve 0).baseChange ℚbar).toAffine.Point),
      ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧
      (∀ (x y : ℚbar) (hxy : ((fibreCurve 0).baseChange ℚbar).toAffine.Nonsingular x y),
        ∃ h', ω (.some x y hxy) = .some (ζ * x) y h') ∧
      ∀ P, ω (ω (ω P)) = P := by
  obtain ⟨ζ, hζ3, hζ1⟩ := exists_cube_root
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ3
  set u : ℚbarˣ := Units.mk0 ζ hζ0 with hu
  have huinv2 : ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 2 = ζ := by
    rw [Units.val_inv_eq_inv_val, hu, Units.val_mk0, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hζ3)
  have huinv3 : ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 3 = 1 := by
    rw [Units.val_inv_eq_inv_val, hu, Units.val_mk0, inv_pow, hζ3, inv_one]
  have hW : (⟨u, 0, 0, 0⟩ : VariableChange ℚbar) • ((fibreCurve 0).baseChange ℚbar) =
      (fibreCurve 0).baseChange ℚbar := by
    rw [fibreCurve_zero]
    ext
    · simp [variableChange_a₁, WeierstrassCurve.ofJ0]
    · simp [variableChange_a₂, WeierstrassCurve.ofJ0]
    · rw [variableChange_a₃]
      simp only [WeierstrassCurve.ofJ0, zero_mul, add_zero, mul_zero]
      rw [huinv3, mul_one]
    · simp [variableChange_a₄, WeierstrassCurve.ofJ0]
    · simp [variableChange_a₆, WeierstrassCurve.ofJ0]
  obtain ⟨ω, hω⟩ := exists_scaleAut _ u hW
  refine ⟨ζ, ω, hζ3, hζ1, fun x y hxy => ?_, ?_⟩
  · obtain ⟨h', hh'⟩ := hω x y hxy
    have h'' := h'
    rw [huinv2, huinv3, one_mul] at h''
    refine ⟨h'', ?_⟩
    rw [hh']
    congr 1
    · rw [huinv2]
    · rw [huinv3, one_mul]
  · intro P
    cases P with
    | zero => show ω (ω (ω 0)) = 0; simp
    | some x y hxy =>
      obtain ⟨h1, hh1⟩ := hω x y hxy
      rw [hh1]
      obtain ⟨h2, hh2⟩ := hω _ _ h1
      rw [hh2]
      obtain ⟨h3, hh3⟩ := hω _ _ h2
      rw [hh3]
      congr 1
      · rw [huinv2]
        linear_combination x * hζ3
      · rw [huinv3]
        ring

/-- **E1, `j = 1728`.** The automorphism `ι : (x, y) ↦ (-x, i y)` of `E_1728` with `ι² = -1`. -/
theorem exists_iota :
    ∃ (i : ℚbar) (ι : ((fibreCurve 1728).baseChange ℚbar).toAffine.Point ≃+
        ((fibreCurve 1728).baseChange ℚbar).toAffine.Point),
      i ^ 2 = -1 ∧
      (∀ (x y : ℚbar) (hxy : ((fibreCurve 1728).baseChange ℚbar).toAffine.Nonsingular x y),
        ∃ h', ι (.some x y hxy) = .some (-x) (i * y) h') ∧
      ∀ P, ι (ι P) = -P := by
  obtain ⟨i, hi⟩ := exists_sqrt_neg_one
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  set u : ℚbarˣ := Units.mk0 i hi0 with hu
  have hinv : (i⁻¹ : ℚbar) = -i := inv_eq_of_mul_eq_one_right (by linear_combination -hi)
  have huinv2 : ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 2 = -1 := by
    rw [Units.val_inv_eq_inv_val, hu, Units.val_mk0, hinv]
    linear_combination hi
  have huinv3 : ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 3 = i := by
    rw [Units.val_inv_eq_inv_val, hu, Units.val_mk0, hinv]
    linear_combination (-i) * hi
  have huinv4 : ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 4 = 1 := by
    rw [show ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 4 = (((u⁻¹ : ℚbarˣ) : ℚbar) ^ 2) ^ 2 by ring, huinv2]
    norm_num
  have huinv6 : ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 6 = -1 := by
    rw [show ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 6 = (((u⁻¹ : ℚbarˣ) : ℚbar) ^ 2) ^ 3 by ring, huinv2]
    norm_num
  have hW : (⟨u, 0, 0, 0⟩ : VariableChange ℚbar) • ((fibreCurve 1728).baseChange ℚbar) =
      (fibreCurve 1728).baseChange ℚbar := by
    rw [fibreCurve_1728]
    ext
    · simp [variableChange_a₁, WeierstrassCurve.ofJ1728]
    · simp [variableChange_a₂, WeierstrassCurve.ofJ1728]
    · simp [variableChange_a₃, WeierstrassCurve.ofJ1728]
    · rw [variableChange_a₄]
      simp only [WeierstrassCurve.ofJ1728, zero_mul, mul_zero, sub_zero, add_zero]
      rw [huinv4]
      norm_num
    · simp [variableChange_a₆, WeierstrassCurve.ofJ1728]
  obtain ⟨ι, hι⟩ := exists_scaleAut _ u hW
  refine ⟨i, ι, hi, fun x y hxy => ?_, ?_⟩
  · obtain ⟨h', hh'⟩ := hι x y hxy
    have h'' := h'
    rw [huinv2, huinv3, neg_one_mul] at h''
    refine ⟨h'', ?_⟩
    rw [hh']
    congr 1
    · rw [huinv2, neg_one_mul]
    · rw [huinv3]
  · intro P
    cases P with
    | zero => show ι (ι 0) = -0; simp
    | some x y hxy =>
      obtain ⟨h1, hh1⟩ := hι x y hxy
      rw [hh1]
      obtain ⟨h2, hh2⟩ := hι _ _ h1
      rw [hh2, Point.neg_some]
      congr 1
      · rw [huinv2]
        ring
      · rw [huinv3, fibreCurve_1728]
        simp only [Affine.negY, WeierstrassCurve.ofJ1728]
        linear_combination y * hi

/-- **E2, `j = 0`.** `e(s) ∈ {1, 3}` with orbit size `3 / e(s)`. -/
theorem exceptional_stabilizer_zero (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∃ ω : ((fibreCurve 0).baseChange ℚbar).toAffine.Point ≃+
        ((fibreCurve 0).baseChange ℚbar).toAffine.Point,
      (∃ ζ : ℚbar, ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧
        ∀ (x y : ℚbar) (hxy : ((fibreCurve 0).baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', ω (.some x y hxy) = .some (ζ * x) y h') ∧
      ∀ s : Marking M H 0, markingMap H ω s = s ∨
        (markingMap H ω s ≠ s ∧ markingMap H ω (markingMap H ω s) ≠ s ∧
          markingMap H ω (markingMap H ω s) ≠ markingMap H ω s) := by
  obtain ⟨ζ, ω, hζ3, hζ1, hω, hω3⟩ := exists_omega
  exact ⟨ω, ⟨ζ, hζ3, hζ1, hω⟩, stabilizer_order_three H ω hω3⟩

/-- **E2, `j = 1728`.** `e(s) ∈ {1, 2}` with orbit size `2 / e(s)`. -/
theorem exceptional_stabilizer_1728 (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∃ ι : ((fibreCurve 1728).baseChange ℚbar).toAffine.Point ≃+
        ((fibreCurve 1728).baseChange ℚbar).toAffine.Point,
      (∃ i : ℚbar, i ^ 2 = -1 ∧
        ∀ (x y : ℚbar) (hxy : ((fibreCurve 1728).baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', ι (.some x y hxy) = .some (-x) (i * y) h') ∧
      (∀ P, ι (ι P) = -P) ∧
      ∀ s : Marking M H 1728, markingMap H ι (markingMap H ι s) = s := by
  obtain ⟨i, ι, hi, hι, hι2⟩ := exists_iota
  exact ⟨ι, ⟨i, hi, hι⟩, hι2, stabilizer_order_two H ι hι2⟩

end Curves

end Paper60.Descent

#print axioms Paper60.Descent.exists_scaleAut
#print axioms Paper60.Descent.exceptional_stabilizer_zero
#print axioms Paper60.Descent.exceptional_stabilizer_1728
