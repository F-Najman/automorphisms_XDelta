import FibreE1728Main
import FibreE0Main

/-!
# The exceptional fibres on the curves `E_0 = ofJ 0` and `E_1728 = ofJ 1728`

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items E3/E4.

The reduced models of `fibre_1728_core` and `fibre_0_core` are carried to the fibre curves
`fibreCurve 1728 = ofJ 1728 : Y² = X³ + X` and `fibreCurve 0 = ofJ 0 : Y² + Y = X³` by explicit
variable changes, and their automorphisms become `ι (x, y) = (-x, i y)` and `ω (x, y) = (ζ x, y)`.

* `fibre_1728`: places of `F_H` over `j = 1728` ↔ markings of `E_1728` modulo `ι`
  (`ι² = -1`, so `ι` is an involution on markings; `e(P) ∈ {1, 2}` by
  `exceptional_stabilizer_1728`).
* `fibre_0`: places over `j = 0` ↔ markings of `E_0` modulo `ω` (`ω³ = 1`; `e(P) ∈ {1, 3}` by
  `exceptional_stabilizer_zero`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH image_orb)

local notation "ℚbar" => AlgebraicClosure ℚ

section Transport

variable {A : Type*} [AddCommGroup A] {M : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem markingMap_refl (s : XH A M H) : markingMap H (AddEquiv.refl A) s = s := by
  apply Subtype.ext
  rw [markingMap_val]
  exact Set.image_id _

theorem markingMap_symm_apply (T : A ≃+ A) (s : XH A M H) :
    markingMap H T.symm (markingMap H T s) = s := by
  rw [markingMap_comp]
  have : T.trans T.symm = AddEquiv.refl A := by
    ext P
    simp
  rw [this, markingMap_refl]

end Transport

section TransportCurves

variable {B : Type*} [AddCommGroup B] {M : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ)
  {A : Type*} [AddCommGroup A]

/-- Markings along an additive isomorphism between different groups. -/
def markingMapE (T : A ≃+ B) (s : XH A M H) : XH B M H :=
  ⟨T '' s.1, T s.2.choose, by rw [AddEquiv.addOrderOf_eq, s.2.choose_spec.1], by
    have h := s.2.choose_spec.2
    calc T '' s.1 = T '' orb H s.2.choose := by rw [← h]
      _ = orb H (T s.2.choose) := image_orb H T.toAddMonoidHom _⟩

theorem markingMapE_val (T : A ≃+ B) (s : XH A M H) : (markingMapE H T s).1 = T '' s.1 := rfl

theorem markingMapE_symm (T : A ≃+ B) (s : XH A M H) :
    markingMapE H T.symm (markingMapE H T s) = s := by
  apply Subtype.ext
  rw [markingMapE_val, markingMapE_val, Set.image_image]
  simp

theorem markingMapE_symm' (T : A ≃+ B) (s : XH B M H) :
    markingMapE H T (markingMapE H T.symm s) = s := by
  apply Subtype.ext
  rw [markingMapE_val, markingMapE_val, Set.image_image]
  simp

theorem markingMapE_conj (T : A ≃+ B) (β : A ≃+ A) (s : XH A M H) :
    markingMapE H T (markingMap H β s) =
      markingMap H (T.symm.trans (β.trans T)) (markingMapE H T s) := by
  apply Subtype.ext
  rw [markingMapE_val, markingMap_val, markingMap_val, markingMapE_val, Set.image_image,
    Set.image_image]
  simp

end TransportCurves

open scoped Classical in
/-- A variable change gives a coordinate isomorphism of point groups. -/
theorem exists_vc_pointEquiv {W W' : WeierstrassCurve ℚbar} (C : VariableChange ℚbar)
    (h : C • W = W') :
    ∃ T : W.toAffine.Point ≃+ W'.toAffine.Point,
      ∀ (x y : ℚbar) (hxy : W.toAffine.Nonsingular x y),
        ∃ h', T (.some x y hxy) = .some (vcXInv C x) (vcYInv C x y) h' := by
  obtain ⟨e, he, -, -⟩ := exists_pointEquiv_orbitPolyW 1 ⊤ h
  let f : W.toAffine.Point →+ (C • W).toAffine.Point :=
    { toFun := Point.vcInvFun C W.toAffine
      map_zero' := rfl
      map_add' := Point.vcInvFun_add C W.toAffine }
  have hbij : Function.Bijective f :=
    ⟨(Point.vcFun_rightInverse (C := C) (W := W.toAffine)).injective,
      (Point.vcFun_leftInverse (C := C) (W := W.toAffine)).surjective⟩
  refine ⟨(AddEquiv.ofBijective f hbij).trans e, fun x y hxy => ?_⟩
  obtain ⟨h', hh'⟩ := he _ _ ((nonsingular_variableChange_iff (vcXInv C x) (vcYInv C x y)).mpr
    (by rwa [vcX_vcXInv, vcY_vcYInv]))
  exact ⟨h', hh'⟩

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
include κ in
/-- **E3. The fibre over `j = 1728` on `E_1728 = ofJ 1728`.** -/
theorem fibre_1728 (hM2 : 2 ≤ M) :
    ∃ (ι : ((fibreCurve 1728).baseChange ℚbar).toAffine.Point ≃+
        ((fibreCurve 1728).baseChange ℚbar).toAffine.Point)
      (π : PlaceOver M H 1728 → Marking M H 1728),
      (∃ i : ℚbar, i ^ 2 = -1 ∧
        ∀ (x y : ℚbar) (hxy : ((fibreCurve 1728).baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', ι (.some x y hxy) = .some (-x) (i * y) h') ∧
      (∀ P, ι (ι P) = -P) ∧
      (∀ v v' : PlaceOver M H 1728, (π v' = π v ∨ π v' = markingMap H ι (π v)) → v = v') ∧
      ∀ s : Marking M H 1728, ∃ v, π v = s ∨ π v = markingMap H ι s := by
  obtain ⟨β, π₀, ⟨i, hi, hβc⟩, hββ, hinj, hsurj, -, -⟩ := fibre_1728_core M H κ hM2
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 4 + Polynomial.C (36 : ℚbar))
    (by rw [Polynomial.degree_X_pow_add_C (by norm_num)]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  set uc : ℚbarˣ := Units.mk0 c hc0 with huc
  have hC : (⟨uc, 0, 0, 0⟩ : VariableChange ℚbar) • Eex1728.baseChange ℚbar =
      (fibreCurve 1728).baseChange ℚbar := by
    rw [Eex1728_baseChange, fibreCurve_1728]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [variableChange_a₁, Eex1728, WeierstrassCurve.ofJ1728]
    · simp [variableChange_a₂, Eex1728, WeierstrassCurve.ofJ1728]
    · simp [variableChange_a₃, Eex1728, WeierstrassCurve.ofJ1728]
    · rw [variableChange_a₄]
      simp only [Eex1728, WeierstrassCurve.ofJ1728, Units.val_inv_eq_inv_val, huc, Units.val_mk0,
        zero_mul, mul_zero, sub_zero, add_zero]
      have hc4 : c ^ 4 = -36 := by linear_combination hc
      field_simp
      linear_combination -hc4
    · simp [variableChange_a₆, Eex1728, WeierstrassCurve.ofJ1728]
  obtain ⟨T, hT⟩ := exists_vc_pointEquiv _ hC
  have hTc : ∀ (X Y : ℚbar) (h : (Eex1728.baseChange ℚbar).toAffine.Nonsingular X Y),
      ∃ h', T (.some X Y h) = .some (c⁻¹ ^ 2 * X) (c⁻¹ ^ 3 * Y) h' := by
    intro X Y h
    obtain ⟨h', hh'⟩ := hT X Y h
    have hx : vcXInv (⟨uc, 0, 0, 0⟩ : VariableChange ℚbar) X = c⁻¹ ^ 2 * X := by
      simp only [vcXInv, Units.val_inv_eq_inv_val, huc, Units.val_mk0, sub_zero]
    have hy : vcYInv (⟨uc, 0, 0, 0⟩ : VariableChange ℚbar) X Y = c⁻¹ ^ 3 * Y := by
      simp only [vcYInv, Units.val_inv_eq_inv_val, huc, Units.val_mk0, sub_zero, zero_mul]
    refine ⟨by rw [← hx, ← hy]; exact h', ?_⟩
    rw [hh']
    congr 1
  let ι := T.symm.trans (β.trans T)
  refine ⟨ι, fun v => markingMapE H T (π₀ v), ⟨i, hi, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    set P := T.symm (.some x y hxy) with hP
    have hTP : T P = .some x y hxy := by rw [hP, AddEquiv.apply_symm_apply]
    cases hP' : P with
    | zero =>
      rw [hP'] at hTP
      have h0 : T Point.zero = 0 := map_zero T
      rw [h0] at hTP
      cases hTP
    | some X Y hXY =>
      rw [hP'] at hTP
      obtain ⟨h1, e1⟩ := hTc X Y hXY
      rw [e1] at hTP
      have hxX := (Point.some.inj hTP).1
      have hyY := (Point.some.inj hTP).2
      obtain ⟨h2, e2⟩ := hβc X Y hXY
      obtain ⟨h3, e3⟩ := hTc _ _ h2
      have : ι (.some x y hxy) = .some (c⁻¹ ^ 2 * -X) (c⁻¹ ^ 3 * (i * Y)) h3 := by
        show T (β (T.symm _)) = _
        rw [← hP, hP', e2, e3]
      refine ⟨by rw [← hxX, ← hyY]; convert h3 using 1 <;> ring, ?_⟩
      rw [this]
      congr 1
      · rw [← hxX]
        ring
      · rw [← hyY]
        ring
  · intro P
    show T (β (T.symm (T (β (T.symm P))))) = -P
    rw [AddEquiv.symm_apply_apply, hββ, map_neg, AddEquiv.apply_symm_apply]
  · intro v v' h
    apply hinj v v'
    rcases h with h | h
    · left
      have := congrArg (markingMapE H T.symm) h
      rwa [markingMapE_symm, markingMapE_symm] at this
    · right
      rw [← markingMapE_conj] at h
      have := congrArg (markingMapE H T.symm) h
      rwa [markingMapE_symm, markingMapE_symm] at this
  · intro s
    obtain ⟨v, hv | hv⟩ := hsurj (markingMapE H T.symm s)
    · refine ⟨v, Or.inl ?_⟩
      show markingMapE H T (π₀ v) = s
      rw [hv, markingMapE_symm']
    · refine ⟨v, Or.inr ?_⟩
      show markingMapE H T (π₀ v) = _
      rw [hv, markingMapE_conj, markingMapE_symm']

open scoped Classical in
include κ in
/-- **E4. The fibre over `j = 0` on `E_0 = ofJ 0`.** -/
theorem fibre_0 (hM2 : 2 ≤ M) :
    ∃ (ω : ((fibreCurve 0).baseChange ℚbar).toAffine.Point ≃+
        ((fibreCurve 0).baseChange ℚbar).toAffine.Point)
      (π : PlaceOver M H 0 → Marking M H 0),
      (∃ ζ : ℚbar, ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧
        ∀ (x y : ℚbar) (hxy : ((fibreCurve 0).baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', ω (.some x y hxy) = .some (ζ * x) y h') ∧
      (∀ P, ω (ω (ω P)) = P) ∧
      (∀ v v' : PlaceOver M H 0, (π v' = π v ∨ π v' = markingMap H ω (π v) ∨
          π v' = markingMap H ω (markingMap H ω (π v))) → v = v') ∧
      ∀ s : Marking M H 0,
        ∃ v, π v = s ∨ π v = markingMap H ω s ∨ π v = markingMap H ω (markingMap H ω s) := by
  obtain ⟨β, π₀, ⟨q, hq3, hq1, hβc⟩, hβββ, hinj, hsurj, -, -⟩ := fibre_0_core M H κ hM2
  -- `t² = -2·1728⁴`, `u³ = 2 t`.
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C (2 * 1728 ^ 4 : ℚbar))
    (by rw [Polynomial.degree_X_pow_add_C (by norm_num)]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at ht
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C (2 * t))
    (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hu
  have hu3 : u ^ 3 = 2 * t := by linear_combination hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    norm_num at hu3
    exact ht0 hu3
  set uu : ℚbarˣ := Units.mk0 u hu0 with huu
  have hC : (⟨uu, 0, 0, t⟩ : VariableChange ℚbar) • Eex0.baseChange ℚbar =
      (fibreCurve 0).baseChange ℚbar := by
    rw [Eex0_baseChange, fibreCurve_zero]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [variableChange_a₁, Eex0, WeierstrassCurve.ofJ0]
    · simp [variableChange_a₂, Eex0, WeierstrassCurve.ofJ0]
    · rw [variableChange_a₃]
      simp only [Eex0, WeierstrassCurve.ofJ0, Units.val_inv_eq_inv_val, huu, Units.val_mk0,
        zero_mul, add_zero, zero_add]
      field_simp
      linear_combination -hu3
    · simp [variableChange_a₄, Eex0, WeierstrassCurve.ofJ0]
    · rw [variableChange_a₆]
      simp only [Eex0, WeierstrassCurve.ofJ0, Units.val_inv_eq_inv_val, huu, Units.val_mk0,
        zero_mul, mul_zero, add_zero, sub_zero]
      have ht2 : t ^ 2 = -2 * 1728 ^ 4 := by linear_combination ht
      rw [show -2 * (1728 : ℚbar) ^ 4 + 0 ^ 3 - t ^ 2 = 0 by rw [ht2]; ring]
      ring
  obtain ⟨T, hT⟩ := exists_vc_pointEquiv _ hC
  have hTc : ∀ (X Y : ℚbar) (h : (Eex0.baseChange ℚbar).toAffine.Nonsingular X Y),
      ∃ h', T (.some X Y h) = .some (u⁻¹ ^ 2 * X) (u⁻¹ ^ 3 * (Y - t)) h' := by
    intro X Y h
    obtain ⟨h', hh'⟩ := hT X Y h
    have hx : vcXInv (⟨uu, 0, 0, t⟩ : VariableChange ℚbar) X = u⁻¹ ^ 2 * X := by
      simp only [vcXInv, Units.val_inv_eq_inv_val, huu, Units.val_mk0, sub_zero]
    have hy : vcYInv (⟨uu, 0, 0, t⟩ : VariableChange ℚbar) X Y = u⁻¹ ^ 3 * (Y - t) := by
      simp only [vcYInv, Units.val_inv_eq_inv_val, huu, Units.val_mk0, sub_zero, zero_mul]
    refine ⟨by rw [← hx, ← hy]; exact h', ?_⟩
    rw [hh']
    congr 1
  let ω := T.symm.trans (β.trans T)
  refine ⟨ω, fun v => markingMapE H T (π₀ v), ⟨q, hq3, hq1, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    set P := T.symm (.some x y hxy) with hP
    have hTP : T P = .some x y hxy := by rw [hP, AddEquiv.apply_symm_apply]
    cases hP' : P with
    | zero =>
      rw [hP'] at hTP
      have h0 : T Point.zero = 0 := map_zero T
      rw [h0] at hTP
      cases hTP
    | some X Y hXY =>
      rw [hP'] at hTP
      obtain ⟨h1, e1⟩ := hTc X Y hXY
      rw [e1] at hTP
      have hxX := (Point.some.inj hTP).1
      have hyY := (Point.some.inj hTP).2
      obtain ⟨h2, e2⟩ := hβc X Y hXY
      obtain ⟨h3, e3⟩ := hTc _ _ h2
      have : ω (.some x y hxy) = .some (u⁻¹ ^ 2 * (q * X)) (u⁻¹ ^ 3 * (Y - t)) h3 := by
        show T (β (T.symm _)) = _
        rw [← hP, hP', e2, e3]
      refine ⟨by rw [← hxX, ← hyY]; convert h3 using 1; ring, ?_⟩
      rw [this]
      congr 1
      rw [← hxX]
      ring
  · intro P
    show T (β (T.symm (T (β (T.symm (T (β (T.symm P)))))))) = P
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hβββ, AddEquiv.apply_symm_apply]
  · intro v v' h
    apply hinj v v'
    rcases h with h | h | h
    · left
      have := congrArg (markingMapE H T.symm) h
      rwa [markingMapE_symm, markingMapE_symm] at this
    · right; left
      rw [← markingMapE_conj] at h
      have := congrArg (markingMapE H T.symm) h
      rwa [markingMapE_symm, markingMapE_symm] at this
    · right; right
      rw [← markingMapE_conj, ← markingMapE_conj] at h
      have := congrArg (markingMapE H T.symm) h
      rwa [markingMapE_symm, markingMapE_symm] at this
  · intro s
    obtain ⟨v, hv | hv | hv⟩ := hsurj (markingMapE H T.symm s)
    · refine ⟨v, Or.inl ?_⟩
      show markingMapE H T (π₀ v) = s
      rw [hv, markingMapE_symm']
    · refine ⟨v, Or.inr (Or.inl ?_)⟩
      show markingMapE H T (π₀ v) = _
      rw [hv, markingMapE_conj, markingMapE_symm']
    · refine ⟨v, Or.inr (Or.inr ?_)⟩
      show markingMapE H T (π₀ v) = _
      rw [hv, markingMapE_conj, markingMapE_conj, markingMapE_symm']

end Paper60.Descent

#print axioms Paper60.Descent.fibre_1728
#print axioms Paper60.Descent.fibre_0
