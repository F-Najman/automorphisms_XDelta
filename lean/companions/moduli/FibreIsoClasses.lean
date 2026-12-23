import FibreAut
import FibreLocus

/-!
# Places over a finite `j` and isomorphism classes of marked pairs

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026); the passage from markings of
the chosen models to isomorphism classes of pairs (queue items U1/R5, the "next lemma" of the
finite-fibre note).

* `MarkedPair M H a`: an elliptic curve `E/ℚbar` with `j(E) = a` and a class `±H·Q` of points of
  exact order `M`.
* `PairIso`: a change of variables `C` with `C • E = E'` whose point map carries the marking to the
  marking. It is an equivalence relation (`pairIso_equivalence`); `IsoClass M H a` is the quotient.
* `pairs_classified`: if `E₀` has `j = a` and the automorphisms of `E₀` act on markings exactly
  through `G`, then every pair is isomorphic to one on `E₀`, and two pairs on `E₀` are isomorphic
  iff the markings differ by `G`. The hypotheses hold for the chosen models (`FibreAut`).
* **`coarse_fibre_equiv_isoClasses`**: for every `a ∈ ℚbar` (and `M ≥ 2`), the places of `F_H`
  over `j = a` are in bijection with the isomorphism classes of marked pairs with `j(E) = a`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort
  SemilinearAut

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH)

local notation "ℚbar" => AlgebraicClosure ℚ

section VC

variable {F : Type*} [Field F]

theorem vcXInv_one (x : F) : vcXInv (1 : VariableChange F) x = x := by
  simp [vcXInv, VariableChange.one_def]

theorem vcYInv_one (x y : F) : vcYInv (1 : VariableChange F) x y = y := by
  simp [vcYInv, VariableChange.one_def]

theorem vcXInv_mul (C C' : VariableChange F) (x : F) :
    vcXInv (C * C') x = vcXInv C (vcXInv C' x) := by
  have hu := C.u.ne_zero
  have hu' := C'.u.ne_zero
  simp only [vcXInv, VariableChange.mul_def, Units.val_inv_eq_inv_val, Units.val_mul]
  field_simp
  ring

theorem vcYInv_mul (C C' : VariableChange F) (x y : F) :
    vcYInv (C * C') x y = vcYInv C (vcXInv C' x) (vcYInv C' x y) := by
  have hu := C.u.ne_zero
  have hu' := C'.u.ne_zero
  simp only [vcXInv, vcYInv, VariableChange.mul_def, Units.val_inv_eq_inv_val, Units.val_mul]
  field_simp
  ring

end VC

section Points

variable {W W' : WeierstrassCurve ℚbar} [DecidableEq ℚbar]

/-- Additive maps with the same coordinate formula agree. -/
theorem point_eq_of_coords (fx : ℚbar → ℚbar) (fy : ℚbar → ℚbar → ℚbar)
    (T T' : W.toAffine.Point →+ W'.toAffine.Point)
    (hT : ∀ (x y : ℚbar) (h : W.toAffine.Nonsingular x y),
      ∃ h', T (.some x y h) = .some (fx x) (fy x y) h')
    (hT' : ∀ (x y : ℚbar) (h : W.toAffine.Nonsingular x y),
      ∃ h', T' (.some x y h) = .some (fx x) (fy x y) h') (P : W.toAffine.Point) : T P = T' P := by
  cases P with
  | zero =>
    have h0 : T Point.zero = 0 := map_zero T
    have h0' : T' Point.zero = 0 := map_zero T'
    rw [h0, h0']
  | some x y h =>
    obtain ⟨h1, e1⟩ := hT x y h
    obtain ⟨h2, e2⟩ := hT' x y h
    rw [e1, e2]

end Points

section Pairs

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- A marked pair over `j = a`: an elliptic curve `E/ℚbar` with `j(E) = a` and a class `±H·Q`
of points of exact order `M`. -/
structure MarkedPair (a : ℚbar) where
  E : WeierstrassCurve ℚbar
  [isElliptic : E.IsElliptic]
  hj : E.j = a
  s : XH E.toAffine.Point M H

attribute [instance] MarkedPair.isElliptic

open scoped Classical in
/-- Isomorphism of marked pairs: a change of variables carrying the curve and the marking. -/
def PairIso {a : ℚbar} (p q : MarkedPair M H a) : Prop :=
  ∃ (C : VariableChange ℚbar) (_ : C • p.E = q.E)
    (T : p.E.toAffine.Point ≃+ q.E.toAffine.Point),
    (∀ (x y : ℚbar) (hxy : p.E.toAffine.Nonsingular x y),
      ∃ h', T (.some x y hxy) = .some (vcXInv C x) (vcYInv C x y) h') ∧
    markingMapE H T p.s = q.s

open scoped Classical in
theorem pairIso_equivalence (a : ℚbar) : Equivalence (PairIso M H (a := a)) := by
  refine ⟨fun p => ?_, fun {p q} hpq => ?_, fun {p q r} hpq hqr => ?_⟩
  · refine ⟨1, one_smul _ _, AddEquiv.refl _, fun x y hxy => ⟨?_, ?_⟩, ?_⟩
    · rw [vcXInv_one, vcYInv_one]
      exact hxy
    · rw [AddEquiv.refl_apply]
      congr 1
      · exact (vcXInv_one x).symm
      · exact (vcYInv_one x y).symm
    · apply Subtype.ext
      rw [markingMapE_val]
      exact Set.image_id _
  · obtain ⟨C, hC, T, hT, hs⟩ := hpq
    have hC' : C⁻¹ • q.E = p.E := by rw [← hC, inv_smul_smul]
    refine ⟨C⁻¹, hC', T.symm, fun x y hxy => ?_, ?_⟩
    · set P := T.symm (.some x y hxy) with hP
      have hTP : T P = .some x y hxy := by rw [hP, AddEquiv.apply_symm_apply]
      cases hP' : P with
      | zero =>
        rw [hP'] at hTP
        have h0 : T Point.zero = 0 := map_zero T
        rw [h0] at hTP
        cases hTP
      | some X Y hXY =>
        rw [hP'] at hTP
        obtain ⟨h1, e1⟩ := hT X Y hXY
        rw [e1] at hTP
        have hx := (Point.some.inj hTP).1
        have hy := (Point.some.inj hTP).2
        have hX : vcXInv C⁻¹ x = X := by
          rw [← hx, ← vcXInv_mul, inv_mul_cancel, vcXInv_one]
        have hY : vcYInv C⁻¹ x y = Y := by
          rw [← hx, ← hy, ← vcYInv_mul, inv_mul_cancel, vcYInv_one]
        refine ⟨by rw [hX, hY]; exact hXY, ?_⟩
        congr 1
        · exact hX.symm
        · exact hY.symm
    · rw [← hs, markingMapE_symm]
  · obtain ⟨C₁, h₁, T₁, hT₁, hs₁⟩ := hpq
    obtain ⟨C₂, h₂, T₂, hT₂, hs₂⟩ := hqr
    refine ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂], T₁.trans T₂, fun x y hxy => ?_, ?_⟩
    · obtain ⟨h1, e1⟩ := hT₁ x y hxy
      obtain ⟨h2, e2⟩ := hT₂ _ _ h1
      refine ⟨by rw [vcXInv_mul, vcYInv_mul]; exact h2, ?_⟩
      rw [AddEquiv.trans_apply, e1, e2]
      congr 1
      · exact (vcXInv_mul _ _ _).symm
      · exact (vcYInv_mul _ _ _ _).symm
    · rw [← hs₂, ← hs₁]
      apply Subtype.ext
      rw [markingMapE_val, markingMapE_val, markingMapE_val, Set.image_image]
      rfl

/-- The setoid of isomorphic marked pairs. -/
def pairSetoid (a : ℚbar) : Setoid (MarkedPair M H a) :=
  ⟨PairIso M H, pairIso_equivalence M H a⟩

/-- Isomorphism classes of marked pairs `(E, ±H·Q)` with `j(E) = a`. -/
abbrev IsoClass (a : ℚbar) := Quotient (pairSetoid M H a)

open scoped Classical in
theorem markingMapE_of_pointwise {A : Type*} [AddCommGroup A] (T γ : A ≃+ A)
    (h : ∀ P, T P = γ P) (s : XH A M H) : markingMapE H T s = markingMap H γ s := by
  apply Subtype.ext
  rw [markingMapE_val, markingMap_val]
  have : (T : A → A) = γ := funext h
  rw [this]

open scoped Classical in
theorem markingMapE_of_pointwise_neg {A : Type*} [AddCommGroup A] (T γ : A ≃+ A)
    (h : ∀ P, T P = -γ P) (s : XH A M H) : markingMapE H T s = markingMap H γ s := by
  have h1 : markingMapE H T s = markingMap H (γ.trans (AddEquiv.neg A)) s :=
    markingMapE_of_pointwise M H T _ (fun P => by rw [h]; rfl) s
  rw [h1, ← markingMap_comp, markingMap_neg]

open scoped Classical in
/-- **Classification of marked pairs by a model.** -/
theorem pairs_classified {a : ℚbar} (E₀ : WeierstrassCurve ℚbar) [E₀.IsElliptic] (hE₀ : E₀.j = a)
    (G : Set (E₀.toAffine.Point ≃+ E₀.toAffine.Point))
    (hG : ∀ (C : VariableChange ℚbar) (_ : C • E₀ = E₀)
      (T : E₀.toAffine.Point ≃+ E₀.toAffine.Point),
      (∀ (x y : ℚbar) (hxy : E₀.toAffine.Nonsingular x y),
        ∃ h', T (.some x y hxy) = .some (vcXInv C x) (vcYInv C x y) h') →
      ∃ γ ∈ G, ∀ s, markingMapE H T s = markingMap H γ s)
    (hG' : ∀ γ ∈ G, ∃ (C : VariableChange ℚbar) (_ : C • E₀ = E₀),
      ∀ (x y : ℚbar) (hxy : E₀.toAffine.Nonsingular x y),
        ∃ h', γ (.some x y hxy) = .some (vcXInv C x) (vcYInv C x y) h') :
    (∀ p : MarkedPair M H a, ∃ s, PairIso M H p ⟨E₀, hE₀, s⟩) ∧
    ∀ s s' : XH E₀.toAffine.Point M H,
      PairIso M H (⟨E₀, hE₀, s⟩ : MarkedPair M H a) ⟨E₀, hE₀, s'⟩ ↔
        ∃ γ ∈ G, s' = markingMap H γ s := by
  refine ⟨fun p => ?_, fun s s' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq p.E E₀ (p.hj.trans hE₀.symm)
    obtain ⟨T, hT⟩ := exists_vc_pointEquiv C hC
    exact ⟨markingMapE H T p.s, C, hC, T, hT, rfl⟩
  · obtain ⟨C, hC, T, hT, hs⟩ := h
    obtain ⟨γ, hγ, hγs⟩ := hG C hC T hT
    exact ⟨γ, hγ, hs.symm.trans (hγs s)⟩
  · obtain ⟨γ, hγ, rfl⟩ := h
    obtain ⟨C, hC, hγC⟩ := hG' γ hγ
    refine ⟨C, hC, γ, hγC, ?_⟩
    apply Subtype.ext
    rw [markingMapE_val, markingMap_val]

end Pairs

section Models

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- The scaling `⟨u, 0, 0, 0⟩` acts by `(u⁻² x, u⁻³ y)`. -/
theorem vc_scale_coords (u : ℚbarˣ) (x y : ℚbar) :
    vcXInv (⟨u, 0, 0, 0⟩ : VariableChange ℚbar) x = ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 2 * x ∧
      vcYInv (⟨u, 0, 0, 0⟩ : VariableChange ℚbar) x y = ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 3 * y := by
  simp [vcXInv, vcYInv]

theorem fibreCurve_baseChange_self (a : ℚbar) : (fibreCurve a).baseChange ℚbar = fibreCurve a := by
  change (fibreCurve a).map (algebraMap ℚbar ℚbar) = _
  rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]

instance (a : ℚbar) : ((fibreCurve a).baseChange ℚbar).IsElliptic := by
  rw [fibreCurve_baseChange_self]
  infer_instance

theorem fibreCurve_baseChange_j (a : ℚbar) : ((fibreCurve a).baseChange ℚbar).j = a := by
  have key : ∀ (W : WeierstrassCurve ℚbar) [W.IsElliptic], W = fibreCurve a → W.j = a := by
    intro W _ h
    subst h
    exact WeierstrassCurve.ofJ_j a
  exact key _ (fibreCurve_baseChange_self a)

open scoped Classical in
theorem classify_ordinary {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) :
    (∀ p : MarkedPair M H a, ∃ s, PairIso M H p ⟨_, fibreCurve_baseChange_j a, s⟩) ∧
    ∀ s s' : XH ((fibreCurve a).baseChange ℚbar).toAffine.Point M H,
      PairIso M H (⟨_, fibreCurve_baseChange_j a, s⟩ : MarkedPair M H a)
        ⟨_, fibreCurve_baseChange_j a, s'⟩ ↔
        ∃ γ ∈ ({AddEquiv.refl _} : Set (((fibreCurve a).baseChange ℚbar).toAffine.Point ≃+
          ((fibreCurve a).baseChange ℚbar).toAffine.Point)), s' = markingMap H γ s := by
  apply pairs_classified M H _ (fibreCurve_baseChange_j a)
  · intro C hC T hT
    refine ⟨AddEquiv.refl _, rfl, fun s => ?_⟩
    rcases aut_ordinary ha0 ha1 C hC T.toAddMonoidHom hT with h | h
    · exact markingMapE_of_pointwise M H T (AddEquiv.refl _) (fun P => h P) s
    · exact markingMapE_of_pointwise_neg M H T (AddEquiv.refl _) (fun P => h P) s
  · rintro γ rfl
    refine ⟨1, one_smul _ _, fun x y hxy => ⟨by rw [vcXInv_one, vcYInv_one]; exact hxy, ?_⟩⟩
    rw [AddEquiv.refl_apply]
    congr 1
    · exact (vcXInv_one x).symm
    · exact (vcYInv_one x y).symm

open scoped Classical in
theorem classify_1728
    (β : (Eex1728.baseChange ℚbar).toAffine.Point ≃+ (Eex1728.baseChange ℚbar).toAffine.Point)
    (hβ : ∃ i : ℚbar, i ^ 2 = -1 ∧
      ∀ (x y : ℚbar) (hxy : (Eex1728.baseChange ℚbar).toAffine.Nonsingular x y),
        ∃ h', β (.some x y hxy) = .some (-x) (i * y) h') :
    (∀ p : MarkedPair M H 1728, ∃ s, PairIso M H p ⟨_, Eex1728_j, s⟩) ∧
    ∀ s s' : XH (Eex1728.baseChange ℚbar).toAffine.Point M H,
      PairIso M H (⟨_, Eex1728_j, s⟩ : MarkedPair M H 1728) ⟨_, Eex1728_j, s'⟩ ↔
        ∃ γ ∈ ({AddEquiv.refl _, β} : Set ((Eex1728.baseChange ℚbar).toAffine.Point ≃+
          (Eex1728.baseChange ℚbar).toAffine.Point)), s' = markingMap H γ s := by
  obtain ⟨i, hi, hβc⟩ := hβ
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hnegY : ∀ x y, (Eex1728.baseChange ℚbar).toAffine.negY x y = -y := by
    intro x y
    rw [Eex1728_baseChange]
    simp [Affine.negY, Eex1728]
  apply pairs_classified M H _ Eex1728_j
  · intro C hC T hT
    rcases aut_1728 C hC T.toAddMonoidHom hT with h | h | ⟨i', hi', hT'⟩
    · exact ⟨AddEquiv.refl _, Or.inl rfl,
        markingMapE_of_pointwise M H T (AddEquiv.refl _) (fun P => h P)⟩
    · exact ⟨AddEquiv.refl _, Or.inl rfl,
        markingMapE_of_pointwise_neg M H T (AddEquiv.refl _) (fun P => h P)⟩
    · have h0 : (i' - i) * (i' + i) = 0 := by linear_combination hi' - hi
      rcases mul_eq_zero.1 h0 with h0 | h0
      · have hii : i' = i := sub_eq_zero.1 h0
        refine ⟨β, Or.inr rfl, markingMapE_of_pointwise M H T β ?_⟩
        refine point_eq_of_coords (fun x => -x) (fun _ y => i * y) T.toAddMonoidHom
          β.toAddMonoidHom (fun x y hxy => ?_) hβc
        subst hii
        exact hT' x y hxy
      · have hii : i' = -i := by linear_combination h0
        refine ⟨β, Or.inr rfl, markingMapE_of_pointwise_neg M H T β fun P => ?_⟩
        cases P with
        | zero =>
          show T 0 = -β 0
          rw [map_zero, map_zero, neg_zero]
        | some x y hxy =>
          obtain ⟨h', e⟩ := hT' x y hxy
          obtain ⟨hb, eb⟩ := hβc x y hxy
          show T.toAddMonoidHom _ = _
          rw [e, eb, Point.neg_some]
          congr 1
          rw [hnegY, hii]
          ring
  · rintro γ (rfl | rfl)
    · refine ⟨1, one_smul _ _, fun x y hxy => ⟨by rw [vcXInv_one, vcYInv_one]; exact hxy, ?_⟩⟩
      rw [AddEquiv.refl_apply]
      congr 1
      · exact (vcXInv_one x).symm
      · exact (vcYInv_one x y).symm
    · set u : ℚbarˣ := Units.mk0 i hi0 with hu
      have hu2 : ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 2 = -1 := by
        rw [Units.val_inv_eq_inv_val, hu, Units.val_mk0, inv_pow, hi]
        norm_num
      have hinv : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by linear_combination -hi)
      have hu3 : ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 3 = i := by
        rw [Units.val_inv_eq_inv_val, hu, Units.val_mk0, hinv]
        linear_combination (-i) * hi
      have hC : (⟨u, 0, 0, 0⟩ : VariableChange ℚbar) • Eex1728.baseChange ℚbar =
          Eex1728.baseChange ℚbar := by
        rw [Eex1728_baseChange]
        refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
        · simp [variableChange_a₁, Eex1728]
        · simp [variableChange_a₂, Eex1728]
        · simp [variableChange_a₃, Eex1728]
        · rw [variableChange_a₄]
          simp only [Eex1728, zero_mul, mul_zero, sub_zero, add_zero]
          rw [show ((u⁻¹ : ℚbarˣ) : ℚbar) ^ 4 = (((u⁻¹ : ℚbarˣ) : ℚbar) ^ 2) ^ 2 by ring, hu2]
          ring
        · simp [variableChange_a₆, Eex1728]
      refine ⟨⟨u, 0, 0, 0⟩, hC, fun x y hxy => ?_⟩
      obtain ⟨h', e⟩ := hβc x y hxy
      obtain ⟨hx, hy⟩ := vc_scale_coords u x y
      rw [hx, hy, hu2, hu3]
      refine ⟨by convert h' using 1; ring, ?_⟩
      rw [e]
      congr 1
      ring

open scoped Classical in
theorem classify_0
    (β : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
    (hβ : ∃ q : ℚbar, q ^ 3 = 1 ∧ q ≠ 1 ∧
      ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
        ∃ h', β (.some x y hxy) = .some (q * x) y h') :
    (∀ p : MarkedPair M H 0, ∃ s, PairIso M H p ⟨_, Eex0_j, s⟩) ∧
    ∀ s s' : XH (Eex0.baseChange ℚbar).toAffine.Point M H,
      PairIso M H (⟨_, Eex0_j, s⟩ : MarkedPair M H 0) ⟨_, Eex0_j, s'⟩ ↔
        ∃ γ ∈ ({AddEquiv.refl _, β, β.trans β} : Set ((Eex0.baseChange ℚbar).toAffine.Point ≃+
          (Eex0.baseChange ℚbar).toAffine.Point)), s' = markingMap H γ s := by
  obtain ⟨q, hq3, hq1, hβc⟩ := hβ
  have hq0 : q ≠ 0 := by
    rintro rfl
    norm_num at hq3
  have hqq : q ^ 2 + q + 1 = 0 := by
    have h : (q - 1) * (q ^ 2 + q + 1) = 0 := by linear_combination hq3
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hq1)
  have hnegY : ∀ x y, (Eex0.baseChange ℚbar).toAffine.negY x y = -y := by
    intro x y
    rw [Eex0_baseChange]
    simp [Affine.negY, Eex0]
  have hββc : ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
      ∃ h', (β.trans β) (.some x y hxy) = .some (q ^ 2 * x) y h' := by
    intro x y hxy
    obtain ⟨h1, e1⟩ := hβc x y hxy
    obtain ⟨h2, e2⟩ := hβc _ _ h1
    refine ⟨by convert h2 using 1; ring, ?_⟩
    rw [AddEquiv.trans_apply, e1, e2]
    congr 1
    ring
  -- The three scalings.
  have hscale : ∀ (w : ℚbar) (hw0 : w ≠ 0), w ^ 6 = 1 →
      ∃ hC : (⟨Units.mk0 w hw0, 0, 0, 0⟩ : VariableChange ℚbar) • Eex0.baseChange ℚbar =
          Eex0.baseChange ℚbar, True := by
    intro w hw0 hw6
    refine ⟨?_, trivial⟩
    rw [Eex0_baseChange]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [variableChange_a₁, Eex0]
    · simp [variableChange_a₂, Eex0]
    · simp [variableChange_a₃, Eex0]
    · simp [variableChange_a₄, Eex0]
    · have hu6 : (((Units.mk0 w hw0)⁻¹ : ℚbarˣ) : ℚbar) ^ 6 = 1 := by
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, hw6, inv_one]
      rw [variableChange_a₆, hu6]
      simp [Eex0]
  apply pairs_classified M H _ Eex0_j
  · intro C hC T hT
    obtain ⟨ζ, η, hζ, hη, hTc⟩ := aut_0 C hC T.toAddMonoidHom hT
    have hζ' : ζ = 1 ∨ ζ = q ∨ ζ = q ^ 2 := by
      have h0 : (ζ - 1) * (ζ - q) * (ζ - q ^ 2) = 0 := by
        linear_combination hζ + (ζ - ζ ^ 2) * hqq + (ζ - 1) * hq3
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact Or.inl (sub_eq_zero.1 h0)
        · exact Or.inr (Or.inl (sub_eq_zero.1 h0))
      · exact Or.inr (Or.inr (sub_eq_zero.1 h0))
    have hη' : η = 1 ∨ η = -1 := by
      have h0 : (η - 1) * (η + 1) = 0 := by linear_combination hη
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact Or.inl (sub_eq_zero.1 h0)
      · exact Or.inr (by linear_combination h0)
    -- `T = η·γ` with `γ ∈ {1, β, β²}` acting on `x` by `ζ`.
    have key : ∀ (γ : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point),
        (∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', γ (.some x y hxy) = .some (ζ * x) y h') →
        ∀ s, markingMapE H T s = markingMap H γ s := by
      intro γ hγ s
      rcases hη' with rfl | rfl
      · refine markingMapE_of_pointwise M H T γ (fun P => ?_) s
        refine point_eq_of_coords (fun x => ζ * x) (fun _ y => y) T.toAddMonoidHom
          γ.toAddMonoidHom (fun x y hxy => ?_) hγ P
        obtain ⟨h', e⟩ := hTc x y hxy
        refine ⟨by convert h' using 1; ring, ?_⟩
        rw [e]
        congr 1
        ring
      · refine markingMapE_of_pointwise_neg M H T γ (fun P => ?_) s
        cases P with
        | zero =>
          show T 0 = -γ 0
          rw [map_zero, map_zero, neg_zero]
        | some x y hxy =>
          obtain ⟨h', e⟩ := hTc x y hxy
          obtain ⟨hb, eb⟩ := hγ x y hxy
          show T.toAddMonoidHom _ = _
          rw [e, eb, Point.neg_some]
          congr 1
          rw [hnegY]
          ring
    rcases hζ' with rfl | rfl | rfl
    · refine ⟨AddEquiv.refl _, Or.inl rfl, key _ fun x y hxy => ⟨by rw [one_mul]; exact hxy, ?_⟩⟩
      rw [AddEquiv.refl_apply]
      congr 1
      ring
    · exact ⟨β, Or.inr (Or.inl rfl), key β hβc⟩
    · exact ⟨β.trans β, Or.inr (Or.inr rfl), key _ hββc⟩
  · rintro γ (rfl | rfl | rfl)
    · refine ⟨1, one_smul _ _, fun x y hxy => ⟨by rw [vcXInv_one, vcYInv_one]; exact hxy, ?_⟩⟩
      rw [AddEquiv.refl_apply]
      congr 1
      · exact (vcXInv_one x).symm
      · exact (vcYInv_one x y).symm
    · -- `u = q`: `u⁻² = q`, `u⁻³ = 1`.
      obtain ⟨hC, -⟩ := hscale q hq0 (by linear_combination (q ^ 3 + 1) * hq3)
      refine ⟨_, hC, fun x y hxy => ?_⟩
      obtain ⟨h', e⟩ := hβc x y hxy
      obtain ⟨hx, hy⟩ := vc_scale_coords (Units.mk0 q hq0) x y
      have hu2 : ((Units.mk0 q hq0)⁻¹ : ℚbarˣ).val ^ 2 = q := by
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]
        field_simp
        linear_combination -hq3
      have hu3 : ((Units.mk0 q hq0)⁻¹ : ℚbarˣ).val ^ 3 = 1 := by
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, hq3, inv_one]
      rw [hx, hy, hu2, hu3, one_mul]
      exact ⟨h', e⟩
    · -- `u = q²`: `u⁻² = q²`, `u⁻³ = 1`.
      have hq20 : q ^ 2 ≠ 0 := pow_ne_zero _ hq0
      obtain ⟨hC, -⟩ := hscale (q ^ 2) hq20 (by linear_combination (q ^ 9 + q ^ 6 + q ^ 3 + 1) * hq3)
      refine ⟨_, hC, fun x y hxy => ?_⟩
      obtain ⟨h', e⟩ := hββc x y hxy
      obtain ⟨hx, hy⟩ := vc_scale_coords (Units.mk0 (q ^ 2) hq20) x y
      have hu2 : ((Units.mk0 (q ^ 2) hq20)⁻¹ : ℚbarˣ).val ^ 2 = q ^ 2 := by
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]
        field_simp
        linear_combination (-(q ^ 3) - 1) * hq3
      have hu3 : ((Units.mk0 (q ^ 2) hq20)⁻¹ : ℚbarˣ).val ^ 3 = 1 := by
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
          show (q ^ 2) ^ 3 = (q ^ 3) ^ 2 by ring, hq3, one_pow, inv_one]
      rw [hx, hy, hu2, hu3, one_mul]
      exact ⟨h', e⟩

end Models

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
/-- From a classification of the fibre by a model and of the pairs by the same model. -/
theorem equiv_of_classified {a : ℚbar} (E₀ : WeierstrassCurve ℚbar) [E₀.IsElliptic]
    (hE₀ : E₀.j = a) (G : Set (E₀.toAffine.Point ≃+ E₀.toAffine.Point))
    (π : PlaceOver M H a → XH E₀.toAffine.Point M H)
    (hinj : ∀ v v' : PlaceOver M H a, (∃ γ ∈ G, π v' = markingMap H γ (π v)) → v = v')
    (hsurj : ∀ s, ∃ v, ∃ γ ∈ G, π v = markingMap H γ s)
    (hp : ∀ p : MarkedPair M H a, ∃ s, PairIso M H p ⟨E₀, hE₀, s⟩)
    (hiso : ∀ s s' : XH E₀.toAffine.Point M H,
      PairIso M H (⟨E₀, hE₀, s⟩ : MarkedPair M H a) ⟨E₀, hE₀, s'⟩ ↔
        ∃ γ ∈ G, s' = markingMap H γ s) :
    Nonempty (PlaceOver M H a ≃ IsoClass M H a) := by
  let Ψ : PlaceOver M H a → IsoClass M H a := fun v =>
    Quotient.mk (pairSetoid M H a) ⟨E₀, hE₀, π v⟩
  have hΨinj : Function.Injective Ψ := by
    intro v v' h
    have h' : PairIso M H (⟨E₀, hE₀, π v⟩ : MarkedPair M H a) ⟨E₀, hE₀, π v'⟩ :=
      Quotient.exact h
    exact hinj v v' ((hiso _ _).1 h')
  have hΨsurj : Function.Surjective Ψ := by
    intro c
    induction c using Quotient.inductionOn with
    | h p =>
      obtain ⟨s, hs⟩ := hp p
      obtain ⟨v, γ, hγ, hv⟩ := hsurj s
      refine ⟨v, Quotient.sound ?_⟩
      have h2 : PairIso M H (⟨E₀, hE₀, s⟩ : MarkedPair M H a) ⟨E₀, hE₀, π v⟩ :=
        (hiso _ _).2 ⟨γ, hγ, hv⟩
      exact (pairIso_equivalence M H a).symm ((pairIso_equivalence M H a).trans hs h2)
  exact ⟨Equiv.ofBijective Ψ ⟨hΨinj, hΨsurj⟩⟩

open scoped Classical in
include κ in
/-- **The coarse fibre over `j = a` is the set of isomorphism classes of marked pairs.** For every
`a ∈ ℚbar`, the places of `F_H` over `j = a` are in bijection with the isomorphism classes of pairs
`(E, ±H·Q)`, `E/ℚbar` elliptic with `j(E) = a` and `Q` of exact order `M`. -/
theorem coarse_fibre_equiv_isoClasses (hM2 : 2 ≤ M) (a : ℚbar) :
    Nonempty (PlaceOver M H a ≃ IsoClass M H a) := by
  obtain ⟨hord, h1728, h0⟩ := finite_locus_equivariant M H κ hM2
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨β, π, -, hβ, ⟨hinj, hsurj, -⟩, -, -⟩ := h0
    obtain ⟨hp, hiso⟩ := classify_0 M H β hβ
    exact equiv_of_classified M H _ Eex0_j _ π hinj hsurj hp hiso
  by_cases ha1 : a = 1728
  · subst ha1
    obtain ⟨β, π, -, hβ, ⟨hinj, hsurj, -⟩, -, -⟩ := h1728
    obtain ⟨hp, hiso⟩ := classify_1728 M H β hβ
    exact equiv_of_classified M H _ Eex1728_j _ π hinj hsurj hp hiso
  · obtain ⟨π, ⟨hinj, hsurj, -⟩, -, -, -⟩ := hord a ha0 ha1
    obtain ⟨hp, hiso⟩ := classify_ordinary M H ha0 ha1
    exact equiv_of_classified M H _ (fibreCurve_baseChange_j a) _ π hinj hsurj hp hiso

end Paper60.Descent

#print axioms Paper60.Descent.pairIso_equivalence
#print axioms Paper60.Descent.pairs_classified
#print axioms Paper60.Descent.classify_ordinary
#print axioms Paper60.Descent.classify_1728
#print axioms Paper60.Descent.classify_0
#print axioms Paper60.Descent.coarse_fibre_equiv_isoClasses
