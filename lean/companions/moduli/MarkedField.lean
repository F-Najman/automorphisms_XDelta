import MarkedBijection
import CoeffRingHom

/-!
# The rational function field of the generic marked pair

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), after Codex's
`Paper60-Claude-marked-field.md`.

For a point `P` of exact order `M` of `E₀(Ω)` the orbit polynomial is
`B_P(T) = ∏_{u ∈ H} (T - W_E(u P))`, where `W_E(Q) = c₄ (12 x(Q) + b₂) / c₆` is the Weber value,
and `L_P = k₀(coefficients of B_P) ⊆ Ω`.

* `orbitPoly_eq_of_orb_eq`: `B_P` depends only on the class `±H·P`.
* `mem_orbitField_iff`: if `Ω / k₀` is Galois, `L_P` is the fixed field of the stabilizer of the
  class `±H·P` in `Aut(Ω/k₀)`.
* `exists_twisted_orbit_coeff`: the coefficients of the Fourier orbit polynomial
  `∏_{u ∈ H} (T - W_u)` (in `F_H`) and `j` are invariant under every
  `cyclotomicDiamondGalois M H κ r`.
* `generic_marked_field`: for the generic curve `ofJ X` over `K = ℚ(X)` and
  `Ω = \overline{ℚbar(X)}`, the marked bijection `Φ` of `generic_marked_bijection` satisfies
  `Φ_s(F^tw) = L_s = Ω^{Stab(s)}`, where `F^tw ⊆ F_H` is the subfield fixed by all the twisted
  actions `cyclotomicDiamondGalois M H κ r`, and `Φ_s(j) = X`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort
open scoped MatrixGroups

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH mem_orb_self orb_eq_of_mem image_orb exists_of_mem_Hpm val_mul_nsmul val_neg_one_nsmul
    nsmul_of_addOrderOf_eq mem_Hpm_of_mem neg_one_mem_Hpm nsmul_val_nsmul_eq_zero val_one_nsmul
    exists_gamma0_diag gamma0Units_eq_of_entry mem_GammaH_of_gamma0Units_mem)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section OrbitPolynomial

variable {k₀ Ω : Type*} [Field k₀] [Field Ω] [DecidableEq Ω] [Algebra k₀ Ω]
  (E₀ : WeierstrassCurve k₀)

/-- The Weber value `c₄ (12 x + b₂) / c₆` of a point of `E₀(Ω)`, and `0` at the origin. -/
def weberValue : (E₀.baseChange Ω).toAffine.Point → Ω
  | .zero => 0
  | .some x _ _ => (E₀.baseChange Ω).c₄ * (12 * x + (E₀.baseChange Ω).b₂) / (E₀.baseChange Ω).c₆

theorem weberValue_some {x y : Ω} (h : (E₀.baseChange Ω).toAffine.Nonsingular x y) :
    weberValue E₀ (.some x y h) =
      (E₀.baseChange Ω).c₄ * (12 * x + (E₀.baseChange Ω).b₂) / (E₀.baseChange Ω).c₆ :=
  rfl

theorem weberValue_neg (Q : (E₀.baseChange Ω).toAffine.Point) :
    weberValue E₀ (-Q) = weberValue E₀ Q := by
  cases Q with
  | zero => rfl
  | some x y h => rw [Point.neg_some]; rfl

theorem weberValue_map (σ : Ω →ₐ[k₀] Ω) (Q : (E₀.baseChange Ω).toAffine.Point) :
    weberValue E₀ (Point.map σ Q) = σ (weberValue E₀ Q) := by
  cases Q with
  | zero => exact (map_zero σ).symm
  | some x y h =>
    rw [Point.map_some, weberValue_some, weberValue_some]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_c₆, map_div₀, map_mul, map_add, map_ofNat, AlgHom.commutes]

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- The orbit polynomial `B_P(T) = ∏_{u ∈ H} (T - W_E(u P))`. -/
def orbitPoly (P : (E₀.baseChange Ω).toAffine.Point) : Polynomial Ω :=
  ∏ u : H, (Polynomial.X - Polynomial.C (weberValue E₀ (((u : (ZMod M)ˣ) : ZMod M).val • P)))

/-- The field `L_P = k₀(coefficients of B_P)`. -/
def orbitField (P : (E₀.baseChange Ω).toAffine.Point) : IntermediateField k₀ Ω :=
  IntermediateField.adjoin k₀ (Set.range (orbitPoly E₀ M H P).coeff)

theorem orbitPoly_map (σ : Ω →ₐ[k₀] Ω) (P : (E₀.baseChange Ω).toAffine.Point) :
    (orbitPoly E₀ M H P).map (σ : Ω →+* Ω) = orbitPoly E₀ M H (Point.map σ P) := by
  rw [orbitPoly, orbitPoly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← map_nsmul (Point.map σ),
    weberValue_map]
  rfl

theorem orbitPoly_neg (P : (E₀.baseChange Ω).toAffine.Point) :
    orbitPoly E₀ M H (-P) = orbitPoly E₀ M H P := by
  unfold orbitPoly
  simp only [smul_neg, weberValue_neg]

open scoped Classical in
theorem orbitPoly_smul_of_mem {P : (E₀.baseChange Ω).toAffine.Point} (hP : M • P = 0)
    {h : (ZMod M)ˣ} (hh : h ∈ H) :
    orbitPoly E₀ M H ((h : ZMod M).val • P) = orbitPoly E₀ M H P := by
  unfold orbitPoly
  refine Fintype.prod_equiv (Equiv.mulRight (⟨h, hh⟩ : H)) _ _ fun u => ?_
  rw [Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul, val_mul_nsmul hP]

/-- `B_P` depends only on the class `±H·P`. -/
theorem orbitPoly_eq_of_mem {P Q : (E₀.baseChange Ω).toAffine.Point} (hP : M • P = 0)
    (hQ : Q ∈ orb H P) : orbitPoly E₀ M H Q = orbitPoly E₀ M H P := by
  obtain ⟨v, hv, rfl⟩ := hQ
  obtain ⟨h, hh, rfl | rfl⟩ := exists_of_mem_Hpm H hv
  · exact orbitPoly_smul_of_mem E₀ M H hP hh
  · rw [Units.val_mul, mul_comm, val_mul_nsmul hP, Units.val_neg, Units.val_one,
      val_neg_one_nsmul (nsmul_val_nsmul_eq_zero hP _), orbitPoly_neg]
    exact orbitPoly_smul_of_mem E₀ M H hP hh

theorem orbitPoly_eq_of_orb_eq {P Q : (E₀.baseChange Ω).toAffine.Point} (hP : addOrderOf P = M)
    (hQ : addOrderOf Q = M) (h : orb H P = orb H Q) : orbitPoly E₀ M H P = orbitPoly E₀ M H Q :=
  orbitPoly_eq_of_mem E₀ M H (nsmul_of_addOrderOf_eq hQ)
    (h ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hP))

theorem exists_eq_some_of_addOrderOf (hM2 : 2 ≤ M) {R : (E₀.baseChange Ω).toAffine.Point}
    (hR : addOrderOf R = M) :
    ∃ (a b : Ω) (h : (E₀.baseChange Ω).toAffine.Nonsingular a b), R = .some a b h := by
  cases R with
  | zero =>
    exfalso
    have h0 : addOrderOf (Point.zero : (E₀.baseChange Ω).toAffine.Point) = 1 := addOrderOf_zero
    omega
  | some a b h => exact ⟨a, b, h, rfl⟩

open scoped Classical in
/-- Equal orbit polynomials force equal classes. -/
theorem mem_orb_of_orbitPoly_eq [CharZero Ω] (hM2 : 2 ≤ M) (hc₄ : (E₀.baseChange Ω).c₄ ≠ 0)
    (hc₆ : (E₀.baseChange Ω).c₆ ≠ 0) {P Q : (E₀.baseChange Ω).toAffine.Point}
    (hP : addOrderOf P = M) (hQ : addOrderOf Q = M)
    (hPQ : orbitPoly E₀ M H P = orbitPoly E₀ M H Q) : Q ∈ orb H P := by
  have hP0 := nsmul_of_addOrderOf_eq hP
  have hroot : (orbitPoly E₀ M H Q).eval (weberValue E₀ Q) = 0 := by
    unfold orbitPoly
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : H))
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, OneMemClass.coe_one,
      Units.val_one, val_one_nsmul (nsmul_of_addOrderOf_eq hQ), sub_self]
  rw [← hPQ] at hroot
  unfold orbitPoly at hroot
  rw [Polynomial.eval_prod] at hroot
  obtain ⟨u, -, hu⟩ := Finset.prod_eq_zero_iff.1 hroot
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu
  have huP : addOrderOf ((((u : (ZMod M)ˣ) : ZMod M)).val • P) = M := by
    rw [Nat.Coprime.addOrderOf_nsmul (by rw [hP]; exact (ZMod.val_coe_unit_coprime _).symm), hP]
  obtain ⟨a, b, h, hQa⟩ := exists_eq_some_of_addOrderOf E₀ M hM2 hQ
  obtain ⟨a', b', h', hPa⟩ := exists_eq_some_of_addOrderOf E₀ M hM2 huP
  rw [hQa, hPa, weberValue_some, weberValue_some, div_left_inj₀ hc₆] at hu
  have haa : a = a' := by
    have h0 : (E₀.baseChange Ω).c₄ * (12 * (a - a')) = 0 := by linear_combination hu
    have h12 : (12 : Ω) ≠ 0 := by norm_num
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hc₄)).resolve_left h12)
  subst haa
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 rfl with hQu | hQu
  · exact ⟨u, mem_Hpm_of_mem H u.2, by rw [hQa, hQu, ← hPa]⟩
  · refine ⟨(u : (ZMod M)ˣ) * (-1), Subgroup.mul_mem _ (mem_Hpm_of_mem H u.2) (neg_one_mem_Hpm H), ?_⟩
    rw [hQa, hQu, ← hPa, Units.val_mul, mul_comm, val_mul_nsmul hP0, Units.val_neg, Units.val_one,
      val_neg_one_nsmul (nsmul_val_nsmul_eq_zero hP0 _)]

/-- `σ` fixes the coefficients of `B_P` exactly when it preserves the class `±H·P`. -/
theorem coeff_fixed_iff [CharZero Ω] (hM2 : 2 ≤ M) (hc₄ : (E₀.baseChange Ω).c₄ ≠ 0)
    (hc₆ : (E₀.baseChange Ω).c₆ ≠ 0) {P : (E₀.baseChange Ω).toAffine.Point}
    (hP : addOrderOf P = M) (σ : Ω ≃ₐ[k₀] Ω) :
    (∀ i, σ ((orbitPoly E₀ M H P).coeff i) = (orbitPoly E₀ M H P).coeff i) ↔
      Point.map (σ : Ω →ₐ[k₀] Ω) '' orb H P = orb H P := by
  have hP0 := nsmul_of_addOrderOf_eq hP
  have hσP : addOrderOf (Point.map (σ : Ω →ₐ[k₀] Ω) P) = M := by
    rw [addOrderOf_injective _ (Point.map_injective _), hP]
  have hmap := orbitPoly_map E₀ M H (σ : Ω →ₐ[k₀] Ω) P
  rw [image_orb]
  constructor
  · intro hfix
    have heq : orbitPoly E₀ M H P = orbitPoly E₀ M H (Point.map (σ : Ω →ₐ[k₀] Ω) P) := by
      rw [← hmap]
      ext i
      rw [Polynomial.coeff_map]
      exact (hfix i).symm
    exact orb_eq_of_mem H hP0 (mem_orb_of_orbitPoly_eq E₀ M H hM2 hc₄ hc₆ hP hσP heq)
  · intro horb i
    have hmem : Point.map (σ : Ω →ₐ[k₀] Ω) P ∈ orb H P :=
      horb ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hσP)
    have h1 := orbitPoly_eq_of_mem E₀ M H hP0 hmem
    rw [← hmap] at h1
    have h2 := Polynomial.ext_iff.1 h1 i
    rw [Polynomial.coeff_map] at h2
    exact h2

/-- **The stabilizer field.** If `Ω / k₀` is Galois, `L_P` is the fixed field of the stabilizer
of the class `±H·P` in `Aut(Ω/k₀)`. -/
theorem mem_orbitField_iff [CharZero Ω] [IsGalois k₀ Ω] (hM2 : 2 ≤ M)
    (hc₄ : (E₀.baseChange Ω).c₄ ≠ 0) (hc₆ : (E₀.baseChange Ω).c₆ ≠ 0)
    {P : (E₀.baseChange Ω).toAffine.Point} (hP : addOrderOf P = M) (x : Ω) :
    x ∈ orbitField E₀ M H P ↔ ∀ σ : Ω ≃ₐ[k₀] Ω,
      Point.map (σ : Ω →ₐ[k₀] Ω) '' orb H P = orb H P → σ x = x := by
  let S : Subgroup (Ω ≃ₐ[k₀] Ω) :=
    { carrier := {σ | ∀ i, σ ((orbitPoly E₀ M H P).coeff i) = (orbitPoly E₀ M H P).coeff i}
      mul_mem' := fun {a b} ha hb i => by
        show a (b _) = _
        rw [hb i, ha i]
      one_mem' := fun i => rfl
      inv_mem' := fun {a} ha i => by
        show a.symm _ = _
        rw [AlgEquiv.symm_apply_eq, ha i] }
  have hfix : (orbitField E₀ M H P).fixingSubgroup = S := by
    apply le_antisymm
    · intro σ hσ i
      exact (mem_fixingSubgroup_iff (Ω ≃ₐ[k₀] Ω)).1 hσ _
        (IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩)
    · rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup, orbitField,
        IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact hσ i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (orbitField E₀ M H P), hfix,
    IntermediateField.mem_fixedField_iff]
  refine forall_congr' fun σ => ?_
  rw [← coeff_fixed_iff E₀ M H hM2 hc₄ hc₆ hP σ]
  rfl

end OrbitPolynomial

section Twisted

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

local instance : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
  CyclotomicField.isCyclotomicExtension M ℚ

/-- `F^tw`: the subfield of `F_H` fixed by every twisted action
`cyclotomicDiamondGalois M H κ r = D(χ(r)) ∘ c_r`. -/
def twistedInvariants : Subfield (xHFunctionFieldBar M H) where
  carrier := {f | ∀ r : Gal, SemilinearAut.toRingAut (cyclotomicDiamondGalois M H κ r) f = f}
  mul_mem' {a b} ha hb r := by rw [map_mul, ha r, hb r]
  one_mem' r := map_one _
  add_mem' {a b} ha hb r := by rw [map_add, ha r, hb r]
  zero_mem' r := map_zero _
  neg_mem' {a} ha r := by rw [map_neg, ha r]
  inv_mem' a ha r := by rw [map_inv₀, ha r]

theorem mem_twistedInvariants_iff (f : xHFunctionFieldBar M H) :
    f ∈ twistedInvariants M H κ ↔
      ∀ r : Gal, SemilinearAut.toRingAut (cyclotomicDiamondGalois M H κ r) f = f :=
  Iff.rfl

open scoped Classical in
/-- **Twisted invariants on the Fourier side.** There are Weber generators `w t` of
`F_{Γ₁(M)}` (expansion at `κ (levelCyclotomicRoot M)`) such that the coefficients of
`∏_{u ∈ H} (T - w u)` lie in `F_H` and are twisted invariants, and `j ∈ F_H` is a twisted
invariant. -/
theorem exists_twisted_orbit_coeff (hM2 : 2 ≤ M) :
    ∃ (w : (ZMod M)ˣ → qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥))
      (c : ℕ → xHFunctionFieldBar M H),
      (∀ t, (w t : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) t) ∧
      (∀ n, (c n : LaurentSeries ℚbar) =
        (((∏ u : H, (Polynomial.X - Polynomial.C (w (u : (ZMod M)ˣ)))).coeff n :
          qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) : LaurentSeries ℚbar)) ∧
      (∀ n, c n ∈ twistedInvariants M H κ) ∧
      (∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
        y ∈ twistedInvariants M H κ) := by
  have hM : (M : ℚbar) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hζ : IsPrimitiveRoot (κ (levelCyclotomicRoot M)) M :=
    (IsCyclotomicExtension.zeta_spec M ℚ (CyclotomicField M ℚ)).map_of_injective κ.injective
  obtain ⟨ρ, hρ, hfixH⟩ :=
    ModularCurve.exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff ℚbar M hM
  obtain ⟨w₁, w₂, hw₁, -, hwρ⟩ :=
    ModularCurve.exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq
      ℚbar M hM2 _ hζ
  let poly : Polynomial (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :=
    ∏ u : H, (Polynomial.X - Polynomial.C (w₁ (u : (ZMod M)ˣ)))
  have hfixpoly : ∀ γ : CongruenceSubgroup.Gamma0 M, (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H →
      poly.map (ρ γ : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+*
        qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) = poly := by
    intro γ hγ
    have hd : CohCarrier.gamma0Units M γ ∈ H :=
      P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH.gamma0Units_mem_of_mem M γ hγ
    simp only [poly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    refine Fintype.prod_equiv
      (Equiv.mulRight (⟨(CohCarrier.gamma0Units M γ)⁻¹, inv_mem hd⟩ : H)) _ _ ?_
    intro u
    rw [Equiv.coe_mulRight, Subgroup.coe_mul]
    congr 2
    exact (hwρ ρ hρ γ u).1
  have hcoeff : ∀ n, ((poly.coeff n : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :
      LaurentSeries ℚbar) ∈ xHFunctionFieldBar M H := by
    intro n
    rw [xHFunctionFieldBar_eq]
    refine (hfixH H (poly.coeff n)).2 fun γ hγ => ?_
    have := Polynomial.ext_iff.1 (hfixpoly γ hγ) n
    rw [Polynomial.coeff_map] at this
    exact this
  -- An element of `F_H` is a twisted invariant as soon as, in `F_{Γ₁(M)}`, the diamond at the
  -- character undoes the coefficient action on it.
  have htw : ∀ y : xHFunctionFieldBar M H,
      (∀ (r : Gal) (γ : CongruenceSubgroup.Gamma0 M)
        (g : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        CohCarrier.gamma0Units M γ = levelCyclotomicCharacter M κ r →
        (g : LaurentSeries ℚbar) = coeffMap (r : ℚbar →+* ℚbar) (y : LaurentSeries ℚbar) →
        ρ γ g = inclBar M H y) → y ∈ twistedInvariants M H κ := by
    intro y hy r
    set u := levelCyclotomicCharacter M κ r with hu
    obtain ⟨γ, -, hγ1⟩ := exists_gamma0_diag M u⁻¹
    have hγu : CohCarrier.gamma0Units M γ = u := by
      have := gamma0Units_eq_of_entry M γ u⁻¹⁻¹ hγ1
      rwa [inv_inv] at this
    have key : inclBar M H (diamondAutHBar M H u
        (arithmeticRingAut (xHFunctionField M H) r y)) = inclBar M H y := by
      rw [← hγu, ← rho_inclBar M H ρ hρ γ]
      exact hy r γ _ hγu rfl
    show diamondAutHBar M H u (arithmeticRingAut (xHFunctionField M H) r y) = y
    exact RingHom.injective (inclBar M H).toRingHom key
  -- The coefficient action at level `Γ₁(M)` as a ring map.
  have hcr : ∀ r : Gal, ∃ ι : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+*
      qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), ∀ x,
        (ι x : LaurentSeries ℚbar) = coeffMap (r : ℚbar →+* ℚbar) (x : LaurentSeries ℚbar) :=
    fun r => P2MW.S_ModularCurve_exists_ringHom_qExpFunctionFieldC_coe_eq_coeffMap.solution
      (r : ℚbar →+* ℚbar) (CohCarrier.GammaH M ⊥)
  refine ⟨w₁, fun n => ⟨_, hcoeff n⟩, hw₁, fun n => rfl, ?_, ?_⟩
  · intro n
    apply htw
    intro r γ g hγ hg
    obtain ⟨ι, hι⟩ := hcr r
    have hs : (r : ℚbar →+* ℚbar) (κ (levelCyclotomicRoot M)) =
        κ (levelCyclotomicRoot M) ^ (CohCarrier.gamma0Units M γ : ZMod M).val := by
      rw [hγ]
      exact (hζ.autToPow_spec ℚ r).symm
    have hpoly : poly.map ((ρ γ : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+*
        qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)).comp ι) = poly := by
      simp only [poly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      refine Finset.prod_congr rfl fun u _ => ?_
      congr 2
      exact diamond_coeffMap_weber hζ hM2 w₁ hw₁ ρ hρ (r : ℚbar →+* ℚbar) γ hs _ _ (hι _)
    have hgι : g = ι (poly.coeff n) := Subtype.ext (hg.trans (hι _).symm)
    have := Polynomial.ext_iff.1 hpoly n
    rw [Polynomial.coeff_map] at this
    rw [hgι]
    exact this
  · intro y hy
    apply htw
    intro r γ g hγ hg
    have hxmem : jqModC ℚbar ∈ qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) :=
      IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
    have hgx : g = inclBar M H y := Subtype.ext (by
      rw [hg, hy, coeffMap_jqModC]
      exact hy.symm)
    rw [hgx]
    have hy' : ((inclBar M H y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :
        LaurentSeries ℚbar) ∈ qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊤) := by
      show (y : LaurentSeries ℚbar) ∈ _
      rw [hy]
      exact IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
    exact (hfixH ⊤ _).1 hy' γ (mem_GammaH_of_gamma0Units_mem M γ (Subgroup.mem_top _))

end Twisted

section Generic

local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

/-- `ℚbar(X)` is algebraic over `ℚ(X)`. -/
instance isAlgebraic_baseJ : Algebra.IsAlgebraic BaseJ Kgen := by
  let L := IntermediateField.adjoin BaseJ (Set.range (algebraMap ℚbar Kgen))
  have hint : ∀ x ∈ Set.range (algebraMap ℚbar Kgen), IsIntegral BaseJ x := by
    rintro _ ⟨a, rfl⟩
    have ha : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
    exact ha.map_of_comp_eq (algebraMap ℚ BaseJ) (algebraMap ℚbar Kgen) (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic BaseJ L := IntermediateField.isAlgebraic_adjoin hint
  let L' : IntermediateField ℚbar Kgen := L.toSubfield.toIntermediateField
    (fun a => IntermediateField.subset_adjoin BaseJ _ ⟨a, rfl⟩)
  have hle : IntermediateField.adjoin ℚbar ({RatFunc.X} : Set Kgen) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact L.algebraMap_mem jVariable
  have hL : ∀ y : Kgen, y ∈ L := fun y =>
    hle (by rw [RatFunc.adjoin_X]; exact IntermediateField.mem_top)
  refine ⟨fun y => ?_⟩
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨y, hL y⟩ : L))

instance isAlgClosure_baseJ : IsAlgClosure BaseJ Ogen := IsAlgClosure.ofAlgebraic BaseJ Kgen Ogen

/-- `Ω / ℚ(X)` is Galois. -/
instance isGalois_baseJ : IsGalois BaseJ Ogen := IsAlgClosure.isGalois BaseJ Ogen

end Generic

section Main

open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD
  (c₄_ne_zero_of_transcendental_j c₆_ne_zero_of_transcendental_j)

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

open scoped Classical in
/-- **The rational function field of the generic marked pair.** For the curve `E = ofJ X` over
`K = ℚ(X) ⊆ ℚbar(X)` and `Ω` an algebraic closure of `ℚbar(X)`, the marked bijection `Φ` of
`generic_marked_bijection` (all of whose clauses are repeated) also satisfies, for every point
`P` of exact order `M` and its class `s = ±H·P`:

* `Φ_s(j) = X`;
* `L_P = K(coefficients of B_P)`, `B_P(T) = ∏_{u ∈ H} (T - W_E(u P))`, is the fixed field of the
  stabilizer of `s` in `Aut(Ω/K)`;
* `L_P = Φ_s(F^tw)` as subfields of `Ω`, where `F^tw` is the subfield of `F_H` fixed by all the
  twisted actions `cyclotomicDiamondGalois M H κ r`.

`B_P` depends only on `s` (`orbitPoly_eq_of_orb_eq`). -/
theorem generic_marked_field (hM2 : 2 ≤ M) :
    ∃ (restr : (Ogen ≃ₐ[BaseJ] Ogen) → Gal)
      (ψ₁ : (genericCurve.baseChange Ogen).toAffine.Point →
        (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ogen))
      (Φ : XH (genericCurve.baseChange Ogen).toAffine.Point M H ≃
        {φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ogen // ∀ y : xHFunctionFieldBar M H,
          (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap BaseJ Ogen genericCurve.j}),
      (∀ (σ : Ogen ≃ₐ[BaseJ] Ogen) (r : ℚbar), σ (algebraMap ℚbar Ogen r) = algebraMap ℚbar Ogen (restr σ r)) ∧
      (∀ P, addOrderOf P = M → ∀ (t : (ZMod M)ˣ) (y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) t →
        ∃ (a b : Ogen) (h : (genericCurve.baseChange Ogen).toAffine.Nonsingular a b),
          (t : ZMod M).val • P = .some a b h ∧
          (genericCurve.baseChange Ogen).c₄ * (12 * a + (genericCurve.baseChange Ogen).b₂) =
            (genericCurve.baseChange Ogen).c₆ * ψ₁ P y) ∧
      (∀ φ φ' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ogen,
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap BaseJ Ogen genericCurve.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = jqModC ℚbar → φ' y = algebraMap BaseJ Ogen genericCurve.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) 1 → φ y = φ' y) → φ = φ') ∧
      (∀ (P) (hP : addOrderOf P = M) (y : xHFunctionFieldBar M H)
        (y' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) = y' → (Φ ⟨orb H P, P, hP, rfl⟩).1 y = ψ₁ P y') ∧
      (∀ (σ : Ogen ≃ₐ[BaseJ] Ogen) (s s' : XH (genericCurve.baseChange Ogen).toAffine.Point M H),
        s'.1 = Point.map (σ : Ogen →ₐ[BaseJ] Ogen) '' s.1 → ∀ f : xHFunctionFieldBar M H,
          (Φ s').1 (SemilinearAut.toRingAut (cyclotomicDiamondGalois M H κ (restr σ)) f) =
            σ ((Φ s).1 f)) ∧
      (∀ (s : XH (genericCurve.baseChange Ogen).toAffine.Point M H) (y : xHFunctionFieldBar M H),
        (y : LaurentSeries ℚbar) = jqModC ℚbar → (Φ s).1 y = algebraMap Kgen Ogen RatFunc.X) ∧
      (∀ (P) (hP : addOrderOf P = M),
        (∀ x : Ogen, x ∈ orbitField genericCurve M H P ↔
          ∀ σ : Ogen ≃ₐ[BaseJ] Ogen,
            Point.map (σ : Ogen →ₐ[BaseJ] Ogen) '' orb H P = orb H P → σ x = x) ∧
        (orbitField genericCurve M H P).toSubfield =
          (twistedInvariants M H κ).map
            ((Φ ⟨orb H P, P, hP, rfl⟩).1 : xHFunctionFieldBar M H →+* Ogen)) := by
  obtain ⟨restr, ψ₁, Φ, hr, hweb, hsep, hres, ha⟩ := generic_marked_bijection M H κ hM2
  haveI : CharZero Ogen := charZero_of_injective_algebraMap (algebraMap ℚbar Ogen).injective
  have hjX : algebraMap BaseJ Ogen genericCurve.j = algebraMap Kgen Ogen RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply BaseJ Kgen Ogen, generic_j]
  have hjtr : Transcendental ℚbar (genericCurve.baseChange Ogen).j := by
    change Transcendental ℚbar (genericCurve.map (algebraMap BaseJ Ogen)).j
    rw [WeierstrassCurve.map_j, hjX]
    exact (transcendental_algebraMap_iff (algebraMap Kgen Ogen).injective).2 RatFunc.transcendental_X
  have hc₄ : (genericCurve.baseChange Ogen).c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j _ hjtr
  have hc₆ : (genericCurve.baseChange Ogen).c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j _ hjtr
  obtain ⟨w, c, hw, hc, hctw, hjtw⟩ := exists_twisted_orbit_coeff M H κ hM2
  have hxΔmem : jqModC ℚbar ∈ xHFunctionFieldBar M H := by
    rw [xHFunctionFieldBar_eq]
    exact IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
  refine ⟨restr, ψ₁, Φ, hr, hweb, hsep, hres, ha, fun s y hy => ((Φ s).2 y hy).trans hjX, ?_⟩
  intro P hP
  have hstab := mem_orbitField_iff genericCurve M H hM2 hc₄ hc₆ hP
  refine ⟨hstab, ?_⟩
  set s : XH (genericCurve.baseChange Ogen).toAffine.Point M H := ⟨orb H P, P, hP, rfl⟩ with hs
  -- The Fourier orbit polynomial goes to `B_P`.
  have hmap : (∏ u : H, (Polynomial.X - Polynomial.C (w (u : (ZMod M)ˣ)))).map
      ((ψ₁ P : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ogen)) =
      orbitPoly genericCurve M H P := by
    unfold orbitPoly
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    obtain ⟨a, b, h, hPa, hra⟩ := hweb P hP u (w u) (hw u)
    rw [hPa, weberValue_some, eq_div_iff hc₆, mul_comm]
    exact hra.symm
  have hcoeffφ : ∀ n, (Φ s).1 (c n) = (orbitPoly genericCurve M H P).coeff n := by
    intro n
    rw [hres P hP (c n) _ (hc n), ← hmap, Polynomial.coeff_map]
    rfl
  set T := (twistedInvariants M H κ).map ((Φ s).1 : xHFunctionFieldBar M H →+* Ogen) with hT
  have hjT : algebraMap Kgen Ogen RatFunc.X ∈ T :=
    Subfield.mem_map.2 ⟨⟨_, hxΔmem⟩, hjtw _ rfl, ((Φ s).2 _ rfl).trans hjX⟩
  have hK : ∀ a : BaseJ, algebraMap BaseJ Ogen a ∈ T := by
    intro a
    let T' : Subfield Kgen := T.comap (algebraMap Kgen Ogen)
    have hle : rationalJ ≤ T'.toIntermediateField (K := ℚ) (fun q => by
        rw [eq_ratCast]; exact SubfieldClass.ratCast_mem T' q) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact hjT
    rw [IsScalarTower.algebraMap_apply BaseJ Kgen Ogen]
    exact hle a.2
  apply le_antisymm
  · have hle : orbitField genericCurve M H P ≤ T.toIntermediateField hK := by
      rw [orbitField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨n, rfl⟩
      exact Subfield.mem_map.2 ⟨c n, hctw n, hcoeffφ n⟩
    exact fun x hx => hle hx
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := Subfield.mem_map.1 hx
    refine (hstab _).2 fun σ hσ => ?_
    have h := ha σ s s hσ.symm f
    rw [(mem_twistedInvariants_iff M H κ f).1 hf (restr σ)] at h
    exact h.symm

end Main

end Paper60.Descent

#print axioms Paper60.Descent.orbitPoly_eq_of_orb_eq
#print axioms Paper60.Descent.mem_orbitField_iff
#print axioms Paper60.Descent.exists_twisted_orbit_coeff
#print axioms Paper60.Descent.isGalois_baseJ
#print axioms Paper60.Descent.generic_marked_field
