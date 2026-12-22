import FibreMain

/-!
# Galois transport of markings and the Galois law on finite fibres

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items F3 and F10
(Galois part) of `queue/HANDOFF.md`.

* `ringPointMap W f`: the additive map on points along an injective ring map `f` of fields,
  `(x, y) ↦ (f x, f y)`, with `wv` and orbit polynomials transported by `f`.
* `exists_galTransport` (F3): for `r ∈ Gal(ℚbar/ℚ)`, a coordinate transport
  `T_r : E_a(ℚbar) → E_{r a}(ℚbar)` (`ofJ` commutes with `r`), additive, order preserving, with
  `B_{T_r P} = r(B_P)`; `galMarking` transports markings.
* The Galois action on places is `cyclotomicDiamondGalois M H κ r • v` (FLT's action of
  semilinear automorphisms on places). `galois_isOver`: it carries places over `a` to places over
  `r a`. `galois_specializes`: since `j` and the `c_n` are twisted invariants, the coefficient
  values at `g • v` are `r` of the values at `v`. `finite_fibre_galois` (F10, Galois law): the
  fibre bijections satisfy `π_{r a}(g_r • v) = T_r(π_a v)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
  Paper60.OggPort SemilinearAut

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq image_orb)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section RingPointMap

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  (W : WeierstrassCurve F) (f : F →+* K)

/-- Points along an injective ring map of fields: `(x, y) ↦ (f x, f y)`. -/
def ringPointMap : W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun P := match P with
    | 0 => 0
    | .some x y h => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.left hxy.right,
        Point.add_of_Y_eq (congr_arg _ hxy.left) <| by rw [hxy.right, Affine.map_negY]]
    · simpa only [Point.add_some hxy, ← Affine.map_addX, ← Affine.map_addY,
        ← Affine.map_slope] using!
        (Point.add_some fun h ↦ hxy ⟨f.injective h.1,
          f.injective (Affine.map_negY (W' := W.toAffine) f .. ▸ h).2⟩).symm

theorem ringPointMap_injective : Function.Injective (ringPointMap W f) := by
  rintro (_ | _) (_ | _) h
  any_goals contradiction
  · rfl
  · simpa only [Point.some.injEq] using
      ⟨f.injective (Point.some.inj h).left, f.injective (Point.some.inj h).right⟩

theorem wv_ringPointMap (Q : W.toAffine.Point) :
    wv (W.map f) (ringPointMap W f Q) = f (wv W Q) := by
  cases Q with
  | zero => exact (map_zero f).symm
  | some x y h =>
    show wv (W.map f) (.some (f x) (f y) _) = f (wv W (.some x y h))
    rw [wv_some, wv_some, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_c₆]
    simp only [map_div₀, map_mul, map_add, map_ofNat]

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem orbitPolyW_ringPointMap (P : W.toAffine.Point) :
    (orbitPolyW M H W P).map f = orbitPolyW M H (W.map f) (ringPointMap W f P) := by
  rw [orbitPolyW, orbitPolyW, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← map_nsmul (ringPointMap W f),
    wv_ringPointMap]

end RingPointMap

section GaloisTransport

open scoped Classical in
theorem ofJ_map (f : ℚbar →+* ℚbar) (j : ℚbar) :
    (WeierstrassCurve.ofJ j).map f = WeierstrassCurve.ofJ (f j) := by
  have h3 : (3 : ℚbar) ≠ 0 := by norm_num
  have h2 : (2 : ℚbar) ≠ 0 := by norm_num
  by_cases h0 : j = 0
  · subst h0
    rw [map_zero, WeierstrassCurve.ofJ_0_of_three_ne_zero h3]
    ext <;> simp [WeierstrassCurve.ofJ0]
  by_cases h1 : j = 1728
  · subst h1
    rw [map_ofNat, WeierstrassCurve.ofJ_1728_of_two_ne_zero h2]
    ext <;> simp [WeierstrassCurve.ofJ1728]
  have h0' : f j ≠ 0 := by
    rw [Ne, map_eq_zero_iff f f.injective]
    exact h0
  have h1' : f j ≠ 1728 := by
    intro h
    apply h1
    apply f.injective
    rw [h, map_ofNat]
  rw [WeierstrassCurve.ofJ_ne_0_ne_1728 j h0 h1, WeierstrassCurve.ofJ_ne_0_ne_1728 (f j) h0' h1',
    ofJNe0Or1728_map]

open scoped Classical in
theorem fibreCurve_map (r : Gal) (a : ℚbar) :
    ((fibreCurve a).baseChange ℚbar).map (r : ℚbar →+* ℚbar) =
      (fibreCurve (r a)).baseChange ℚbar := by
  have hid : ∀ W : WeierstrassCurve ℚbar, W.baseChange ℚbar = W := fun W => by
    change W.map (algebraMap ℚbar ℚbar) = W
    rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]
  rw [hid, hid]
  exact ofJ_map (r : ℚbar →+* ℚbar) a

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- **F3. Galois transport of points between fibres.** -/
theorem exists_galTransport (r : Gal) (a : ℚbar) :
    ∃ T : ((fibreCurve a).baseChange ℚbar).toAffine.Point →+
        ((fibreCurve (r a)).baseChange ℚbar).toAffine.Point,
      (∀ (x y : ℚbar) (h : ((fibreCurve a).baseChange ℚbar).toAffine.Nonsingular x y),
        ∃ h', T (.some x y h) = .some (r x) (r y) h') ∧
      Function.Injective T ∧
      (∀ P, addOrderOf (T P) = addOrderOf P) ∧
      ∀ P, orbitPolyW M H ((fibreCurve (r a)).baseChange ℚbar) (T P) =
        (orbitPolyW M H ((fibreCurve a).baseChange ℚbar) P).map (r : ℚbar →+* ℚbar) := by
  obtain ⟨e, he, -, horb⟩ := exists_pointEquiv_orbitPolyW M H (fibreCurve_map r a)
  refine ⟨e.toAddMonoidHom.comp (ringPointMap _ (r : ℚbar →+* ℚbar)), ?_, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨h', hh'⟩ := he (r x) (r y) ((((fibreCurve a).baseChange ℚbar).toAffine.map_nonsingular
      (r : ℚbar →+* ℚbar).injective x y).mpr h)
    exact ⟨h', hh'⟩
  · exact e.injective.comp (ringPointMap_injective _ _)
  · intro P
    exact addOrderOf_injective _ (e.injective.comp (ringPointMap_injective _ _)) P
  · intro P
    show orbitPolyW M H _ (e (ringPointMap _ _ P)) = _
    rw [horb, orbitPolyW_ringPointMap]

end GaloisTransport

section GaloisPlaces

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **Values under a semilinear automorphism.** -/
theorem evalAt_semilinear_smul (g : SemilinearAut K F) (v : Place K F) (hv : v.IsRational)
    {f : F} (hf : f ∈ v.toValuationSubring) :
    g • f ∈ (g • v).toValuationSubring ∧ (g • v).evalAt (g • f) = baseAut g (v.evalAt f) := by
  have hmem : g • f ∈ (g • v).toValuationSubring :=
    ValuationSubring.smul_mem_pointwise_smul g f v.toValuationSubring hf
  refine ⟨hmem, ?_⟩
  have hres : residue (g • v).toValuationSubring ⟨g • f, hmem⟩ =
      smulResidueRingEquiv g v (residue v.toValuationSubring ⟨f, hf⟩) := by
    show _ = IsLocalRing.ResidueField.mapEquiv _ _
    rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    rfl
  rw [Place.evalAt_of_mem _ hmem, hres, ← v.algebraMap_evalAt hv hf,
    smulResidueRingEquiv_algebraMap, Place.residueInv_algebraMap]

end GaloisPlaces

section GaloisLaw

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

theorem baseAut_cyclotomicDiamondGalois (r : Gal) (z : ℚbar) :
    baseAut (cyclotomicDiamondGalois M H κ r) z = r z := by
  show baseAut (SemilinearAut.ofAlgAut _ * arithmeticGalois (xHFunctionField M H) r) z = r z
  rw [baseAut_mul, baseAut_ofAlgAut, baseAut_arithmeticGalois]
  rfl

theorem cdg_smul_algebraMap (r : Gal) (z : ℚbar) :
    cyclotomicDiamondGalois M H κ r • algebraMap ℚbar (xHFunctionFieldBar M H) z =
      algebraMap ℚbar (xHFunctionFieldBar M H) (r z) := by
  rw [SemilinearAut.smul_algebraMap, baseAut_cyclotomicDiamondGalois]

theorem cdg_smul_of_mem (r : Gal) {f : xHFunctionFieldBar M H}
    (hf : f ∈ twistedInvariants M H κ) : cyclotomicDiamondGalois M H κ r • f = f :=
  hf r

/-- Galois carries places over `a` to places over `r a`. -/
theorem galois_isOver (hM2 : 2 ≤ M) (r : Gal) {a : ℚbar}
    {v : Place ℚbar (xHFunctionFieldBar M H)} (hv : IsOver M H a v) :
    IsOver M H (r a) (cyclotomicDiamondGalois M H κ r • v) := by
  obtain ⟨hj, -⟩ := orbitCoeff_spec M H κ hM2
  unfold IsOver at hv ⊢
  have h := ord_smul (cyclotomicDiamondGalois M H κ r) v
    (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) a)
  rw [smul_sub, cdg_smul_of_mem M H κ r hj, cdg_smul_algebraMap] at h
  rw [h]
  exact hv

open scoped Classical in
/-- The coefficient values at `g_r • v` are `r` of those at `v`. -/
theorem galois_specializes (hM2 : 2 ≤ M) (r : Gal) {a : ℚbar}
    {v : Place ℚbar (xHFunctionFieldBar M H)} (hvr : v.IsRational) {s : Marking M H a}
    (hs : Specializes M H (orbitCoeff M H κ hM2) v s) (n : ℕ) :
    orbitCoeff M H κ hM2 n ∈ (cyclotomicDiamondGalois M H κ r • v).toValuationSubring ∧
      (cyclotomicDiamondGalois M H κ r • v).evalAt (orbitCoeff M H κ hM2 n) =
        r ((markingPoly M H s).coeff n) := by
  obtain ⟨-, hc, -⟩ := orbitCoeff_spec M H κ hM2
  obtain ⟨hmem, hval⟩ := evalAt_semilinear_smul (cyclotomicDiamondGalois M H κ r) v hvr (hs n).1
  rw [cdg_smul_of_mem M H κ r (hc n)] at hmem hval
  refine ⟨hmem, ?_⟩
  rw [hval, baseAut_cyclotomicDiamondGalois, (hs n).2]

open scoped Classical in
/-- **F10, Galois law.** Let `π_a`, `π_{r a}` be the fibre bijections of `finite_fibre` at `a` and
`r a` (any choice: both are determined by the coefficients). Then
`markingPoly (π_{r a} (g_r • v)) = r (markingPoly (π_a v))`, and `π_{r a} (g_r • v)` is the
transport of `π_a v` along `T_r`. -/
theorem finite_fibre_galois (hM2 : 2 ≤ M) (r : Gal) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) :
    ∃ (πa : PlaceOver M H a ≃ Marking M H a) (πb : PlaceOver M H (r a) ≃ Marking M H (r a)),
      (∀ v, Specializes M H (orbitCoeff M H κ hM2) v.1 (πa v)) ∧
      (∀ v, Specializes M H (orbitCoeff M H κ hM2) v.1 (πb v)) ∧
      ∀ v : PlaceOver M H a,
        markingPoly M H (πb ⟨cyclotomicDiamondGalois M H κ r • v.1,
          galois_isOver M H κ hM2 r v.2⟩) = (markingPoly M H (πa v)).map (r : ℚbar →+* ℚbar) := by
  have hb0 : r a ≠ 0 := by
    rw [Ne, map_eq_zero_iff r r.injective]
    exact ha0
  have hb1 : r a ≠ 1728 := by
    intro h
    apply ha1
    apply r.injective
    rw [h, map_ofNat]
  obtain ⟨πa, hπa, hrat⟩ := finite_fibre_spec M H κ hM2 ha0 ha1
  obtain ⟨πb, hπb, -⟩ := finite_fibre_spec M H κ hM2 hb0 hb1
  refine ⟨πa, πb, hπa, hπb, fun v => ?_⟩
  ext n
  rw [Polynomial.coeff_map, ← (hπb _ n).2]
  exact (galois_specializes M H κ hM2 r (hrat v) (hπa v) n).2

end GaloisLaw

end Paper60.Descent

#print axioms Paper60.Descent.exists_galTransport
#print axioms Paper60.Descent.galois_isOver
#print axioms Paper60.Descent.finite_fibre_galois
