import FibreTorsionField

/-!
# Reduction of the generic torsion at a place over `j = a`

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items F5/F6/R3 of
`queue/HANDOFF.md`.

* `evalAt_restrictAlong`: values at a restricted place are values at the place above.
* `exists_red`: for `a ≠ 0, 1728` and a place `W₀` of `ℚbar(X)(E[M])` over `j = a`, there is an
  additive map `Red` from the points of the generic curve over `ℚbar(X)(E[M])` to `E_a(ℚbar)`
  (FLT's `reduceHom` for the model `ofJNe0Or1728 X`, which has good reduction at `a`, followed
  by the residue field `≅ ℚbar`). `Red` is injective on `M`-torsion, and the orbit polynomial of
  an `M`-torsion point has `W₀`-integral coefficients whose values at `W₀` are the coefficients
  of the orbit polynomial of the reduced point.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

section PlaceHelpers

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem Place.mem_and_maximal_of_ord_pos (v : Place K F) {f : F} (h : 0 < v.ord f) :
    ∃ hf : f ∈ v.toValuationSubring,
      (⟨f, hf⟩ : v.toValuationSubring) ∈ maximalIdeal v.toValuationSubring := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [Place.ord_zero] at h
    exact lt_irrefl _ h
  have hmem := v.mem_toValuationSubring_of_ord_nonneg_alt hf0 h.le
  exact ⟨hmem, (Place.mem_maximalIdeal_iff_ord_pos v hf0 hmem).2 h⟩

/-- **Residues at a restricted place.** If `W₀` is rational and `ψ f` is regular at `W₀`, then `f`
is regular at `W₀.restrictAlong ψ` and its residue is the constant `W₀.evalAt (ψ f)`. -/
theorem residue_restrictAlong (ψ : F →ₐ[K] F') (hψ : ψ.toRingHom.IsIntegral) (W₀ : Place K F')
    (hrat : W₀.IsRational) {f : F} (hf : ψ f ∈ W₀.toValuationSubring) :
    ∃ hmem : f ∈ (W₀.restrictAlong ψ hψ).toValuationSubring,
      residue (W₀.restrictAlong ψ hψ).toValuationSubring ⟨f, hmem⟩ =
        algebraMap K (W₀.restrictAlong ψ hψ).ResidueField (W₀.evalAt (ψ f)) := by
  set v := W₀.restrictAlong ψ hψ with hv
  have hmem : f ∈ v.toValuationSubring := hf
  refine ⟨hmem, ?_⟩
  set c := W₀.evalAt (ψ f) with hc
  have hres : residue W₀.toValuationSubring ⟨ψ f, hf⟩ =
      algebraMap K W₀.ResidueField c := (W₀.algebraMap_evalAt hrat hf).symm
  have hcmem : algebraMap K F c ∈ v.toValuationSubring := v.algebraMap_mem' c
  by_cases hg : f - algebraMap K F c = 0
  · have hfc : f = algebraMap K F c := sub_eq_zero.1 hg
    have : (⟨f, hmem⟩ : v.toValuationSubring) = algebraMap K v.toValuationSubring c :=
      Subtype.ext hfc
    rw [this]
    rfl
  · have hψg : ψ (f - algebraMap K F c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ψ ψ.injective]
      exact hg
    have hψgmem : ψ (f - algebraMap K F c) ∈ W₀.toValuationSubring := by
      rw [map_sub, AlgHom.commutes]
      exact W₀.toValuationSubring.toSubring.sub_mem hf (W₀.algebraMap_mem' c)
    have hres0 : residue W₀.toValuationSubring ⟨ψ (f - algebraMap K F c), hψgmem⟩ = 0 := by
      have h1 : (⟨ψ (f - algebraMap K F c), hψgmem⟩ : W₀.toValuationSubring) =
          ⟨ψ f, hf⟩ - algebraMap K W₀.toValuationSubring c := by
        apply Subtype.ext
        show ψ (f - algebraMap K F c) = ψ f - algebraMap K F' c
        rw [map_sub, AlgHom.commutes]
      rw [h1, map_sub, hres]
      exact sub_self _
    have hW₀pos : 0 < W₀.ord (ψ (f - algebraMap K F c)) :=
      (Place.mem_maximalIdeal_iff_ord_pos W₀ hψg hψgmem).1
        ((residue_eq_zero_iff _).1 hres0)
    have hord := Place.ord_restrictAlong ψ hψ W₀ (f - algebraMap K F c)
    have hvpos : 0 < v.ord (f - algebraMap K F c) := by
      rw [hord] at hW₀pos
      exact pos_of_mul_pos_right hW₀pos (by positivity)
    have hgmem : f - algebraMap K F c ∈ v.toValuationSubring :=
      v.toValuationSubring.toSubring.sub_mem hmem hcmem
    have hmax := (Place.mem_maximalIdeal_iff_ord_pos v hg hgmem).2 hvpos
    have h2 : (⟨f - algebraMap K F c, hgmem⟩ : v.toValuationSubring) =
        ⟨f, hmem⟩ - algebraMap K v.toValuationSubring c := Subtype.ext rfl
    rw [h2] at hmax
    have := (residue_eq_zero_iff _).2 hmax
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    rfl

/-- **Values at a restricted place.** If `W₀` is rational and `ψ f` is regular at `W₀`, then `f`
is regular at `W₀.restrictAlong ψ` with the same value. -/
theorem evalAt_restrictAlong (ψ : F →ₐ[K] F') (hψ : ψ.toRingHom.IsIntegral) (W₀ : Place K F')
    (hrat : W₀.IsRational) {f : F} (hf : ψ f ∈ W₀.toValuationSubring) :
    f ∈ (W₀.restrictAlong ψ hψ).toValuationSubring ∧
      (W₀.restrictAlong ψ hψ).evalAt f = W₀.evalAt (ψ f) := by
  obtain ⟨hmem, hres⟩ := residue_restrictAlong ψ hψ W₀ hrat hf
  exact ⟨hmem, by rw [Place.evalAt_of_mem _ hmem, hres, Place.residueInv_algebraMap]⟩

/-- A place restricted from a rational place is rational. -/
theorem isRational_restrictAlong (ψ : F →ₐ[K] F') (hψ : ψ.toRingHom.IsIntegral) (W₀ : Place K F')
    (hrat : W₀.IsRational) : (W₀.restrictAlong ψ hψ).IsRational := by
  intro z
  obtain ⟨⟨f, hf⟩, rfl⟩ := IsLocalRing.residue_surjective z
  have hψf : ψ f ∈ W₀.toValuationSubring := hf
  obtain ⟨hmem, hres⟩ := residue_restrictAlong ψ hψ W₀ hrat hψf
  exact ⟨_, hres.symm⟩

end PlaceHelpers

section GenericModel

open scoped Classical in
theorem jVariable_ne : (jVariable : BaseJ) ≠ 0 ∧ (jVariable : BaseJ) ≠ 1728 := by
  have hX : ((jVariable : BaseJ) : Kgen) = RatFunc.X := rfl
  constructor
  · intro h
    have h' := congrArg (fun z : BaseJ => (z : Kgen)) h
    simp only [hX, ZeroMemClass.coe_zero] at h'
    exact RatFunc.X_ne_zero h'
  · intro h
    have h' : (RatFunc.X : Kgen) = algebraMap ℚbar Kgen 1728 := by
      have := congrArg (fun z : BaseJ => (z : Kgen)) h
      simp only [hX] at this
      rw [this, map_ofNat]
      rfl
    exact RatFunc.transcendental_X (h' ▸ isAlgebraic_algebraMap (1728 : ℚbar))

theorem ofJNe0Or1728_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : R) :
    (WeierstrassCurve.ofJNe0Or1728 j).map f = WeierstrassCurve.ofJNe0Or1728 (f j) := by
  ext <;> simp [WeierstrassCurve.ofJNe0Or1728, map_ofNat]

open scoped Classical in
theorem genericCurve_eq : genericCurve = WeierstrassCurve.ofJNe0Or1728 jVariable :=
  WeierstrassCurve.ofJ_ne_0_ne_1728 jVariable jVariable_ne.1 jVariable_ne.2

open scoped Classical in
theorem genericCurve_baseChange_eq (L : Type*) [Field L] [Algebra BaseJ L] :
    genericCurve.baseChange L = WeierstrassCurve.ofJNe0Or1728 (algebraMap BaseJ L jVariable) := by
  change genericCurve.map (algebraMap BaseJ L) = _
  rw [genericCurve_eq, ofJNe0Or1728_map]

variable (M : ℕ) [NeZero M]

theorem algebraMap_jVariable_MF : algebraMap BaseJ (MF M) jVariable = tM M := by
  apply Subtype.ext
  show algebraMap BaseJ Ogen jVariable = algebraMap Kgen Ogen RatFunc.X
  rw [IsScalarTower.algebraMap_apply BaseJ Kgen Ogen]
  rfl

end GenericModel

section Red

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) {a : ℚbar}

theorem tM_mem {W₀ : Place ℚbar (MF M)} (hW₀ : 0 < W₀.ord (tM M - algebraMap ℚbar (MF M) a)) :
    ∃ ht : tM M ∈ W₀.toValuationSubring,
      residue W₀.toValuationSubring ⟨tM M, ht⟩ = algebraMap ℚbar W₀.ResidueField a := by
  obtain ⟨hmem, hmax⟩ := Place.mem_and_maximal_of_ord_pos W₀ hW₀
  have hamem := W₀.algebraMap_mem' a
  have ht : tM M ∈ W₀.toValuationSubring := by
    have := W₀.toValuationSubring.toSubring.add_mem hmem hamem
    rwa [sub_add_cancel] at this
  refine ⟨ht, ?_⟩
  have hnon : tM M - algebraMap ℚbar (MF M) a ∈ W₀.toValuationSubring.nonunits :=
    (ValuationSubring.coe_mem_nonunits_iff).2 hmax
  rw [(W₀.toValuationSubring.residue_eq_residue_iff_sub_mem_nonunits ht hamem).2 hnon]
  rfl

open scoped Classical in
theorem orbitPolyW_of_wv {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    (e : W₁.toAffine.Point ≃+ W₂.toAffine.Point) (he : ∀ P, wv W₂ (e P) = wv W₁ P)
    (H₁ : Subgroup (ZMod M)ˣ) (P : W₁.toAffine.Point) :
    orbitPolyW M H₁ W₂ (e P) = orbitPolyW M H₁ W₁ P := by
  unfold orbitPolyW
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← map_nsmul, he]

open scoped Classical in
/-- **Reduction at a place over `j = a`**, for all subgroups `H₁` at once. -/
theorem exists_red_all (ha0 : a ≠ 0) (ha1 : a ≠ 1728) (W₀ : Place ℚbar (MF M))
    (hW₀ : 0 < W₀.ord (tM M - algebraMap ℚbar (MF M) a)) :
    ∃ Red : (genericCurve.baseChange (MF M)).toAffine.Point →+
        ((fibreCurve a).baseChange ℚbar).toAffine.Point,
      (∀ P Q, M • P = 0 → M • Q = 0 → Red P = Red Q → P = Q) ∧
      ∀ (H₁ : Subgroup (ZMod M)ˣ) P, M • P = 0 → ∀ n,
        (orbitPolyW M H₁ (genericCurve.baseChange (MF M)) P).coeff n ∈ W₀.toValuationSubring ∧
        W₀.evalAt ((orbitPolyW M H₁ (genericCurve.baseChange (MF M)) P).coeff n) =
          (orbitPolyW M H₁ ((fibreCurve a).baseChange ℚbar) (Red P)).coeff n := by
  set A := W₀.toValuationSubring with hA
  obtain ⟨ht, hres⟩ := tM_mem M hW₀
  let tA : A := ⟨tM M, ht⟩
  let WA : WeierstrassCurve A := WeierstrassCurve.ofJNe0Or1728 tA
  have hWsub : genericCurve.baseChange (MF M) = WA.map A.subtype := by
    rw [genericCurve_baseChange_eq, algebraMap_jVariable_MF, ofJNe0Or1728_map]
    rfl
  have hWres : WA.map (residue A) = (fibreCurve a).baseChange (ResidueField A) := by
    rw [ofJNe0Or1728_map]
    change _ = (fibreCurve a).map (algebraMap ℚbar (ResidueField A))
    rw [fibreCurve_eq ha0 ha1, ofJNe0Or1728_map]
    exact congrArg _ hres
  have hinj : Function.Injective (algebraMap ℚbar (ResidueField A)) :=
    (algebraMap ℚbar (ResidueField A)).injective
  have ha1' : a - 1728 ≠ 0 := sub_ne_zero.2 ha1
  have hΔ : (WA.map (residue A)).Δ ≠ 0 := by
    rw [ofJNe0Or1728_map, WeierstrassCurve.ofJNe0Or1728_Δ]
    show residue A tA ^ 2 * (residue A tA - 1728) ^ 9 ≠ 0
    have : residue A tA = algebraMap ℚbar (ResidueField A) a := hres
    rw [this, ← map_ofNat (algebraMap ℚbar (ResidueField A)) 1728, ← map_sub, ← map_pow,
      ← map_pow, ← map_mul]
    exact (map_ne_zero_iff _ hinj).2 (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ ha1'))
  have hc₆ : residue A WA.c₆ ≠ 0 := by
    rw [ofJNe0Or1728_c₆, map_neg, map_mul, map_pow, map_sub, map_ofNat]
    have : residue A tA = algebraMap ℚbar (ResidueField A) a := hres
    rw [this, ← map_ofNat (algebraMap ℚbar (ResidueField A)) 1728, ← map_sub, ← map_pow,
      ← map_mul, ← map_neg]
    exact (map_ne_zero_iff _ hinj).2 (neg_ne_zero.2 (mul_ne_zero ha0 (pow_ne_zero _ ha1')))
  have hN : ((M : ℕ) : ResidueField A) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚbar (ResidueField A))]
    exact (map_ne_zero_iff _ hinj).2 (Nat.cast_ne_zero.2 (NeZero.ne M))
  obtain ⟨e₁, -, hwv₁, -⟩ := exists_pointEquiv_orbitPolyW M ⊥ hWsub
  obtain ⟨e₂, -, hwv₂, -⟩ := exists_pointEquiv_orbitPolyW M ⊥ hWres
  have hbij : Function.Bijective (algebraMap ℚbar (ResidueField A)) :=
    ⟨hinj, place_isRational M W₀⟩
  let τ : ResidueField A ≃ₐ[ℚbar] ℚbar :=
    (AlgEquiv.ofBijective (Algebra.ofId ℚbar (ResidueField A)) hbij).symm
  have hτ : ∀ z, W₀.residueInv z = τ z := by
    intro z
    apply hinj
    rw [W₀.algebraMap_residueInv (place_isRational M W₀) z]
    exact ((AlgEquiv.ofBijective (Algebra.ofId ℚbar (ResidueField A)) hbij).apply_symm_apply z).symm
  let Red : (genericCurve.baseChange (MF M)).toAffine.Point →+
      ((fibreCurve a).baseChange ℚbar).toAffine.Point :=
    (Point.map (τ : ResidueField A →ₐ[ℚbar] ℚbar)).comp
      (e₂.toAddMonoidHom.comp ((reduceHom hΔ).comp e₁.toAddMonoidHom))
  refine ⟨Red, ?_, ?_⟩
  · intro P Q hP hQ hPQ
    have h1 : e₂ (reduceHom hΔ (e₁ P)) = e₂ (reduceHom hΔ (e₁ Q)) :=
      Point.map_injective _ hPQ
    have h2 := e₂.injective h1
    have h3 := P2MW.S_WeierstrassCurve_eq_of_reduceHom_eq_of_nsmul_eq_zero.solution hΔ hN
      (by rw [← map_nsmul, hP, map_zero]) (by rw [← map_nsmul, hQ, map_zero]) h2
    exact e₁.injective h3
  · intro H₁ P hP n
    obtain ⟨B, hBsub, hBres⟩ := exists_orbitPolyW_reduce hΔ M H₁ hN hc₆ (e₁ P)
      (by rw [← map_nsmul, hP, map_zero])
    rw [orbitPolyW_of_wv M e₁ hwv₁ H₁] at hBsub
    have hcoeff : (orbitPolyW M H₁ (genericCurve.baseChange (MF M)) P).coeff n =
        ((B.coeff n : A) : MF M) := by
      rw [← hBsub, Polynomial.coeff_map]
      rfl
    have hmem : (orbitPolyW M H₁ (genericCurve.baseChange (MF M)) P).coeff n ∈ A := by
      rw [hcoeff]
      exact (B.coeff n).2
    refine ⟨hmem, ?_⟩
    rw [Place.evalAt_of_mem W₀ hmem, hτ]
    have hr : residue A ⟨_, hmem⟩ = residue A (B.coeff n) :=
      congrArg (residue A) (Subtype.ext hcoeff)
    rw [hr, ← Polynomial.coeff_map, hBres, ← orbitPolyW_of_wv M e₂ hwv₂ H₁]
    have hmap := orbitPolyW_map (fibreCurve a) M H₁ (τ : ResidueField A →ₐ[ℚbar] ℚbar)
      (e₂ (reduceHom hΔ (e₁ P)))
    have := Polynomial.ext_iff.1 hmap n
    rw [Polynomial.coeff_map] at this
    exact this

open scoped Classical in
/-- **Reduction at a place over `j = a`.** -/
theorem exists_red (ha0 : a ≠ 0) (ha1 : a ≠ 1728) (W₀ : Place ℚbar (MF M))
    (hW₀ : 0 < W₀.ord (tM M - algebraMap ℚbar (MF M) a)) :
    ∃ Red : (genericCurve.baseChange (MF M)).toAffine.Point →+
        ((fibreCurve a).baseChange ℚbar).toAffine.Point,
      (∀ P Q, M • P = 0 → M • Q = 0 → Red P = Red Q → P = Q) ∧
      ∀ P, M • P = 0 → ∀ n,
        (orbitPolyW M H (genericCurve.baseChange (MF M)) P).coeff n ∈ W₀.toValuationSubring ∧
        W₀.evalAt ((orbitPolyW M H (genericCurve.baseChange (MF M)) P).coeff n) =
          (orbitPolyW M H ((fibreCurve a).baseChange ℚbar) (Red P)).coeff n := by
  obtain ⟨Red, h1, h2⟩ := exists_red_all M ha0 ha1 W₀ hW₀
  exact ⟨Red, h1, h2 H⟩

end Red

end Paper60.Descent

#print axioms Paper60.Descent.evalAt_restrictAlong
#print axioms Paper60.Descent.isRational_restrictAlong
#print axioms Paper60.Descent.exists_red_all
#print axioms Paper60.Descent.exists_red
