import FibreIsoClasses

/-!
# Galois and diamond actions on isomorphism classes of marked pairs

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026); the equivariant form of the
classification of the finite fibres (queue items U1/R5).

* `galClass r hb : IsoClass M H a → IsoClass M H b` (for `r a = b`):
  `[(E, ±H·Q)] ↦ [(E^r, ±H·Q^r)]`, with `Q^r` the image of `Q` under `(x, y) ↦ (r x, r y)`
  (`galPointEquiv`);
* `diamondClass d : IsoClass M H a → IsoClass M H a`: `[(E, ±H·Q)] ↦ [(E, ±H·dQ)]`.

Both are well defined (`galPair_iso`, `diamondPair_iso`). **`fibres_equivariant`**: the bijections
`PlaceOver M H a ≃ IsoClass M H a` (places of `F_H` over `j = a` ↔ isomorphism classes of marked
pairs with `j = a`) can be chosen so that `D_d • v ↦ diamondClass d` and
`g_r • v ↦ galClass r`, at all finite `a`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort
  SemilinearAut

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq image_orb)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section GalPoints

variable [DecidableEq ℚbar] (r : Gal) (W : WeierstrassCurve ℚbar)

/-- `(x, y) ↦ (r x, r y)` as an isomorphism `E(ℚbar) ≅ E^r(ℚbar)`. -/
def galPointEquiv : W.toAffine.Point ≃+ (W.map (r : ℚbar →+* ℚbar)).toAffine.Point :=
  AddEquiv.ofBijective (ringPointMap W (r : ℚbar →+* ℚbar))
    ⟨ringPointMap_injective _ _, by
      intro Q
      cases Q with
      | zero => exact ⟨0, map_zero _⟩
      | some x y h =>
        have hx : (r : ℚbar →+* ℚbar) (r.symm x) = x := r.apply_symm_apply x
        have hy : (r : ℚbar →+* ℚbar) (r.symm y) = y := r.apply_symm_apply y
        have h' : W.toAffine.Nonsingular (r.symm x) (r.symm y) :=
          (W.toAffine.map_nonsingular (r : ℚbar →+* ℚbar).injective _ _).mp (by rw [hx, hy]; exact h)
        refine ⟨.some _ _ h', ?_⟩
        show Point.some _ _ _ = _
        congr 1⟩

theorem galPointEquiv_some {x y : ℚbar} (h : W.toAffine.Nonsingular x y) :
    ∃ h', galPointEquiv r W (.some x y h) = .some (r x) (r y) h' :=
  ⟨(W.toAffine.map_nonsingular (r : ℚbar →+* ℚbar).injective x y).mpr h, rfl⟩

end GalPoints

section VCMap

theorem vcXInv_map (r : Gal) (C : VariableChange ℚbar) (x : ℚbar) :
    r (vcXInv C x) = vcXInv (C.map (r : ℚbar →+* ℚbar)) (r x) := by
  simp [vcXInv, VariableChange.map, Units.coe_map_inv]

theorem vcYInv_map (r : Gal) (C : VariableChange ℚbar) (x y : ℚbar) :
    r (vcYInv C x y) = vcYInv (C.map (r : ℚbar →+* ℚbar)) (r x) (r y) := by
  simp [vcYInv, VariableChange.map, Units.coe_map_inv]

end VCMap

section Actions

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- The Galois conjugate of a marked pair. -/
def galPair (r : Gal) {a b : ℚbar} (hb : r a = b) (p : MarkedPair M H a) : MarkedPair M H b where
  E := p.E.map (r : ℚbar →+* ℚbar)
  hj := by rw [map_j, p.hj, ← hb]; rfl
  s := markingMapE H (galPointEquiv r p.E) p.s

open scoped Classical in
theorem galPair_iso (r : Gal) {a b : ℚbar} (hb : r a = b) {p q : MarkedPair M H a}
    (h : PairIso M H p q) : PairIso M H (galPair M H r hb p) (galPair M H r hb q) := by
  obtain ⟨C, hC, T, hT, hs⟩ := h
  refine ⟨C.map (r : ℚbar →+* ℚbar), ?_,
    (galPointEquiv r p.E).symm.trans (T.trans (galPointEquiv r q.E)), fun x y hxy => ?_, ?_⟩
  · show C.map _ • p.E.map _ = q.E.map _
    rw [WeierstrassCurve.map_variableChange, hC]
  · have hx : (r : ℚbar →+* ℚbar) (r.symm x) = x := r.apply_symm_apply x
    have hy : (r : ℚbar →+* ℚbar) (r.symm y) = y := r.apply_symm_apply y
    have hxy' : p.E.toAffine.Nonsingular (r.symm x) (r.symm y) :=
      (p.E.toAffine.map_nonsingular (r : ℚbar →+* ℚbar).injective _ _).mp (by rw [hx, hy]; exact hxy)
    have h1 : (galPointEquiv r p.E).symm (.some x y hxy) = .some (r.symm x) (r.symm y) hxy' := by
      apply (galPointEquiv r p.E).injective
      rw [AddEquiv.apply_symm_apply]
      obtain ⟨h'', e⟩ := galPointEquiv_some r p.E hxy'
      rw [e]
      congr 1
      · exact hx.symm
      · exact hy.symm
    obtain ⟨h2, e2⟩ := hT _ _ hxy'
    obtain ⟨h3, e3⟩ := galPointEquiv_some r q.E h2
    have hX : r (vcXInv C (r.symm x)) = vcXInv (C.map (r : ℚbar →+* ℚbar)) x := by
      rw [vcXInv_map, r.apply_symm_apply]
    have hY : r (vcYInv C (r.symm x) (r.symm y)) =
        vcYInv (C.map (r : ℚbar →+* ℚbar)) x y := by
      rw [vcYInv_map, r.apply_symm_apply, r.apply_symm_apply]
    refine ⟨by rw [← hX, ← hY]; exact h3, ?_⟩
    show galPointEquiv r q.E (T ((galPointEquiv r p.E).symm (.some x y hxy))) = _
    rw [h1, e2, e3]
    congr 1
  · apply Subtype.ext
    show ((galPointEquiv r p.E).symm.trans (T.trans (galPointEquiv r q.E))) ''
        ((galPointEquiv r p.E) '' p.s.1) = (galPointEquiv r q.E) '' q.s.1
    rw [← hs, markingMapE_val, Set.image_image, Set.image_image]
    congr 1
    funext P
    simp

open scoped Classical in
/-- The Galois action on isomorphism classes of marked pairs. -/
def galClass (r : Gal) {a b : ℚbar} (hb : r a = b) : IsoClass M H a → IsoClass M H b :=
  Quotient.map (galPair M H r hb) (fun _ _ h => galPair_iso M H r hb h)

open scoped Classical in
theorem markingMapE_markingUnit {A B : Type*} [AddCommGroup A] [AddCommGroup B] (T : A ≃+ B)
    (d : (ZMod M)ˣ) (s : XH A M H) :
    markingMapE H T (markingUnit H d s) = markingUnit H d (markingMapE H T s) := by
  obtain ⟨hQ, hsQ⟩ := s.2.choose_spec
  set Q := s.2.choose with hQdef
  have hTQ : addOrderOf (T Q) = M := by rw [AddEquiv.addOrderOf_eq, hQ]
  have hTs : markingMapE H T s = ⟨orb H (T Q), T Q, hTQ, rfl⟩ := by
    apply Subtype.ext
    rw [markingMapE_val, hsQ]
    exact image_orb H T.toAddMonoidHom Q
  have himgT : ∀ R, T '' orb H R = orb H (T R) := fun R => image_orb H T.toAddMonoidHom R
  rw [hTs, markingUnit_mk H d hTQ]
  apply Subtype.ext
  rw [markingMapE_val]
  show T '' orb H ((d : ZMod M).val • Q) = orb H ((d : ZMod M).val • T Q)
  rw [himgT, map_nsmul]

open scoped Classical in
/-- The diamond on marked pairs: `(E, ±H·Q) ↦ (E, ±H·dQ)`. -/
def diamondPair (d : (ZMod M)ˣ) {a : ℚbar} (p : MarkedPair M H a) : MarkedPair M H a :=
  ⟨p.E, p.hj, markingUnit H d p.s⟩

open scoped Classical in
theorem diamondPair_iso (d : (ZMod M)ˣ) {a : ℚbar} {p q : MarkedPair M H a}
    (h : PairIso M H p q) : PairIso M H (diamondPair M H d p) (diamondPair M H d q) := by
  obtain ⟨C, hC, T, hT, hs⟩ := h
  exact ⟨C, hC, T, hT, by
    show markingMapE H T (markingUnit H d p.s) = markingUnit H d q.s
    rw [markingMapE_markingUnit, hs]⟩

open scoped Classical in
/-- The diamond action on isomorphism classes of marked pairs. -/
def diamondClass (d : (ZMod M)ˣ) {a : ℚbar} : IsoClass M H a → IsoClass M H a :=
  Quotient.map (diamondPair M H d) (fun _ _ h => diamondPair_iso M H d h)

end Actions

section Equivariance

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
/-- The class of `(E₀, π v)`. -/
def psiOf {a : ℚbar} (E₀ : WeierstrassCurve ℚbar) [E₀.IsElliptic] (hE₀ : E₀.j = a)
    (π : PlaceOver M H a → XH E₀.toAffine.Point M H) (v : PlaceOver M H a) : IsoClass M H a :=
  Quotient.mk (pairSetoid M H a) ⟨E₀, hE₀, π v⟩

open scoped Classical in
theorem psiOf_bijective {a : ℚbar} (E₀ : WeierstrassCurve ℚbar) [E₀.IsElliptic]
    (hE₀ : E₀.j = a) (G : Set (E₀.toAffine.Point ≃+ E₀.toAffine.Point))
    (π : PlaceOver M H a → XH E₀.toAffine.Point M H)
    (hinj : ∀ v v' : PlaceOver M H a, (∃ γ ∈ G, π v' = markingMap H γ (π v)) → v = v')
    (hsurj : ∀ s, ∃ v, ∃ γ ∈ G, π v = markingMap H γ s)
    (hp : ∀ p : MarkedPair M H a, ∃ s, PairIso M H p ⟨E₀, hE₀, s⟩)
    (hiso : ∀ s s' : XH E₀.toAffine.Point M H,
      PairIso M H (⟨E₀, hE₀, s⟩ : MarkedPair M H a) ⟨E₀, hE₀, s'⟩ ↔
        ∃ γ ∈ G, s' = markingMap H γ s) :
    Function.Bijective (psiOf M H E₀ hE₀ π) := by
  refine ⟨fun v v' h => hinj v v' ((hiso _ _).1 (Quotient.exact h)), fun c => ?_⟩
  induction c using Quotient.inductionOn with
  | h p =>
    obtain ⟨s, hs⟩ := hp p
    obtain ⟨v, γ, hγ, hv⟩ := hsurj s
    refine ⟨v, Quotient.sound ?_⟩
    have h2 : PairIso M H (⟨E₀, hE₀, s⟩ : MarkedPair M H a) ⟨E₀, hE₀, π v⟩ :=
      (hiso _ _).2 ⟨γ, hγ, hv⟩
    exact (pairIso_equivalence M H a).symm ((pairIso_equivalence M H a).trans hs h2)

open scoped Classical in
theorem psiOf_diamond {a : ℚbar} (E₀ : WeierstrassCurve ℚbar) [E₀.IsElliptic]
    (hE₀ : E₀.j = a) (G : Set (E₀.toAffine.Point ≃+ E₀.toAffine.Point))
    (π : PlaceOver M H a → XH E₀.toAffine.Point M H)
    (hdia : ∀ (d : (ZMod M)ˣ) (v : PlaceOver M H a)
      (hv : IsOver M H a (diamondAutHBar M H d • v.1)) (Q : E₀.toAffine.Point),
      addOrderOf Q = M → (π v).1 = orb H Q →
      ∃ γ ∈ G, (π ⟨_, hv⟩).1 = orb H (γ ((d : ZMod M).val • Q)))
    (hiso : ∀ s s' : XH E₀.toAffine.Point M H,
      PairIso M H (⟨E₀, hE₀, s⟩ : MarkedPair M H a) ⟨E₀, hE₀, s'⟩ ↔
        ∃ γ ∈ G, s' = markingMap H γ s)
    (d : (ZMod M)ˣ) (v : PlaceOver M H a) (hv : IsOver M H a (diamondAutHBar M H d • v.1)) :
    psiOf M H E₀ hE₀ π ⟨_, hv⟩ = diamondClass M H d (psiOf M H E₀ hE₀ π v) := by
  obtain ⟨hQ, hsQ⟩ := (π v).2.choose_spec
  set Q := (π v).2.choose with hQdef
  obtain ⟨γ, hγ, hπ⟩ := hdia d v hv _ hQ hsQ
  refine Quotient.sound ((pairIso_equivalence M H a).symm ((hiso _ _).2 ⟨γ, hγ, ?_⟩))
  apply Subtype.ext
  rw [hπ, markingMap_val]
  show orb H (γ ((d : ZMod M).val • Q)) = γ '' orb H ((d : ZMod M).val • Q)
  exact (image_orb H γ.toAddMonoidHom _).symm

open scoped Classical in
theorem psiOf_galois (r : Gal) {a b : ℚbar} (hb : r a = b) (Ea Eb : WeierstrassCurve ℚbar)
    [Ea.IsElliptic] [Eb.IsElliptic] (hEa : Ea.j = a) (hEb : Eb.j = b)
    (hmap : Ea.map (r : ℚbar →+* ℚbar) = Eb) (Gb : Set (Eb.toAffine.Point ≃+ Eb.toAffine.Point))
    (πa : PlaceOver M H a → XH Ea.toAffine.Point M H)
    (πb : PlaceOver M H b → XH Eb.toAffine.Point M H)
    (hgal : GaloisCompatible M H κ r a b Ea Eb Gb πa πb)
    (hiso : ∀ s s' : XH Eb.toAffine.Point M H,
      PairIso M H (⟨Eb, hEb, s⟩ : MarkedPair M H b) ⟨Eb, hEb, s'⟩ ↔
        ∃ γ ∈ Gb, s' = markingMap H γ s)
    (v : PlaceOver M H a) (hv : IsOver M H b (cyclotomicDiamondGalois M H κ r • v.1)) :
    psiOf M H Eb hEb πb ⟨_, hv⟩ = galClass M H r hb (psiOf M H Ea hEa πa v) := by
  obtain ⟨e, he, -, -⟩ := exists_pointEquiv_orbitPolyW 1 ⊤ hmap
  set T := (galPointEquiv r Ea).trans e with hTdef
  have hT : ∀ (x y : ℚbar) (h : Ea.toAffine.Nonsingular x y),
      ∃ h', T (.some x y h) = .some (r x) (r y) h' := by
    intro x y h
    obtain ⟨h1, e1⟩ := galPointEquiv_some r Ea h
    obtain ⟨h2, e2⟩ := he _ _ h1
    exact ⟨h2, by rw [hTdef, AddEquiv.trans_apply, e1, e2]⟩
  obtain ⟨hQ, hsQ⟩ := (πa v).2.choose_spec
  set Q := (πa v).2.choose with hQdef
  obtain ⟨γ, hγ, hπ⟩ := hgal T.toAddMonoidHom hT v hv _ hQ hsQ
  have himgT : ∀ R, T '' orb H R = orb H (T R) := fun R => image_orb H T.toAddMonoidHom R
  have himgγ : ∀ R, γ '' orb H R = orb H (γ R) := fun R => image_orb H γ.toAddMonoidHom R
  -- `galPair (Ea, πa v) ≅ (Eb, T(πa v))` by the identity change of variables.
  have h1 : PairIso M H (galPair M H r hb ⟨Ea, hEa, πa v⟩)
      ⟨Eb, hEb, markingMapE H T (πa v)⟩ := by
    refine ⟨1, by show (1 : VariableChange ℚbar) • Ea.map _ = Eb; rw [one_smul, hmap], e,
      fun x y hxy => ?_, ?_⟩
    · obtain ⟨h2, e2⟩ := he x y hxy
      rw [vcXInv_one, vcYInv_one]
      exact ⟨h2, e2⟩
    · apply Subtype.ext
      show e '' (galPointEquiv r Ea '' (πa v).1) = T '' (πa v).1
      rw [Set.image_image]
      rfl
  have h2 : PairIso M H (⟨Eb, hEb, markingMapE H T (πa v)⟩ : MarkedPair M H b)
      ⟨Eb, hEb, πb ⟨_, hv⟩⟩ := by
    refine (hiso _ _).2 ⟨γ, hγ, ?_⟩
    apply Subtype.ext
    rw [hπ, markingMap_val, markingMapE_val, hsQ, himgT, himgγ]
    rfl
  exact Quotient.sound ((pairIso_equivalence M H b).symm ((pairIso_equivalence M H b).trans h1 h2))

open scoped Classical in
include κ in
/-- **Equivariant classification of the finite fibres by isomorphism classes of marked pairs.**
The bijections between the places of `F_H` over `j = a` and the isomorphism classes of marked
pairs with `j = a` intertwine the diamonds with `diamondClass` and the Galois action `g_r` with
`galClass r`: on the ordinary locus (a family over all `a ≠ 0, 1728`, compatible with `a ↦ r a`)
and at `j = 1728` and `j = 0`. -/
theorem fibres_equivariant (hM2 : 2 ≤ M) :
    (∃ Ψ : ∀ a : ℚbar, a ≠ 0 → a ≠ 1728 → PlaceOver M H a → IsoClass M H a,
      (∀ a ha0 ha1, Function.Bijective (Ψ a ha0 ha1)) ∧
      (∀ a ha0 ha1 (d : (ZMod M)ˣ) (v : PlaceOver M H a)
        (hv : IsOver M H a (diamondAutHBar M H d • v.1)),
        Ψ a ha0 ha1 ⟨_, hv⟩ = diamondClass M H d (Ψ a ha0 ha1 v)) ∧
      ∀ (r : Gal) (a b : ℚbar) (ha0 : a ≠ 0) (ha1 : a ≠ 1728) (hb0 : b ≠ 0) (hb1 : b ≠ 1728)
        (hb : r a = b) (v : PlaceOver M H a)
        (hv : IsOver M H b (cyclotomicDiamondGalois M H κ r • v.1)),
        Ψ b hb0 hb1 ⟨_, hv⟩ = galClass M H r hb (Ψ a ha0 ha1 v)) ∧
    (∃ Ψ : PlaceOver M H 1728 → IsoClass M H 1728, Function.Bijective Ψ ∧
      (∀ (d : (ZMod M)ˣ) (v : PlaceOver M H 1728)
        (hv : IsOver M H 1728 (diamondAutHBar M H d • v.1)),
        Ψ ⟨_, hv⟩ = diamondClass M H d (Ψ v)) ∧
      ∀ (r : Gal) (hb : r 1728 = 1728) (v : PlaceOver M H 1728)
        (hv : IsOver M H 1728 (cyclotomicDiamondGalois M H κ r • v.1)),
        Ψ ⟨_, hv⟩ = galClass M H r hb (Ψ v)) ∧
    (∃ Ψ : PlaceOver M H 0 → IsoClass M H 0, Function.Bijective Ψ ∧
      (∀ (d : (ZMod M)ˣ) (v : PlaceOver M H 0)
        (hv : IsOver M H 0 (diamondAutHBar M H d • v.1)),
        Ψ ⟨_, hv⟩ = diamondClass M H d (Ψ v)) ∧
      ∀ (r : Gal) (hb : r 0 = 0) (v : PlaceOver M H 0)
        (hv : IsOver M H 0 (cyclotomicDiamondGalois M H κ r • v.1)),
        Ψ ⟨_, hv⟩ = galClass M H r hb (Ψ v)) := by
  obtain ⟨hord, h1728, h0⟩ := finite_locus_equivariant M H κ hM2
  refine ⟨?_, ?_, ?_⟩
  · choose π hπ using hord
    refine ⟨fun a ha0 ha1 => psiOf M H _ (fibreCurve_baseChange_j a) (π a ha0 ha1),
      fun a ha0 ha1 => ?_, fun a ha0 ha1 d v hv => ?_, fun r a b ha0 ha1 hb0 hb1 hb v hv => ?_⟩
    · obtain ⟨⟨hinj, hsurj, -⟩, -, -, -⟩ := hπ a ha0 ha1
      obtain ⟨hp, hiso⟩ := classify_ordinary M H ha0 ha1
      exact psiOf_bijective M H _ _ _ _ hinj hsurj hp hiso
    · obtain ⟨⟨-, -, hdia⟩, -, -, -⟩ := hπ a ha0 ha1
      obtain ⟨-, hiso⟩ := classify_ordinary M H ha0 ha1
      exact psiOf_diamond M H _ _ _ _ hdia hiso d v hv
    · subst hb
      obtain ⟨-, -, -, hgal⟩ := hπ a ha0 ha1
      obtain ⟨-, hspec, -, -⟩ := hπ (r a) hb0 hb1
      obtain ⟨-, hiso⟩ := classify_ordinary M H hb0 hb1
      exact psiOf_galois M H κ r rfl _ _ (fibreCurve_baseChange_j a) (fibreCurve_baseChange_j (r a))
        (fibreCurve_map r a) _ _ _ (hgal r _ hspec) hiso v hv
  · obtain ⟨β, π, -, hβ, ⟨hinj, hsurj, hdia⟩, -, hgal⟩ := h1728
    obtain ⟨hp, hiso⟩ := classify_1728 M H β hβ
    refine ⟨psiOf M H _ Eex1728_j π, psiOf_bijective M H _ _ _ _ hinj hsurj hp hiso,
      fun d v hv => psiOf_diamond M H _ _ _ _ hdia hiso d v hv, fun r hb v hv => ?_⟩
    exact psiOf_galois M H κ r hb _ _ Eex1728_j Eex1728_j (Eex1728_map r) _ _ _ (hgal r) hiso v hv
  · obtain ⟨β, π, -, hβ, ⟨hinj, hsurj, hdia⟩, -, hgal⟩ := h0
    obtain ⟨hp, hiso⟩ := classify_0 M H β hβ
    refine ⟨psiOf M H _ Eex0_j π, psiOf_bijective M H _ _ _ _ hinj hsurj hp hiso,
      fun d v hv => psiOf_diamond M H _ _ _ _ hdia hiso d v hv, fun r hb v hv => ?_⟩
    exact psiOf_galois M H κ r hb _ _ Eex0_j Eex0_j (Eex0_map r) _ _ _ (hgal r) hiso v hv

end Equivariance

end Paper60.Descent

#print axioms Paper60.Descent.galPair_iso
#print axioms Paper60.Descent.diamondPair_iso
#print axioms Paper60.Descent.psiOf_galois
#print axioms Paper60.Descent.fibres_equivariant
