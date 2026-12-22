import FibreExcEquiv
import FibreUnramified

/-!
# The finite locus of the `j`-line, with the actions

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item U1 of
`queue/HANDOFF.md`.

For every finite `a` we fix a Weierstrass model `E_a` with `j(E_a) = a` and a set `G_a` of
automorphisms of `E_a`:

* `a ≠ 0, 1728`: `E_a = ofJ a`, `G_a = {1}`;
* `a = 1728`: `E_a = E^ex_1728 : y² = x³ - 36x`, `G_a = {1, β}` with `β (x, y) = (-x, i y)`;
* `a = 0`: `E_a = E^ex_0 : y² = x³ - 2·1728⁴`, `G_a = {1, β, β²}` with `β (x, y) = (q x, y)`.

`finite_locus_equivariant`: the places of `F_H` over `j = a` are in bijection with the markings
`±H·Q` of `E_a` modulo `G_a` (`FibreClassified`), compatibly with the diamonds; the Galois action
`g_r` carries the classification at `a` to the one at `r a` along the coordinate transport
`(x, y) ↦ (r x, r y)`, modulo `G_{r a}` (`GaloisCompatible`); the ramification index of `j - a`
at `v` is `1` at ordinary `a` (`finite_fibre_unramified`), and at `a = 0, 1728` it is `1` when `G_a`
fixes the marking and `|G_a|` otherwise.

Since `-1` acts trivially on markings and `Aut(E_a) = ±G_a`, the markings modulo `G_a` are the
isomorphism classes of pairs `(E, ±H·Q)` with `j(E) = a` (`Aut(E_a)` is not formalized here).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort
  SemilinearAut

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq val_one_nsmul)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

theorem Eex1728_j : (Eex1728.baseChange ℚbar).j = 1728 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', Eex1728_baseChange]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, Eex1728]
  norm_num

theorem Eex0_j : (Eex0.baseChange ℚbar).j = 0 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', Eex0_baseChange]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, Eex0]
  norm_num

/-- Two additive maps with the same coordinate formula agree. -/
theorem eq_of_coords {W W' : WeierstrassCurve ℚbar} [DecidableEq ℚbar] (r : Gal)
    (T T' : W.toAffine.Point →+ W'.toAffine.Point)
    (hT : ∀ (x y : ℚbar) (h : W.toAffine.Nonsingular x y),
      ∃ h', T (.some x y h) = .some (r x) (r y) h')
    (hT' : ∀ (x y : ℚbar) (h : W.toAffine.Nonsingular x y),
      ∃ h', T' (.some x y h) = .some (r x) (r y) h') (P : W.toAffine.Point) : T P = T' P := by
  cases P with
  | zero =>
    have h0 : T Point.zero = 0 := map_zero T
    have h0' : T' Point.zero = 0 := map_zero T'
    rw [h0, h0']
  | some x y h =>
    obtain ⟨h1, e1⟩ := hT x y h
    obtain ⟨h2, e2⟩ := hT' x y h
    rw [e1, e2]

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
/-- The places over `a` are classified by the markings of `E` modulo `G`, compatibly with the
diamonds. -/
def FibreClassified (a : ℚbar) (E : WeierstrassCurve ℚbar)
    (G : Set (E.toAffine.Point ≃+ E.toAffine.Point))
    (π : PlaceOver M H a → XH E.toAffine.Point M H) : Prop :=
  (∀ v v' : PlaceOver M H a, (∃ γ ∈ G, π v' = markingMap H γ (π v)) → v = v') ∧
  (∀ s : XH E.toAffine.Point M H, ∃ v, ∃ γ ∈ G, π v = markingMap H γ s) ∧
  ∀ (d : (ZMod M)ˣ) (v : PlaceOver M H a) (hv : IsOver M H a (diamondAutHBar M H d • v.1))
    (Q : E.toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
    ∃ γ ∈ G, (π ⟨_, hv⟩).1 = orb H (γ ((d : ZMod M).val • Q))

open scoped Classical in
/-- The Galois action `g_r` carries the classification at `a` to the one at `b` along the
coordinate transport `(x, y) ↦ (r x, r y)`, modulo `G`. -/
def GaloisCompatible (r : Gal) (a b : ℚbar) (Ea Eb : WeierstrassCurve ℚbar)
    (G : Set (Eb.toAffine.Point ≃+ Eb.toAffine.Point))
    (πa : PlaceOver M H a → XH Ea.toAffine.Point M H)
    (πb : PlaceOver M H b → XH Eb.toAffine.Point M H) : Prop :=
  ∀ T : Ea.toAffine.Point →+ Eb.toAffine.Point,
    (∀ (x y : ℚbar) (h : Ea.toAffine.Nonsingular x y),
      ∃ h', T (.some x y h) = .some (r x) (r y) h') →
    ∀ (v : PlaceOver M H a) (hv : IsOver M H b (cyclotomicDiamondGalois M H κ r • v.1))
      (Q : Ea.toAffine.Point), addOrderOf Q = M → (πa v).1 = orb H Q →
      ∃ γ ∈ G, (πb ⟨_, hv⟩).1 = orb H (γ (T Q))

open scoped Classical in
theorem markingMap_refl' {A : Type*} [AddCommGroup A] (s : XH A M H) :
    markingMap H (AddEquiv.refl A) s = s := by
  apply Subtype.ext
  rw [markingMap_val]
  exact Set.image_id _

open scoped Classical in
include κ in
/-- **U1. The finite locus, with the Galois and diamond actions and the weights.** -/
theorem finite_locus_equivariant (hM2 : 2 ≤ M) :
    (∀ a : ℚbar, a ≠ 0 → a ≠ 1728 →
      ∃ π : PlaceOver M H a → Marking M H a,
        FibreClassified M H a ((fibreCurve a).baseChange ℚbar) {AddEquiv.refl _} π ∧
        (∀ v, Specializes M H (orbitCoeff M H κ hM2) v.1 (π v)) ∧
        (∀ v : PlaceOver M H a,
          v.1.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) a) = 1) ∧
        ∀ (r : Gal) (πb : PlaceOver M H (r a) → Marking M H (r a)),
          (∀ v, Specializes M H (orbitCoeff M H κ hM2) v.1 (πb v)) →
          GaloisCompatible M H κ r a (r a) ((fibreCurve a).baseChange ℚbar)
            ((fibreCurve (r a)).baseChange ℚbar) {AddEquiv.refl _} π πb) ∧
    (∃ (β : (Eex1728.baseChange ℚbar).toAffine.Point ≃+ (Eex1728.baseChange ℚbar).toAffine.Point)
      (π : PlaceOver M H 1728 → XH (Eex1728.baseChange ℚbar).toAffine.Point M H),
      (Eex1728.baseChange ℚbar).j = 1728 ∧
      (∃ i : ℚbar, i ^ 2 = -1 ∧
        ∀ (x y : ℚbar) (hxy : (Eex1728.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', β (.some x y hxy) = .some (-x) (i * y) h') ∧
      FibreClassified M H 1728 (Eex1728.baseChange ℚbar) {AddEquiv.refl _, β} π ∧
      (∀ v : PlaceOver M H 1728,
        v.1.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) 1728) =
          if markingMap H β (π v) = π v then 1 else 2) ∧
      ∀ r : Gal, GaloisCompatible M H κ r 1728 1728 (Eex1728.baseChange ℚbar)
        (Eex1728.baseChange ℚbar) {AddEquiv.refl _, β} π π) ∧
    (∃ (β : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
      (π : PlaceOver M H 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H),
      (Eex0.baseChange ℚbar).j = 0 ∧
      (∃ q : ℚbar, q ^ 3 = 1 ∧ q ≠ 1 ∧
        ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', β (.some x y hxy) = .some (q * x) y h') ∧
      FibreClassified M H 0 (Eex0.baseChange ℚbar) {AddEquiv.refl _, β, β.trans β} π ∧
      (∀ v : PlaceOver M H 0,
        v.1.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) 0) =
          if markingMap H β (π v) = π v then 1 else 3) ∧
      ∀ r : Gal, GaloisCompatible M H κ r 0 0 (Eex0.baseChange ℚbar)
        (Eex0.baseChange ℚbar) {AddEquiv.refl _, β, β.trans β} π π) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Ordinary fibres.
    intro a ha0 ha1
    obtain ⟨π, hπ, hrat⟩ := finite_fibre_spec M H κ hM2 ha0 ha1
    refine ⟨π, ⟨?_, ?_, ?_⟩, hπ, fun v => finite_fibre_unramified M H κ hM2 ha0 ha1 v, ?_⟩
    · rintro v v' ⟨γ, hγ, h⟩
      rw [Set.mem_singleton_iff.1 hγ, markingMap_refl'] at h
      exact π.injective h.symm
    · intro s
      exact ⟨π.symm s, AddEquiv.refl _, rfl, by rw [markingMap_refl', Equiv.apply_symm_apply]⟩
    · intro d v hv Q hQ hQv
      have hvQ : π v = ⟨orb H Q, Q, hQ, rfl⟩ := Subtype.ext hQv
      obtain ⟨hdQ, hspec⟩ := finite_fibre_diamond M H κ hM2 ha0 ha1 d v Q hQ (hvQ ▸ hπ v)
      refine ⟨AddEquiv.refl _, rfl, ?_⟩
      have := specializes_unique M H κ hM2 ha0 ha1 _ _ _ (hπ ⟨_, hv⟩) hspec
      rw [this]
      rfl
    · intro r πb hπb T hT v hv Q hQ hQv
      have hb0 : r a ≠ 0 := by
        rw [Ne, map_eq_zero_iff r r.injective]
        exact ha0
      have hb1 : r a ≠ 1728 := by
        intro h
        apply ha1
        apply r.injective
        rw [h, map_ofNat]
      obtain ⟨T₀, hT₀, -, hT₀ord, hT₀poly⟩ := exists_galTransport M H r a
      have hTT : T Q = T₀ Q := eq_of_coords r T T₀ hT hT₀ Q
      have hvQ : π v = ⟨orb H Q, Q, hQ, rfl⟩ := Subtype.ext hQv
      have hT₀Q : addOrderOf (T₀ Q) = M := by rw [hT₀ord, hQ]
      have hspec : Specializes M H (orbitCoeff M H κ hM2) (cyclotomicDiamondGalois M H κ r • v.1)
          (⟨orb H (T₀ Q), T₀ Q, hT₀Q, rfl⟩ : Marking M H (r a)) := by
        intro n
        obtain ⟨hmem, hval⟩ := galois_specializes M H κ hM2 r (hrat v) (hπ v) n
        refine ⟨hmem, ?_⟩
        rw [hval, hvQ, markingPoly_mk M H Q hQ, markingPoly_mk M H (T₀ Q) hT₀Q,
          orbitPoly_eq_orbitPolyW, orbitPoly_eq_orbitPolyW, hT₀poly, Polynomial.coeff_map]
        rfl
      refine ⟨AddEquiv.refl _, rfl, ?_⟩
      have := specializes_unique M H κ hM2 hb0 hb1 _ _ _ (hπb ⟨_, hv⟩) hspec
      rw [this, hTT]
      rfl
  · -- `j = 1728`.
    obtain ⟨β, π, hβ, hββ, hinj, hsurj, hweight, hgal, hdia⟩ := fibre_1728_equivariant M H κ hM2
    refine ⟨β, π, Eex1728_j, hβ, ⟨?_, ?_, ?_⟩, hweight, ?_⟩
    · rintro v v' ⟨γ, hγ, h⟩
      apply hinj
      rcases hγ with rfl | rfl
      · left
        rw [h, markingMap_refl']
      · exact Or.inr h
    · intro s
      obtain ⟨v, hv | hv⟩ := hsurj s
      · exact ⟨v, AddEquiv.refl _, Or.inl rfl, by rw [hv, markingMap_refl']⟩
      · exact ⟨v, β, Or.inr rfl, hv⟩
    · intro d v hv Q hQ hQv
      rcases hdia d v hv Q hQ hQv with h | h
      · exact ⟨AddEquiv.refl _, Or.inl rfl, h⟩
      · exact ⟨β, Or.inr rfl, h⟩
    · intro r T hT v hv Q hQ hQv
      rcases hgal r T hT v hv Q hQ hQv with h | h
      · exact ⟨AddEquiv.refl _, Or.inl rfl, h⟩
      · exact ⟨β, Or.inr rfl, h⟩
  · -- `j = 0`.
    obtain ⟨β, π, hβ, hβββ, hinj, hsurj, hweight, hgal, hdia⟩ := fibre_0_equivariant M H κ hM2
    refine ⟨β, π, Eex0_j, hβ, ⟨?_, ?_, ?_⟩, hweight, ?_⟩
    · rintro v v' ⟨γ, hγ, h⟩
      apply hinj
      rcases hγ with rfl | rfl | rfl
      · left
        rw [h, markingMap_refl']
      · exact Or.inr (Or.inl h)
      · right; right
        rw [h, ← markingMap_comp]
    · intro s
      obtain ⟨v, hv | hv | hv⟩ := hsurj s
      · exact ⟨v, AddEquiv.refl _, Or.inl rfl, by rw [hv, markingMap_refl']⟩
      · exact ⟨v, β, Or.inr (Or.inl rfl), hv⟩
      · exact ⟨v, β.trans β, Or.inr (Or.inr rfl), by rw [hv, markingMap_comp]⟩
    · intro d v hv Q hQ hQv
      rcases hdia d v hv Q hQ hQv with h | h | h
      · exact ⟨AddEquiv.refl _, Or.inl rfl, h⟩
      · exact ⟨β, Or.inr (Or.inl rfl), h⟩
      · exact ⟨β.trans β, Or.inr (Or.inr rfl), h⟩
    · intro r T hT v hv Q hQ hQv
      rcases hgal r T hT v hv Q hQ hQv with h | h | h
      · exact ⟨AddEquiv.refl _, Or.inl rfl, h⟩
      · exact ⟨β, Or.inr (Or.inl rfl), h⟩
      · exact ⟨β.trans β, Or.inr (Or.inr rfl), h⟩

end Paper60.Descent

#print axioms Paper60.Descent.Eex1728_j
#print axioms Paper60.Descent.Eex0_j
#print axioms Paper60.Descent.finite_locus_equivariant
