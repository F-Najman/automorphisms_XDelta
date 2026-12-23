import FibreE1728Main
import FibreE0Main

/-!
# Galois and diamond equivariance at the exceptional fibres

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item E5 of
`queue/HANDOFF.md`.

For the fibre maps `π` of `fibre_1728_core` and `fibre_0_core` (places of `F_H` over `j = 1728`,
resp. `j = 0`, to markings of `E^ex_1728 : y² = x³ - 36x`, resp. `E^ex_0 : y² = x³ - 2·1728⁴`):

* **Galois** (`fibre_1728_equivariant`, `fibre_0_equivariant`): for `r ∈ Gal(ℚbar/ℚ)` and any
  additive map `T` acting on points by `(x, y) ↦ (r x, r y)` (one exists, `exists_galTransport_self`),
  if `π v = ±H·Q` then `π (g_r • v) = ±H·γ(T Q)` for some `γ ∈ ⟨β⟩`.
* **Diamond**: if `π v = ±H·Q` then `π (D_d • v) = ±H·γ(d Q)` for some `γ ∈ ⟨β⟩`.
* **Weights**: `ord_v(j - 1728) = 1` if `β` fixes `π v` and `2` otherwise; `ord_v(j) = 1` if `β`
  fixes `π v` and `3` otherwise (from FLT's count of embeddings restricting to `v`).

The proof compares the specializations of `excPoly1728`/`excPoly0` (`FibreExcCoeff`), whose
coefficients are fixed by `g_r` and moved by `D_d` like the `c^{(e)}`, and separates markings
modulo `⟨β⟩` by `exists_mem_orb_of_powMarkPoly_eq`.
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

section Transport

variable {W : WeierstrassCurve ℚbar} [DecidableEq ℚbar]

/-- A Galois transport of a curve with Galois-stable coefficients. -/
theorem exists_galTransport_self (r : Gal) (hW : W.map (r : ℚbar →+* ℚbar) = W) :
    ∃ T : W.toAffine.Point →+ W.toAffine.Point,
      ∀ (x y : ℚbar) (h : W.toAffine.Nonsingular x y),
        ∃ h', T (.some x y h) = .some (r x) (r y) h' := by
  obtain ⟨e, he, -, -⟩ := exists_pointEquiv_orbitPolyW 1 ⊤ hW
  refine ⟨e.toAddMonoidHom.comp (ringPointMap W (r : ℚbar →+* ℚbar)), fun x y h => ?_⟩
  obtain ⟨h', hh'⟩ := he (r x) (r y)
    ((W.toAffine.map_nonsingular (r : ℚbar →+* ℚbar).injective x y).mpr h)
  exact ⟨h', hh'⟩

theorem galTransport_injective (r : Gal) (T : W.toAffine.Point →+ W.toAffine.Point)
    (hT : ∀ (x y : ℚbar) (h : W.toAffine.Nonsingular x y),
      ∃ h', T (.some x y h) = .some (r x) (r y) h') : Function.Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun P hP => ?_
  cases P with
  | zero => rfl
  | some x y h =>
    obtain ⟨h', hh'⟩ := hT x y h
    rw [hh'] at hP
    cases hP

theorem xc_galTransport (r : Gal) (T : W.toAffine.Point →+ W.toAffine.Point)
    (hT : ∀ (x y : ℚbar) (h : W.toAffine.Nonsingular x y),
      ∃ h', T (.some x y h) = .some (r x) (r y) h') (P : W.toAffine.Point) :
    xc (T P) = (r : ℚbar →+* ℚbar) (xc P) := by
  cases P with
  | zero =>
    have h0 : T Point.zero = 0 := map_zero T
    rw [h0]
    show (0 : ℚbar) = r 0
    rw [map_zero]
  | some x y h =>
    obtain ⟨h', hh'⟩ := hT x y h
    rw [hh', xc_some, xc_some]
    rfl

theorem Eex1728_map (r : Gal) :
    (Eex1728.baseChange ℚbar).map (r : ℚbar →+* ℚbar) = Eex1728.baseChange ℚbar := by
  rw [Eex1728_baseChange]
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> simp [Eex1728, map_ofNat]

theorem Eex0_map (r : Gal) :
    (Eex0.baseChange ℚbar).map (r : ℚbar →+* ℚbar) = Eex0.baseChange ℚbar := by
  rw [Eex0_baseChange]
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> simp [Eex0, map_ofNat]

end Transport

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
include κ in
/-- The Galois action fixes the coefficients of `excPoly1728 1` and `excPoly0 1`. -/
theorem galois_fix_excPoly (hM2 : 2 ≤ M) (r : Gal) (n : ℕ) :
    cyclotomicDiamondGalois M H κ r • (excPoly1728 M H κ hM2 1).coeff n =
        (excPoly1728 M H κ hM2 1).coeff n ∧
      cyclotomicDiamondGalois M H κ r • (excPoly0 M H κ hM2 1).coeff n =
        (excPoly0 M H κ hM2 1).coeff n := by
  obtain ⟨hj, hc, -, -⟩ := orbitCoeff_spec M H κ hM2
  set g := cyclotomicDiamondGalois M H κ r with hg
  let φ := MulSemiringAction.toRingHom _ (xHFunctionFieldBar M H) g
  have hφapp : ∀ x, φ x = g • x := fun x => rfl
  have hφc : ∀ n, φ (shiftCoeff M H κ hM2 1 n) = shiftCoeff M H κ hM2 1 n := fun n => by
    rw [hφapp, shiftCoeff_one]
    exact cdg_smul_of_mem M H κ r (hc n)
  have hφj : φ (jBar M H) = jBar M H := by rw [hφapp]; exact cdg_smul_of_mem M H κ r hj
  have hφq : φ (algebraMap ℚbar _ q0) = algebraMap ℚbar (xHFunctionFieldBar M H) q0 ∨
      φ (algebraMap ℚbar _ q0) = algebraMap ℚbar (xHFunctionFieldBar M H) q0 ^ 2 := by
    rw [hφapp, hg, cdg_smul_algebraMap]
    have h3 : (r q0) ^ 3 = 1 := by rw [← map_pow, q0_pow, map_one]
    have h1 : r q0 ≠ 1 := by
      intro h
      apply q0_ne
      apply r.injective
      rw [h, map_one]
    rcases eq_q0_or_sq h3 h1 with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, map_pow])
  have h1 := Polynomial.ext_iff.1 (excPoly1728_map_hom M H κ hM2 φ 1 1 hφc hφj) n
  have h0 := Polynomial.ext_iff.1 (excPoly0_map_hom M H κ hM2 φ 1 1 hφc hφj hφq) n
  rw [Polynomial.coeff_map] at h1 h0
  exact ⟨h1, h0⟩

open scoped Classical in
include κ in
/-- The diamond moves the coefficients of `excPoly1728 d`, `excPoly0 d` to those of `e = 1`. -/
theorem diamond_excPoly (hM2 : 2 ≤ M) (d : (ZMod M)ˣ) (n : ℕ) :
    diamondAutHBar M H d ((excPoly1728 M H κ hM2 d).coeff n) =
        (excPoly1728 M H κ hM2 1).coeff n ∧
      diamondAutHBar M H d ((excPoly0 M H κ hM2 d).coeff n) = (excPoly0 M H κ hM2 1).coeff n := by
  set D := diamondAutHBar M H d
  let φ : xHFunctionFieldBar M H →+* xHFunctionFieldBar M H := D.toAlgHom.toRingHom
  have hφc : ∀ n, φ (shiftCoeff M H κ hM2 d n) = shiftCoeff M H κ hM2 1 n := fun n => by
    show D _ = _
    rw [diamond_shiftCoeff, mul_inv_cancel]
  have hφj : φ (jBar M H) = jBar M H := diamond_jBar M H κ hM2 d
  have hφq : φ (algebraMap ℚbar _ q0) = algebraMap ℚbar (xHFunctionFieldBar M H) q0 ∨
      φ (algebraMap ℚbar _ q0) = algebraMap ℚbar (xHFunctionFieldBar M H) q0 ^ 2 :=
    Or.inl (D.commutes q0)
  have h1 := Polynomial.ext_iff.1 (excPoly1728_map_hom M H κ hM2 φ d 1 hφc hφj) n
  have h0 := Polynomial.ext_iff.1 (excPoly0_map_hom M H κ hM2 φ d 1 hφc hφj hφq) n
  rw [Polynomial.coeff_map] at h1 h0
  exact ⟨h1, h0⟩

theorem nsmul_unit_addOrderOf {A : Type*} [AddCommGroup A] {P : A} (hP : addOrderOf P = M)
    (d : (ZMod M)ˣ) : addOrderOf ((d : ZMod M).val • P) = M := by
  rw [Nat.Coprime.addOrderOf_nsmul (by rw [hP]; exact (ZMod.val_coe_unit_coprime d).symm), hP]

theorem mem_orb_unit {A : Type*} [AddCommGroup A] {P Q : A} (hPQ : P ∈ orb H Q)
    (d : (ZMod M)ˣ) : (d : ZMod M).val • P ∈ orb H ((d : ZMod M).val • Q) := by
  obtain ⟨u, hu, rfl⟩ := hPQ
  exact ⟨u, hu, smul_comm _ _ _⟩

open scoped Classical in
include κ in
/-- **E5 at `j = 1728`**, for any fibre data of `fibre_1728_core`. -/
theorem equivariant_1728_of (hM2 : 2 ≤ M)
    (β : (Eex1728.baseChange ℚbar).toAffine.Point ≃+ (Eex1728.baseChange ℚbar).toAffine.Point)
    (π : PlaceOver M H 1728 → XH (Eex1728.baseChange ℚbar).toAffine.Point M H)
    (h : Exc1728Data M H κ hM2 β π) :
    (∀ (r : Gal) (T : (Eex1728.baseChange ℚbar).toAffine.Point →+
          (Eex1728.baseChange ℚbar).toAffine.Point),
        (∀ (x y : ℚbar) (h : (Eex1728.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', T (.some x y h) = .some (r x) (r y) h') →
        ∀ (v : PlaceOver M H 1728) (hv : IsOver M H 1728 (cyclotomicDiamondGalois M H κ r • v.1))
          (Q : (Eex1728.baseChange ℚbar).toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
          (π ⟨_, hv⟩).1 = orb H (T Q) ∨ (π ⟨_, hv⟩).1 = orb H (β (T Q))) ∧
      ∀ (d : (ZMod M)ˣ) (v : PlaceOver M H 1728)
        (hv : IsOver M H 1728 (diamondAutHBar M H d • v.1))
        (Q : (Eex1728.baseChange ℚbar).toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
        (π ⟨_, hv⟩).1 = orb H ((d : ZMod M).val • Q) ∨
          (π ⟨_, hv⟩).1 = orb H (β ((d : ZMod M).val • Q)) := by
  obtain ⟨⟨i, hi, hβc⟩, hββ, hinj, hsurj, hweight, hspec⟩ := h
  have hβx : ∀ P, xc (β P) = -xc P := by
    intro P
    cases P with
    | zero =>
      have h0 : β Point.zero = 0 := map_zero β
      rw [h0]
      show (0 : ℚbar) = -0
      rw [neg_zero]
    | some x y h =>
      obtain ⟨h', e⟩ := hβc x y h
      rw [e, xc_some, xc_some]
  have hsep : ∀ {Q Q' : (Eex1728.baseChange ℚbar).toAffine.Point}, addOrderOf Q = M →
      addOrderOf Q' = M → powMarkPoly M H 2 Q = powMarkPoly M H 2 Q' →
      orb H Q' = orb H Q ∨ orb H Q' = orb H (β Q) := by
    intro Q Q' hQ hQ' h
    have hG : ∀ (P : (Eex1728.baseChange ℚbar).toAffine.Point) (z : ℚbar), z ^ 2 = xc P ^ 2 →
        ∃ γ ∈ ({AddEquiv.refl _, β} : Set ((Eex1728.baseChange ℚbar).toAffine.Point ≃+
          (Eex1728.baseChange ℚbar).toAffine.Point)), xc (γ P) = z := by
      intro P z hz
      have h0 : (z - xc P) * (z + xc P) = 0 := by linear_combination hz
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact ⟨AddEquiv.refl _, Or.inl rfl, by
          rw [AddEquiv.refl_apply]
          linear_combination -h0⟩
      · exact ⟨β, Or.inr rfl, by
          rw [hβx]
          linear_combination -h0⟩
    obtain ⟨γ, hγ, hmem⟩ := exists_mem_orb_of_powMarkPoly_eq M H hM2 2 _ hG hQ hQ' h
    have hγQ : M • γ Q = 0 := by rw [← map_nsmul, nsmul_of_addOrderOf_eq hQ, map_zero]
    have := orb_eq_of_mem H hγQ hmem
    rcases hγ with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this
  refine ⟨?_, ?_⟩
  · intro r T hT v hv Q hQ hQv
    obtain ⟨Q₀, hQ₀, hπ₀, hrat, hsp, -⟩ := hspec v
    obtain ⟨Q₁, hQ₁, hπ₁, -, hsp₁, -⟩ := hspec ⟨_, hv⟩
    have hQ₀Q : orb H Q₀ = orb H Q := by rw [← hQv, hπ₀]
    have hQ₀mem : Q₀ ∈ orb H Q := hQ₀Q ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ₀)
    have hpoly₀ : powMarkPoly M H 2 Q₀ = powMarkPoly M H 2 Q :=
      powMarkPoly_eq_of_mem M H 2 (nsmul_of_addOrderOf_eq hQ) hQ₀mem
    have hTQ : addOrderOf (T Q) = M := by
      rw [addOrderOf_injective T (galTransport_injective r T hT) Q, hQ]
    have hpoly : powMarkPoly M H 2 (T Q) = powMarkPoly M H 2 Q₁ := by
      ext n
      obtain ⟨hmem, hval⟩ := hsp 1 n
      obtain ⟨-, hval'⟩ := evalAt_semilinear_smul (cyclotomicDiamondGalois M H κ r) v.1 hrat hmem
      rw [(galois_fix_excPoly M H κ hM2 r n).1] at hval'
      have h1 := (hsp₁ 1 n).2
      rw [Units.val_one, val_one_nsmul (nsmul_of_addOrderOf_eq hQ₁)] at h1
      rw [← h1]
      show _ = (cyclotomicDiamondGalois M H κ r • v.1).evalAt _
      rw [hval', baseAut_cyclotomicDiamondGalois, hval, Units.val_one,
        val_one_nsmul (nsmul_of_addOrderOf_eq hQ₀), hpoly₀,
        powMarkPoly_map M H T (r : ℚbar →+* ℚbar) (xc_galTransport r T hT) 2 Q,
        Polynomial.coeff_map]
      rfl
    have horb := congrArg Subtype.val hπ₁
    rw [horb]
    exact hsep hTQ hQ₁ hpoly
  · intro d v hv Q hQ hQv
    obtain ⟨Q₀, hQ₀, hπ₀, hrat, hsp, -⟩ := hspec v
    obtain ⟨Q₁, hQ₁, hπ₁, -, hsp₁, -⟩ := hspec ⟨_, hv⟩
    have hQ₀Q : orb H Q₀ = orb H Q := by rw [← hQv, hπ₀]
    have hQ₀mem : Q₀ ∈ orb H Q := hQ₀Q ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ₀)
    have hdQ := nsmul_unit_addOrderOf M hQ d
    have hpoly : powMarkPoly M H 2 ((d : ZMod M).val • Q) = powMarkPoly M H 2 Q₁ := by
      ext n
      obtain ⟨hmem, hval⟩ := hsp d n
      have h1 := (hsp₁ 1 n).2
      rw [Units.val_one, val_one_nsmul (nsmul_of_addOrderOf_eq hQ₁)] at h1
      rw [← h1]
      show _ = (diamondAutHBar M H d • v.1).evalAt _
      rw [← (diamond_excPoly M H κ hM2 d n).1, Place.evalAt_smul (diamondAutHBar M H d) v.1 hrat hmem,
        hval, powMarkPoly_eq_of_mem M H 2 (nsmul_of_addOrderOf_eq hdQ) (mem_orb_unit M H hQ₀mem d)]
    have horb := congrArg Subtype.val hπ₁
    rw [horb]
    exact hsep hdQ hQ₁ hpoly

open scoped Classical in
include κ in
/-- **E5 at `j = 1728`.** -/
theorem fibre_1728_equivariant (hM2 : 2 ≤ M) :
    ∃ (β : (Eex1728.baseChange ℚbar).toAffine.Point ≃+ (Eex1728.baseChange ℚbar).toAffine.Point)
      (π : PlaceOver M H 1728 → XH (Eex1728.baseChange ℚbar).toAffine.Point M H),
      (∃ i : ℚbar, i ^ 2 = -1 ∧
        ∀ (x y : ℚbar) (hxy : (Eex1728.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', β (.some x y hxy) = .some (-x) (i * y) h') ∧
      (∀ P, β (β P) = -P) ∧
      (∀ v v' : PlaceOver M H 1728, (π v' = π v ∨ π v' = markingMap H β (π v)) → v = v') ∧
      (∀ s : XH (Eex1728.baseChange ℚbar).toAffine.Point M H,
        ∃ v, π v = s ∨ π v = markingMap H β s) ∧
      (∀ v : PlaceOver M H 1728,
        v.1.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) 1728) =
          if markingMap H β (π v) = π v then 1 else 2) ∧
      (∀ (r : Gal) (T : (Eex1728.baseChange ℚbar).toAffine.Point →+
          (Eex1728.baseChange ℚbar).toAffine.Point),
        (∀ (x y : ℚbar) (h : (Eex1728.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', T (.some x y h) = .some (r x) (r y) h') →
        ∀ (v : PlaceOver M H 1728) (hv : IsOver M H 1728 (cyclotomicDiamondGalois M H κ r • v.1))
          (Q : (Eex1728.baseChange ℚbar).toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
          (π ⟨_, hv⟩).1 = orb H (T Q) ∨ (π ⟨_, hv⟩).1 = orb H (β (T Q))) ∧
      ∀ (d : (ZMod M)ˣ) (v : PlaceOver M H 1728)
        (hv : IsOver M H 1728 (diamondAutHBar M H d • v.1))
        (Q : (Eex1728.baseChange ℚbar).toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
        (π ⟨_, hv⟩).1 = orb H ((d : ZMod M).val • Q) ∨
          (π ⟨_, hv⟩).1 = orb H (β ((d : ZMod M).val • Q)) := by
  obtain ⟨β, π, h⟩ := fibre_1728_core M H κ hM2
  obtain ⟨hgal, hdia⟩ := equivariant_1728_of M H κ hM2 β π h
  obtain ⟨hβ, hββ, hinj, hsurj, hweight, -⟩ := h
  exact ⟨β, π, hβ, hββ, hinj, hsurj, hweight, hgal, hdia⟩

open scoped Classical in
include κ in
/-- **E5 at `j = 0`**, for any fibre data of `fibre_0_core`. -/
theorem equivariant_0_of (hM2 : 2 ≤ M)
    (β : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
    (π : PlaceOver M H 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H)
    (h : Exc0Data M H κ hM2 β π) :
    (∀ (r : Gal) (T : (Eex0.baseChange ℚbar).toAffine.Point →+
          (Eex0.baseChange ℚbar).toAffine.Point),
        (∀ (x y : ℚbar) (h : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', T (.some x y h) = .some (r x) (r y) h') →
        ∀ (v : PlaceOver M H 0) (hv : IsOver M H 0 (cyclotomicDiamondGalois M H κ r • v.1))
          (Q : (Eex0.baseChange ℚbar).toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
          (π ⟨_, hv⟩).1 = orb H (T Q) ∨ (π ⟨_, hv⟩).1 = orb H (β (T Q)) ∨
            (π ⟨_, hv⟩).1 = orb H (β (β (T Q)))) ∧
      ∀ (d : (ZMod M)ˣ) (v : PlaceOver M H 0)
        (hv : IsOver M H 0 (diamondAutHBar M H d • v.1))
        (Q : (Eex0.baseChange ℚbar).toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
        (π ⟨_, hv⟩).1 = orb H ((d : ZMod M).val • Q) ∨
          (π ⟨_, hv⟩).1 = orb H (β ((d : ZMod M).val • Q)) ∨
          (π ⟨_, hv⟩).1 = orb H (β (β ((d : ZMod M).val • Q))) := by
  obtain ⟨⟨q, hq3, hq1, hβc⟩, hβββ, hinj, hsurj, hweight, hspec⟩ := h
  have hqq : q ^ 2 + q + 1 = 0 := by
    have h : (q - 1) * (q ^ 2 + q + 1) = 0 := by linear_combination hq3
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hq1)
  have hβx : ∀ P, xc (β P) = q * xc P := by
    intro P
    cases P with
    | zero =>
      have h0 : β Point.zero = 0 := map_zero β
      rw [h0]
      show (0 : ℚbar) = q * 0
      rw [mul_zero]
    | some x y h =>
      obtain ⟨h', e⟩ := hβc x y h
      rw [e, xc_some, xc_some]
  have hsep : ∀ {Q Q' : (Eex0.baseChange ℚbar).toAffine.Point}, addOrderOf Q = M →
      addOrderOf Q' = M → powMarkPoly M H 3 Q = powMarkPoly M H 3 Q' →
      orb H Q' = orb H Q ∨ orb H Q' = orb H (β Q) ∨ orb H Q' = orb H (β (β Q)) := by
    intro Q Q' hQ hQ' h
    have hG : ∀ (P : (Eex0.baseChange ℚbar).toAffine.Point) (z : ℚbar), z ^ 3 = xc P ^ 3 →
        ∃ γ ∈ ({AddEquiv.refl _, β, β.trans β} : Set ((Eex0.baseChange ℚbar).toAffine.Point ≃+
          (Eex0.baseChange ℚbar).toAffine.Point)), xc (γ P) = z := by
      intro P z hz
      have h0 : (z - xc P) * (z - q * xc P) * (z - q ^ 2 * xc P) = 0 := by
        linear_combination hz - xc P * z ^ 2 * hqq + xc P ^ 2 * z * q * hqq - xc P ^ 3 * hq3
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact ⟨AddEquiv.refl _, Or.inl rfl, by
            rw [AddEquiv.refl_apply]
            linear_combination -h0⟩
        · exact ⟨β, Or.inr (Or.inl rfl), by
            rw [hβx]
            linear_combination -h0⟩
      · exact ⟨β.trans β, Or.inr (Or.inr rfl), by
          rw [AddEquiv.trans_apply, hβx, hβx]
          linear_combination -h0⟩
    obtain ⟨γ, hγ, hmem⟩ := exists_mem_orb_of_powMarkPoly_eq M H hM2 3 _ hG hQ hQ' h
    have hγQ : M • γ Q = 0 := by rw [← map_nsmul, nsmul_of_addOrderOf_eq hQ, map_zero]
    have := orb_eq_of_mem H hγQ hmem
    rcases hγ with rfl | rfl | rfl
    · exact Or.inl this
    · exact Or.inr (Or.inl this)
    · exact Or.inr (Or.inr this)
  refine ⟨?_, ?_⟩
  · intro r T hT v hv Q hQ hQv
    obtain ⟨Q₀, hQ₀, hπ₀, hrat, hsp, -⟩ := hspec v
    obtain ⟨Q₁, hQ₁, hπ₁, -, hsp₁, -⟩ := hspec ⟨_, hv⟩
    have hQ₀Q : orb H Q₀ = orb H Q := by rw [← hQv, hπ₀]
    have hQ₀mem : Q₀ ∈ orb H Q := hQ₀Q ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ₀)
    have hpoly₀ : powMarkPoly M H 3 Q₀ = powMarkPoly M H 3 Q :=
      powMarkPoly_eq_of_mem M H 3 (nsmul_of_addOrderOf_eq hQ) hQ₀mem
    have hTQ : addOrderOf (T Q) = M := by
      rw [addOrderOf_injective T (galTransport_injective r T hT) Q, hQ]
    have hpoly : powMarkPoly M H 3 (T Q) = powMarkPoly M H 3 Q₁ := by
      ext n
      obtain ⟨hmem, hval⟩ := hsp 1 n
      obtain ⟨-, hval'⟩ := evalAt_semilinear_smul (cyclotomicDiamondGalois M H κ r) v.1 hrat hmem
      rw [(galois_fix_excPoly M H κ hM2 r n).2] at hval'
      have h1 := (hsp₁ 1 n).2
      rw [Units.val_one, val_one_nsmul (nsmul_of_addOrderOf_eq hQ₁)] at h1
      rw [← h1]
      show _ = (cyclotomicDiamondGalois M H κ r • v.1).evalAt _
      rw [hval', baseAut_cyclotomicDiamondGalois, hval, Units.val_one,
        val_one_nsmul (nsmul_of_addOrderOf_eq hQ₀), hpoly₀,
        powMarkPoly_map M H T (r : ℚbar →+* ℚbar) (xc_galTransport r T hT) 3 Q,
        Polynomial.coeff_map]
      rfl
    have horb := congrArg Subtype.val hπ₁
    rw [horb]
    exact hsep hTQ hQ₁ hpoly
  · intro d v hv Q hQ hQv
    obtain ⟨Q₀, hQ₀, hπ₀, hrat, hsp, -⟩ := hspec v
    obtain ⟨Q₁, hQ₁, hπ₁, -, hsp₁, -⟩ := hspec ⟨_, hv⟩
    have hQ₀Q : orb H Q₀ = orb H Q := by rw [← hQv, hπ₀]
    have hQ₀mem : Q₀ ∈ orb H Q := hQ₀Q ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ₀)
    have hdQ := nsmul_unit_addOrderOf M hQ d
    have hpoly : powMarkPoly M H 3 ((d : ZMod M).val • Q) = powMarkPoly M H 3 Q₁ := by
      ext n
      obtain ⟨hmem, hval⟩ := hsp d n
      have h1 := (hsp₁ 1 n).2
      rw [Units.val_one, val_one_nsmul (nsmul_of_addOrderOf_eq hQ₁)] at h1
      rw [← h1]
      show _ = (diamondAutHBar M H d • v.1).evalAt _
      rw [← (diamond_excPoly M H κ hM2 d n).2, Place.evalAt_smul (diamondAutHBar M H d) v.1 hrat hmem,
        hval, powMarkPoly_eq_of_mem M H 3 (nsmul_of_addOrderOf_eq hdQ) (mem_orb_unit M H hQ₀mem d)]
    have horb := congrArg Subtype.val hπ₁
    rw [horb]
    exact hsep hdQ hQ₁ hpoly

open scoped Classical in
include κ in
/-- **E5 at `j = 0`.** -/
theorem fibre_0_equivariant (hM2 : 2 ≤ M) :
    ∃ (β : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
      (π : PlaceOver M H 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H),
      (∃ q : ℚbar, q ^ 3 = 1 ∧ q ≠ 1 ∧
        ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', β (.some x y hxy) = .some (q * x) y h') ∧
      (∀ P, β (β (β P)) = P) ∧
      (∀ v v' : PlaceOver M H 0, (π v' = π v ∨ π v' = markingMap H β (π v) ∨
          π v' = markingMap H β (markingMap H β (π v))) → v = v') ∧
      (∀ s : XH (Eex0.baseChange ℚbar).toAffine.Point M H,
        ∃ v, π v = s ∨ π v = markingMap H β s ∨ π v = markingMap H β (markingMap H β s)) ∧
      (∀ v : PlaceOver M H 0,
        v.1.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) 0) =
          if markingMap H β (π v) = π v then 1 else 3) ∧
      (∀ (r : Gal) (T : (Eex0.baseChange ℚbar).toAffine.Point →+
          (Eex0.baseChange ℚbar).toAffine.Point),
        (∀ (x y : ℚbar) (h : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
          ∃ h', T (.some x y h) = .some (r x) (r y) h') →
        ∀ (v : PlaceOver M H 0) (hv : IsOver M H 0 (cyclotomicDiamondGalois M H κ r • v.1))
          (Q : (Eex0.baseChange ℚbar).toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
          (π ⟨_, hv⟩).1 = orb H (T Q) ∨ (π ⟨_, hv⟩).1 = orb H (β (T Q)) ∨
            (π ⟨_, hv⟩).1 = orb H (β (β (T Q)))) ∧
      ∀ (d : (ZMod M)ˣ) (v : PlaceOver M H 0)
        (hv : IsOver M H 0 (diamondAutHBar M H d • v.1))
        (Q : (Eex0.baseChange ℚbar).toAffine.Point), addOrderOf Q = M → (π v).1 = orb H Q →
        (π ⟨_, hv⟩).1 = orb H ((d : ZMod M).val • Q) ∨
          (π ⟨_, hv⟩).1 = orb H (β ((d : ZMod M).val • Q)) ∨
          (π ⟨_, hv⟩).1 = orb H (β (β ((d : ZMod M).val • Q))) := by
  obtain ⟨β, π, h⟩ := fibre_0_core M H κ hM2
  obtain ⟨hgal, hdia⟩ := equivariant_0_of M H κ hM2 β π h
  obtain ⟨hβ, hβββ, hinj, hsurj, hweight, -⟩ := h
  exact ⟨β, π, hβ, hβββ, hinj, hsurj, hweight, hgal, hdia⟩

end Paper60.Descent

#print axioms Paper60.Descent.exists_galTransport_self
#print axioms Paper60.Descent.galois_fix_excPoly
#print axioms Paper60.Descent.diamond_excPoly
#print axioms Paper60.Descent.fibre_1728_equivariant
#print axioms Paper60.Descent.fibre_0_equivariant
