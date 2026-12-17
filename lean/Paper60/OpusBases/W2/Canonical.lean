import Paper60.OpusBases.W2.Cusp
import Paper60.CompactCurve
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation

/-! # Canonical divisors from weight-two cusp forms

Let `H ≤ SL(2, ℤ)` have finite index and let `g ≠ 0` be a weight-two cusp form on `H`. This file
builds the divisor `D_g = div(g(τ) dτ)` on `X(H)` without using differentials: with
`Δ = η²⁴` and the correction `C` equal to `6/e − 6` at an orbit with stabilizer of order `e` and
`w − 6` at a cusp of width `w`,

  `6 · D_g = div(g⁶/Δ) + C`.

`canDiv_nonneg`, `degree_canDiv`, `rho_mem`: `D_g` is effective of degree `2 genus − 2`, and for
every weight-two cusp form `f` the ratio `rho g f = (f g⁵/Δ)/(g⁶/Δ)`, which is `f/g` on the
interior (`rho_apply`), lies in `L(D_g)`.

The local input: `f⁶/Δ` has order `6n/e` at an interior orbit, where `n = ord_z f` and
`e ∣ n + 1` (`W2.interior_sixth`), and order `6n − w` with `n ≥ 1` at a cusp (`W2.cusp_sixth`).
So `ord_x(f⁶/Δ) + C(x) = 6 d_f(x)` with `d_f(x) ≥ 0` (`order_sixth`), where `d_f = div(f dτ)`.
The degree is computed from the genus formula `12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + μ` and from
`∑ w = μ` (`degree_corrDiv`).
-/

namespace Paper60.OpusBases.W2

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry UpperHalfPlane
open Subgroup.CompactifiedQuotient MulAction ModularForm
open scoped MatrixGroups ModularForm Manifold

noncomputable section

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]

local notation "G" => H.map (Matrix.SpecialLinearGroup.mapGL ℝ)

local instance : CompactSpace (Analytic.Curve H) :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-! ### The functions `f⁶/Δ`, `f g⁵/Δ` and `f/g` -/

/-- `f⁶/Δ` on `X(H)`. -/
def sixth (f : CuspForm G 2) : MeromorphicFunction (Analytic.Curve H) :=
  descend _ (isWeakForm_sixth (ModularFormClass.isWeakForm (Γ := H) f))

/-- `f g⁵/Δ` on `X(H)`. -/
def mix (f g : CuspForm G 2) : MeromorphicFunction (Analytic.Curve H) :=
  descend _ (isWeakForm_mix (ModularFormClass.isWeakForm (Γ := H) f)
    (ModularFormClass.isWeakForm (Γ := H) g))

/-- **The ratio `f/g` on `X(H)`**, as `(f g⁵/Δ)/(g⁶/Δ)`. -/
def rho (g f : CuspForm G 2) : MeromorphicFunction (Analytic.Curve H) :=
  mix f g / sixth g

theorem sixth_apply (f : CuspForm G 2) (τ : ℍ) :
    sixth f (pt H τ) = ((f τ ^ 6 * (discriminant τ)⁻¹ : ℂ) : OnePoint ℂ) :=
  descend_apply _ _ τ

theorem mix_apply (f g : CuspForm G 2) (τ : ℍ) :
    mix f g (pt H τ) = ((f τ * g τ ^ 5 * (discriminant τ)⁻¹ : ℂ) : OnePoint ℂ) :=
  descend_apply _ _ τ

omit [H.FiniteIndex] in
theorem zero_apply' (x : Analytic.Curve H) :
    (0 : MeromorphicFunction (Analytic.Curve H)) x = ((0 : ℂ) : OnePoint ℂ) := by
  rw [← map_zero (algebraMap ℂ (MeromorphicFunction (Analytic.Curve H)))]
  exact congrFun (MeromorphicFunction.coe_algebraMap (0 : ℂ)) x

omit [H.FiniteIndex] in
/-- Meromorphic functions agreeing on the interior are equal. -/
theorem ext_interior {F F' : MeromorphicFunction (Analytic.Curve H)}
    (he : ∀ τ : ℍ, F (pt H τ) = F' (pt H τ)) : F = F' := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient F'.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

omit [H.FiniteIndex] in
theorem ne_zero_of_apply {F : MeromorphicFunction (Analytic.Curve H)} {τ : ℍ} {a : ℂ}
    (h : F (pt H τ) = (a : OnePoint ℂ)) (ha : a ≠ 0) : F ≠ 0 := by
  rintro rfl
  rw [zero_apply'] at h
  exact ha (OnePoint.coe_injective h).symm

theorem sixth_ne_zero {f : CuspForm G 2} (hf : f ≠ 0) : sixth f ≠ 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, f τ ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hf (by ext τ; simp [h τ])
  exact ne_zero_of_apply (sixth_apply f τ)
    (mul_ne_zero (pow_ne_zero 6 hτ) (inv_ne_zero (discriminant_ne_zero τ)))

theorem mix_pow_six (f g : CuspForm G 2) : mix f g ^ 6 = sixth f * sixth g ^ 5 := by
  apply ext_interior
  intro τ
  rw [MeromorphicFunction.pow_apply_of_eq_coe (mix_apply f g τ),
    MeromorphicFunction.mul_apply_of_eq_coe (sixth_apply f τ)
      (MeromorphicFunction.pow_apply_of_eq_coe (sixth_apply g τ) 5)]
  refine congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) ?_
  ring

theorem rho_pow_six_mul {f g : CuspForm G 2} (hg : g ≠ 0) :
    rho g f ^ 6 * sixth g = sixth f := by
  have h6 := sixth_ne_zero hg
  rw [rho, div_pow, mix_pow_six, div_mul_eq_mul_div, mul_assoc, ← pow_succ, mul_div_assoc,
    div_self (pow_ne_zero 6 h6), mul_one]

/-- **`rho g f` is `f/g` wherever `g` does not vanish.** -/
theorem rho_apply (g f : CuspForm G 2) {τ : ℍ} (hτ : g τ ≠ 0) :
    rho g f (pt H τ) = ((f τ / g τ : ℂ) : OnePoint ℂ) := by
  have hd := discriminant_ne_zero τ
  rw [rho, div_eq_mul_inv, MeromorphicFunction.mul_apply_of_eq_coe (mix_apply f g τ)
    (MeromorphicFunction.inv_apply_of_eq_coe (sixth_apply g τ)
      (mul_ne_zero (pow_ne_zero 6 hτ) (inv_ne_zero hd)))]
  refine congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) ?_
  field_simp

/-! ### The correction term -/

local notation "π" => Subgroup.compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R

/-- `6/e − 6` at an orbit with stabilizer of order `e`, `w − 6` at a cusp of width `w`. -/
def corr : Analytic.Curve H → ℤ
  | .ofQuotient q => 6 / (cardStabilizerOnOrbit q : ℤ) - 6
  | .ofCusp C => (localMultiplicity π (.ofCusp C) : ℤ) - 6

omit [H.FiniteIndex] in
theorem card_eq_one_of_not_mem {q : orbitRel.Quotient (Analytic.projectiveGroup H) ℍ}
    (hq : q ∉ (Analytic.projectiveGroup H).ellipticOrbits) : cardStabilizerOnOrbit q = 1 := by
  induction q using Quotient.inductionOn with
  | h z =>
    rw [Subgroup.quotientMk_mem_ellipticOrbits_iff, not_not, mem_freeLocus] at hq
    rw [show (Quotient.mk _ z : orbitRel.Quotient (Analytic.projectiveGroup H) ℍ) =
      Quotient.mk'' z from rfl, cardStabilizerOnOrbit_mk, hq]
    exact Nat.card_unique

theorem corr_support_finite : (Function.support (corr (H := H))).Finite := by
  have hE := H.isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits
  refine ((hE.image ofQuotient).union (Set.finite_range ofCusp)).subset ?_
  intro x hx
  cases x with
  | ofQuotient q =>
    left
    refine ⟨q, ?_, rfl⟩
    by_contra hq
    apply hx
    simp [corr, card_eq_one_of_not_mem hq]
  | ofCusp C => exact Or.inr ⟨C, rfl⟩

/-- The correction term as a divisor on `X(H)`. -/
def corrDiv : WeilDivisor (Analytic.Curve H) :=
  Finsupp.ofSupportFinite corr corr_support_finite

theorem corrDiv_apply (x : Analytic.Curve H) : corrDiv x = corr x := by
  rw [corrDiv, Finsupp.ofSupportFinite_coe]

/-! ### Local orders of `f⁶/Δ` -/

/-- **Local orders.** For a weight-two cusp form `f ≠ 0`, at every point `x` of `X(H)`,
`ord_x(f⁶/Δ) + C(x) = 6 d` for some `d ≥ 0` (namely `d = ord_x(f dτ)`). -/
theorem order_sixth {f : CuspForm G 2} (hf : f ≠ 0) (x : Analytic.Curve H) :
    ∃ d : ℕ, MeromorphicFunction.order x (sixth f) = ((((6 * d : ℕ) : ℤ) - corr x : ℤ) :
      WithTop ℤ) := by
  have hA := sixth_ne_zero hf
  have hne : MeromorphicFunction.order x (sixth f) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact hA
  cases x with
  | ofCusp C =>
    obtain ⟨n, hn1, hn⟩ := cusp_sixth f hA C
    refine ⟨n - 1, ?_⟩
    rw [show sixth f = descend _ (isWeakForm_sixth (ModularFormClass.isWeakForm (Γ := H) f))
      from rfl, hn]
    simp only [corr]
    congr 1
    omega
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h z =>
      have hcorr : corr (ofQuotient (Quotient.mk _ z) : Analytic.Curve H) =
          6 / (Nat.card (stabilizer (Analytic.projectiveGroup H) z) : ℤ) - 6 := by
        simp only [corr]
        rw [show (Quotient.mk _ z : orbitRel.Quotient (Analytic.projectiveGroup H) ℍ) =
          Quotient.mk'' z from rfl, cardStabilizerOnOrbit_mk]
      have he0 : 0 < Nat.card (stabilizer (Analytic.projectiveGroup H) z) := Nat.card_pos
      have key := order_descend_ofQuotient _
        (isWeakForm_sixth (ModularFormClass.isWeakForm (Γ := H) f)) z
      change (_ : WithTop ℤ) * MeromorphicFunction.order (pt H z) (sixth f) = _ at key
      change MeromorphicFunction.order (pt H z) (sixth f) ≠ ⊤ at hne
      change ∃ d : ℕ, MeromorphicFunction.order (pt H z) (sixth f) = _
      rw [hcorr]
      lift MeromorphicFunction.order (pt H z) (sixth f) to ℤ using hne with a ha
      generalize hN : analyticOrderAt ((f : ℍ → ℂ) ∘ ofComplex) (z : ℂ) = N
      induction N using ENat.recTopCoe with
      | top =>
        exfalso
        have hz : _root_.meromorphicOrderAt (((f : ℍ → ℂ) ^ 6 * discriminant⁻¹) ∘ ofComplex)
            (z : ℂ) = ⊤ := by
          rw [meromorphicOrderAt_eq_top_iff]
          filter_upwards [nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp hN)] with t ht
          simp only [Function.comp_apply, Pi.zero_apply] at ht ⊢
          simp [ht]
        rw [hz] at key
        exact WithTop.coe_ne_top (by exact_mod_cast key :
          (((Nat.card (stabilizer (Analytic.projectiveGroup H) z) : ℤ) * a : ℤ) :
            WithTop ℤ) = ⊤)
      | coe n =>
        obtain ⟨h1, ⟨t, ht⟩⟩ := interior_sixth f z hN
        change (_ : WithTop ℤ) * MeromorphicFunction.order (pt H z) (sixth f) = _ at h1
        rw [← ha] at h1
        set e := Nat.card (stabilizer (Analytic.projectiveGroup H) z)
        have h1' : (e : ℤ) * a = 6 * n := by exact_mod_cast h1
        have ht' : (n : ℤ) + 1 = e * t := by exact_mod_cast ht
        have hu : (6 : ℤ) = e * (6 * t - a) := by linear_combination 6 * ht' + h1'
        have hdiv : (6 : ℤ) / e = 6 * t - a := by
          calc (6 : ℤ) / e = (e * (6 * t - a)) / e := by rw [← hu]
            _ = 6 * t - a := Int.mul_ediv_cancel_left _ (by exact_mod_cast he0.ne')
        have ht1 : 1 ≤ t := by
          rcases t with _ | t
          · simp at ht
          · omega
        refine ⟨t - 1, ?_⟩
        rw [hdiv]
        congr 1
        omega

/-! ### The divisor `D_g` -/

/-- The correction divisor, on the places of the function field. -/
def corrP : Divisor ℂ (MeromorphicFunction (Analytic.Curve H)) :=
  Finsupp.equivMapDomain MeromorphicFunction.placeEquiv corrDiv

theorem corrP_coeff (x : Analytic.Curve H) :
    WeilDivisor.coeff (corrP (H := H)) (MeromorphicFunction.place x) = corr x := by
  rw [WeilDivisor.coeff, corrP, Finsupp.equivMapDomain_apply,
    MeromorphicFunction.placeEquiv_symm_place, corrDiv_apply]

/-- `div(g⁶/Δ) + C`, which is six times the divisor of `g dτ`. -/
def sixDiv (g : CuspForm G 2) (hg : g ≠ 0) : Divisor ℂ (MeromorphicFunction (Analytic.Curve H)) :=
  Divisor.principal MeromorphicFunction.isFunctionField (Units.mk0 (sixth g) (sixth_ne_zero hg)) +
    corrP

/-- **The divisor `D_g` of `g(τ) dτ`.** -/
def canDiv (g : CuspForm G 2) (hg : g ≠ 0) : Divisor ℂ (MeromorphicFunction (Analytic.Curve H)) :=
  (sixDiv g hg).mapRange (· / 6) (by simp)

theorem sixDiv_coeff {g : CuspForm G 2} (hg : g ≠ 0) (x : Analytic.Curve H) {d : ℕ}
    (hd : MeromorphicFunction.order x (sixth g) = ((((6 * d : ℕ) : ℤ) - corr x : ℤ) :
      WithTop ℤ)) :
    WeilDivisor.coeff (sixDiv g hg) (MeromorphicFunction.place x) = 6 * d := by
  have hord := MeromorphicFunction.coe_ord_place x (sixth_ne_zero hg)
  rw [hd] at hord
  have hord' : (MeromorphicFunction.place x).ord (sixth g) = ((6 * d : ℕ) : ℤ) - corr x :=
    WithTop.coe_injective hord
  rw [sixDiv, WeilDivisor.coeff_add, Divisor.coeff_principal, corrP_coeff, Units.val_mk0, hord']
  push_cast
  ring

theorem canDiv_coeff {g : CuspForm G 2} (hg : g ≠ 0) (x : Analytic.Curve H) {d : ℕ}
    (hd : MeromorphicFunction.order x (sixth g) = ((((6 * d : ℕ) : ℤ) - corr x : ℤ) :
      WithTop ℤ)) :
    WeilDivisor.coeff (canDiv g hg) (MeromorphicFunction.place x) = d := by
  have h := sixDiv_coeff hg x hd
  rw [WeilDivisor.coeff] at h ⊢
  rw [canDiv, Finsupp.mapRange_apply, h]
  omega

theorem six_smul_canDiv {g : CuspForm G 2} (hg : g ≠ 0) : 6 • canDiv g hg = sixDiv g hg := by
  ext P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  rw [MeromorphicFunction.placeEquiv_apply]
  obtain ⟨d, hd⟩ := order_sixth hg x
  have h1 := canDiv_coeff hg x hd
  have h2 := sixDiv_coeff hg x hd
  rw [WeilDivisor.coeff] at h1 h2
  rw [WeilDivisor.coeff, WeilDivisor.coeff, Finsupp.smul_apply, h1, h2, nsmul_eq_mul]
  norm_num

/-- **`D_g` is effective.** -/
theorem canDiv_nonneg {g : CuspForm G 2} (hg : g ≠ 0) : 0 ≤ canDiv g hg := by
  rw [WeilDivisor.nonneg_iff]
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  rw [MeromorphicFunction.placeEquiv_apply]
  obtain ⟨d, hd⟩ := order_sixth hg x
  rw [canDiv_coeff hg x hd]
  positivity

/-! ### The degree of `D_g` -/

theorem degree_corrP :
    Divisor.degree (corrP (H := H)) = WeilDivisor.degree (corrDiv (H := H)) := by
  classical
  rw [Divisor.degree_apply, corrP, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (by simp) (by intros; ring), WeilDivisor.degree_apply]
  simp only [MeromorphicFunction.placeEquiv_apply, MeromorphicFunction.degree_place,
    Nat.cast_one, mul_one, Finsupp.sum]

/-- **The degree of the correction divisor** is `12 g − 12`, by the genus formula. -/
theorem degree_corrDiv :
    WeilDivisor.degree (corrDiv (H := H)) = 12 * (Analytic.genus H : ℤ) - 12 := by
  classical
  have hgen := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  have hwid := H.finsum_localMultiplicity_compactifiedQuotientMap_map_sl2zToPSL2R_ofCusp
  have : Fintype (Analytic.projectiveGroup H).CuspOrbit := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hwid
  set E := (H.isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits).toFinset with hE
  have hmemE (q : orbitRel.Quotient (Analytic.projectiveGroup H) ℍ) :
      q ∈ E ↔ cardStabilizerOnOrbit q = 2 ∨ cardStabilizerOnOrbit q = 3 := by
    rw [hE, Set.Finite.mem_toFinset]
    exact H.mem_ellipticOrbits_map_sl2zToPSL2R_iff q
  let S : Finset (Analytic.Curve H) := E.image ofQuotient ∪ Finset.univ.image ofCusp
  have hsupp : corrDiv.support ⊆ S := by
    intro x hx
    rw [Finsupp.mem_support_iff, corrDiv_apply] at hx
    cases x with
    | ofQuotient q =>
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨q, ?_, rfl⟩
      rw [hE, Set.Finite.mem_toFinset]
      by_contra hq
      exact hx (by simp [corr, card_eq_one_of_not_mem hq])
    | ofCusp C => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩)
  have hdisj : Disjoint (E.image ofQuotient) (Finset.univ.image ofCusp) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨C, -, hC⟩ := Finset.mem_image.mp hx2
    cases hC
  rw [WeilDivisor.degree_apply, Finset.sum_subset hsupp (fun x _ hx ↦ by
      rwa [Finsupp.notMem_support_iff] at hx),
    Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ ofQuotient.inj h),
    Finset.sum_image (fun a _ b _ h ↦ ofCusp.inj h)]
  simp only [corrDiv_apply, corr]
  -- the elliptic orbits
  rw [← Finset.sum_filter_add_sum_filter_not E (fun q ↦ cardStabilizerOnOrbit q = 2)]
  have h2 : ∑ q ∈ E.filter (fun q ↦ cardStabilizerOnOrbit q = 2),
      (6 / (cardStabilizerOnOrbit q : ℤ) - 6) =
        ∑ q ∈ E.filter (fun q ↦ cardStabilizerOnOrbit q = 2), (-3 : ℤ) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2]
    norm_num
  have h3 : ∑ q ∈ E.filter (fun q ↦ ¬ cardStabilizerOnOrbit q = 2),
      (6 / (cardStabilizerOnOrbit q : ℤ) - 6) =
        ∑ q ∈ E.filter (fun q ↦ ¬ cardStabilizerOnOrbit q = 2), (-4 : ℤ) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hqE, hq2⟩ := Finset.mem_filter.mp hq
    rw [((hmemE q).mp hqE).resolve_left hq2]
    norm_num
  have hν2 : Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = (E.filter (fun q ↦ cardStabilizerOnOrbit q = 2)).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨(hmemE q).mpr (Or.inl h), h⟩, fun h ↦ h.2⟩)
  have hν3 : Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} =
        (E.filter (fun q ↦ ¬ cardStabilizerOnOrbit q = 2)).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨(hmemE q).mpr (Or.inr h), by omega⟩,
        fun h ↦ ((hmemE q).mp h.1).resolve_left h.2⟩)
  rw [h2, h3, Finset.sum_const, Finset.sum_const, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ]
  have hcusp : (∑ C : (Analytic.projectiveGroup H).CuspOrbit,
      (localMultiplicity (Subgroup.compactifiedQuotientMap
        H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) (ofCusp C) : ℤ)) = H.withCenter.index := by
    exact_mod_cast hwid
  rw [hcusp]
  rw [hν2, hν3, Nat.card_eq_fintype_card] at hgen
  have hg : Analytic.genus H = genus (H.map sl2zToPSL2R).CompactifiedQuotient := rfl
  rw [hg]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  have hgen' := congrArg (Nat.cast : ℕ → ℤ) hgen
  push_cast at hgen'
  linarith

/-- **`D_g` has degree `2 genus − 2`.** -/
theorem degree_canDiv {g : CuspForm G 2} (hg : g ≠ 0) :
    Divisor.degree (canDiv g hg) = 2 * (Analytic.genus H : ℤ) - 2 := by
  have h := congrArg Divisor.degree (six_smul_canDiv hg)
  rw [map_nsmul, sixDiv, map_add, Divisor.degree_principal, zero_add, degree_corrP,
    degree_corrDiv, nsmul_eq_mul] at h
  push_cast at h
  linarith

/-! ### `f/g` lies in `L(D_g)` -/

theorem mix_zero_left (g : CuspForm G 2) : mix 0 g = 0 := by
  apply ext_interior
  intro τ
  rw [mix_apply, zero_apply']
  simp

theorem rho_zero (g : CuspForm G 2) : rho g 0 = 0 := by
  rw [rho, mix_zero_left, zero_div]

/-- **`rho g f ∈ L(D_g)`.** -/
theorem rho_mem {g : CuspForm G 2} (hg : g ≠ 0) (f : CuspForm G 2) :
    rho g f ∈ riemannRochSpace (canDiv g hg) := by
  by_cases hf : f = 0
  · rw [hf, rho_zero]
    exact Submodule.zero_mem _
  have hr : rho g f ≠ 0 := by
    intro h
    have := rho_pow_six_mul (f := f) hg
    rw [h, zero_pow (by norm_num), zero_mul] at this
    exact sixth_ne_zero hf this.symm
  apply (mem_riemannRochSpace_iff_neg_le_ord hr).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  rw [MeromorphicFunction.placeEquiv_apply]
  obtain ⟨df, hdf⟩ := order_sixth hf x
  obtain ⟨dg, hdg⟩ := order_sixth hg x
  rw [canDiv_coeff hg x hdg]
  have hrel := congrArg (MeromorphicFunction.order x) (rho_pow_six_mul (f := f) hg)
  rw [AddValuation.map_mul, AddValuation.map_pow, hdf, hdg] at hrel
  rw [← WithTop.coe_le_coe, MeromorphicFunction.coe_ord_place x hr]
  have hne : MeromorphicFunction.order x (rho g f) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact hr
  lift MeromorphicFunction.order x (rho g f) to ℤ using hne with r hr'
  have hrel' : (6 • r + (((6 * dg : ℕ) : ℤ) - corr x) : ℤ) = ((6 * df : ℕ) : ℤ) - corr x := by
    apply WithTop.coe_injective
    rw [WithTop.coe_add, WithTop.coe_nsmul]
    exact hrel
  rw [nsmul_eq_mul] at hrel'
  push_cast at hrel'
  exact WithTop.coe_le_coe.mpr (by omega)

end

end Paper60.OpusBases.W2
