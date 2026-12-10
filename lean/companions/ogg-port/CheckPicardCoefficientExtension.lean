import CheckHeckeCoefficientExtension
import Theorems.Thm_AlgebraicCurve_Pic0_exists_injective_conorm_of_constantFieldExtension_of_isAlgClosed
import Theorems.Thm_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental
import Theorems.Thm_AlgebraicCurve_Place_exists_toValuationSubring_eq_comap_ringHom

set_option autoImplicit false

/-! Conorm on the arithmetic and complex Picard groups of the native Fourier fields. -/

namespace Paper60.OggHecke

open AlgebraicCurve ModularCurve
open scoped MatrixGroups

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (ι : ℚbar →ₐ[ℚ] ℂ)
variable (K : IntermediateField ℚ (LaurentSeries ℚ))

local notation "Fa" => laurentBaseChange ℚbar K
local notation "Fc" => laurentBaseChange ℂ K

/-- The extension of the native Fourier field induced by the chosen complex embedding. -/
abbrev complexFourierAlgebra : Algebra Fa Fc :=
  (complexFourierEmbedding ι K).toAlgebra

/-- Adjoining the complex constants to the arithmetic Fourier field generates the entire complex
Fourier field over the same rational field. -/
theorem adjoin_range_complexFourierEmbedding :
    IntermediateField.adjoin ℂ (Set.range (complexFourierEmbedding ι K)) = ⊤ := by
  let E := IntermediateField.adjoin ℂ (Set.range (complexFourierEmbedding ι K))
  change E = ⊤
  apply IntermediateField.map_injective (IntermediateField.val Fc)
  rw [IntermediateField.map_top, IntermediateField.fieldRange_val]
  apply le_antisymm
  · rintro _ ⟨z, _, rfl⟩
    exact z.2
  · change IntermediateField.adjoin ℂ (⇑(coeffEmb ℂ) '' (K : Set (LaurentSeries ℚ))) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨q, hq, rfl⟩
    let x : Fa := ⟨coeffEmb ℚbar q, coeffEmb_mem_laurentBaseChange ℚbar hq⟩
    refine ⟨complexFourierEmbedding ι K x,
      IntermediateField.subset_adjoin ℂ _ ⟨x, rfl⟩, ?_⟩
    change coeffMap ι.toRingHom (coeffEmb ℚbar q) = coeffEmb ℂ q
    have hι : ι.toRingHom.comp (algebraMap ℚ ℚbar) = algebraMap ℚ ℂ := RingHom.ext ι.commutes
    rw [coeffEmb, coeffMap_coeffMap, hι]
    rfl

private theorem complexFourierEmbedding_constants (c : ℚbar) :
    complexFourierEmbedding ι K (algebraMap ℚbar Fa c) = algebraMap ℂ Fc (ι c) := by
  apply Subtype.ext
  change coeffMap ι.toRingHom (algebraMap ℚbar (LaurentSeries ℚbar) c) =
    algebraMap ℂ (LaurentSeries ℂ) (ι c)
  rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]
  rfl

/-- The arithmetic-to-complex conorm is injective and agrees with extension of each divisor
supported on arithmetic places. -/
theorem exists_injective_picardComplexFourierConorm
    (hfg : ∃ x : Fa, Transcendental ℚbar x ∧
      FiniteDimensional (IntermediateField.adjoin ℚbar ({x} : Set Fa)) Fa)
    (hfgc : ∃ x : Fc, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set Fc)) Fc) :
    ∃ c : Pic0 ℚbar Fa →+ Pic0 ℂ Fc, Function.Injective c ∧
      ∀ (D : Divisor.degZero (K := ℚbar) (F := Fa)) (Dc : Divisor.degZero (K := ℂ) (F := Fc)),
        (∀ (v' : Place ℂ Fc) (v : Place ℚbar Fa),
          v'.toValuationSubring.comap (complexFourierEmbedding ι K) = v.toValuationSubring →
            (Dc : Divisor ℂ Fc) v' = (D : Divisor ℚbar Fa) v) →
        (∀ v' : Place ℂ Fc,
          (∀ v : Place ℚbar Fa,
            v'.toValuationSubring.comap (complexFourierEmbedding ι K) ≠ v.toValuationSubring) →
          (Dc : Divisor ℂ Fc) v' = 0) →
        c (Pic0.mk D) = Pic0.mk Dc := by
  let : Algebra ℚbar ℂ := ι.toRingHom.toAlgebra
  let : Algebra ℚbar Fc := ((algebraMap ℂ Fc).comp ι.toRingHom).toAlgebra
  let : Algebra Fa Fc := complexFourierAlgebra ι K
  have : IsScalarTower ℚbar ℂ Fc := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℚbar Fa Fc := IsScalarTower.of_algebraMap_eq fun x ↦
    (complexFourierEmbedding_constants ι K x).symm
  have : IsCurveOver ℚbar Fa := by
    obtain ⟨x, hx, hfin⟩ := hfg
    exact isCurveOver_of_isAlgClosed_of_transcendental x hx
  have : IsCurveOver ℂ Fc := by
    obtain ⟨x, hx, hfin⟩ := hfgc
    exact isCurveOver_of_isAlgClosed_of_transcendental x hx
  exact Pic0.exists_injective_conorm_of_constantFieldExtension_of_isAlgClosed
    ℚbar Fa ℂ Fc hfg hfgc (adjoin_range_complexFourierEmbedding ι K)

include ι in
/-- The arithmetic-to-complex conorm on the Jacobian of the native intermediate Fourier field. -/
theorem exists_injective_picardXHComplexConorm (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    ∃ c : Pic0 ℚbar (xHFunctionFieldBar M H) →+
        Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H)), Function.Injective c := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  have hfg := JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℚbar
    (CohCarrier.GammaH M H) (translation_mem_GammaH M H)
  have hfgc := JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
    (CohCarrier.GammaH M H) (translation_mem_GammaH M H)
  obtain ⟨c, hc, _⟩ := exists_injective_picardComplexFourierConorm ι (xHFunctionField M H) hfg hfgc
  exact ⟨c, hc⟩

/-- Each arithmetic place has a unique complex lift, preserving normalized orders of Fourier-field
functions from the arithmetic field. -/
theorem exists_complexFourierPlaceLift
    (hfg : ∃ x : Fa, Transcendental ℚbar x ∧
      FiniteDimensional (IntermediateField.adjoin ℚbar ({x} : Set Fa)) Fa)
    (hfgc : ∃ x : Fc, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set Fc)) Fc)
    (v : Place ℚbar Fa) :
    ∃ vc : Place ℂ Fc,
      vc.toValuationSubring.comap (complexFourierEmbedding ι K) = v.toValuationSubring ∧
      (∀ f : Fa, vc.ord (complexFourierEmbedding ι K f) = v.ord f) ∧
      ∀ wc : Place ℂ Fc,
        wc.toValuationSubring.comap (complexFourierEmbedding ι K) = v.toValuationSubring → wc = vc := by
  let : Algebra ℚbar ℂ := ι.toRingHom.toAlgebra
  let : Algebra ℚbar Fc := ((algebraMap ℂ Fc).comp ι.toRingHom).toAlgebra
  let : Algebra Fa Fc := complexFourierAlgebra ι K
  have : IsScalarTower ℚbar ℂ Fc := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℚbar Fa Fc := IsScalarTower.of_algebraMap_eq fun x ↦
    (complexFourierEmbedding_constants ι K x).symm
  have : IsCurveOver ℚbar Fa := by
    obtain ⟨x, hx, hfin⟩ := hfg
    exact isCurveOver_of_isAlgClosed_of_transcendental x hx
  exact Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
    ℚbar Fa ℂ Fc hfg hfgc (adjoin_range_complexFourierEmbedding ι K) v

section FiniteSquare

variable {Kt : IntermediateField ℚ (LaurentSeries ℚ)}
local notation "Ta" => laurentBaseChange ℚbar Kt
local notation "Tc" => laurentBaseChange ℂ Kt
/-- Along a commuting Fourier-field square, restriction of a lifted complex place agrees with
extension of the restriction of the arithmetic place. -/
theorem complexFourier_restrictAlong_comap
    {a : Fa →ₐ[ℚbar] Ta} {ac : Fc →ₐ[ℂ] Tc}
    (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hcomm : ∀ f : Fa, complexFourierEmbedding ι Kt (a f) = ac (complexFourierEmbedding ι K f))
    {v : Place ℚbar Ta} {vc : Place ℂ Tc}
    (hv : vc.toValuationSubring.comap (complexFourierEmbedding ι Kt) = v.toValuationSubring) :
    (vc.restrictAlong ac hac).toValuationSubring.comap (complexFourierEmbedding ι K) =
      (v.restrictAlong a ha).toValuationSubring := by
  ext f
  show ac (complexFourierEmbedding ι K f) ∈ vc.toValuationSubring ↔ a f ∈ v.toValuationSubring
  rw [← hcomm]
  exact SetLike.ext_iff.mp hv (a f)

/-- The arithmetic and complex ramification indices in a commuting Fourier-field square agree
when both the top place and its restriction preserve normalized orders. -/
theorem complexFourier_ramificationIndexAlong_eq
    {a : Fa →ₐ[ℚbar] Ta} {ac : Fc →ₐ[ℂ] Tc}
    (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hcomm : ∀ f : Fa, complexFourierEmbedding ι Kt (a f) = ac (complexFourierEmbedding ι K f))
    {v : Place ℚbar Ta} {vc : Place ℂ Tc}
    (hv : ∀ f : Ta, vc.ord (complexFourierEmbedding ι Kt f) = v.ord f)
    (hvrestrict : ∀ f : Fa, (vc.restrictAlong ac hac).ord (complexFourierEmbedding ι K f) =
      (v.restrictAlong a ha).ord f) :
    vc.ramificationIndexAlong ac = v.ramificationIndexAlong a := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible
    (v.restrictAlong a ha).toValuationSubring
  have h := vc.ord_restrictAlong ac hac (complexFourierEmbedding ι K (π : Fa))
  rw [← hcomm, hv, v.ord_restrictAlong a ha, hvrestrict,
    (v.restrictAlong a ha).ord_coe_irreducible hπ, mul_one, mul_one] at h
  exact_mod_cast h.symm

end FiniteSquare

/-- The arithmetic and complex extensions of a rational Fourier field are function fields. -/
abbrev FourierFieldGenerators (K₀ : IntermediateField ℚ (LaurentSeries ℚ)) : Prop :=
  (∃ x : laurentBaseChange ℚbar K₀, Transcendental ℚbar x ∧
    FiniteDimensional (IntermediateField.adjoin ℚbar ({x} : Set (laurentBaseChange ℚbar K₀)))
      (laurentBaseChange ℚbar K₀)) ∧
  (∃ x : laurentBaseChange ℂ K₀, Transcendental ℂ x ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set (laurentBaseChange ℂ K₀)))
      (laurentBaseChange ℂ K₀))

/-- The complex place above an arithmetic place. -/
def complexFourierPlaceLift (hK : FourierFieldGenerators K) (v : Place ℚbar Fa) : Place ℂ Fc :=
  (exists_complexFourierPlaceLift ι K hK.1 hK.2 v).choose

theorem complexFourierPlaceLift_comap (hK : FourierFieldGenerators K) (v : Place ℚbar Fa) :
    (complexFourierPlaceLift ι K hK v).toValuationSubring.comap (complexFourierEmbedding ι K) =
      v.toValuationSubring :=
  (exists_complexFourierPlaceLift ι K hK.1 hK.2 v).choose_spec.1

private theorem complexFourierPlaceLift_ord (hK : FourierFieldGenerators K) (v : Place ℚbar Fa) (x : Fa) :
    (complexFourierPlaceLift ι K hK v).ord (complexFourierEmbedding ι K x) = v.ord x :=
  (exists_complexFourierPlaceLift ι K hK.1 hK.2 v).choose_spec.2.1 x

theorem eq_complexFourierPlaceLift (hK : FourierFieldGenerators K)
    {v : Place ℚbar Fa} {vc : Place ℂ Fc}
    (h : vc.toValuationSubring.comap (complexFourierEmbedding ι K) = v.toValuationSubring) :
    vc = complexFourierPlaceLift ι K hK v :=
  (exists_complexFourierPlaceLift ι K hK.1 hK.2 v).choose_spec.2.2 vc h

private theorem complexFourierPlaceLift_injective (hK : FourierFieldGenerators K) :
    Function.Injective (complexFourierPlaceLift ι K hK) := by
  intro v w h
  apply Place.ext
  rw [← complexFourierPlaceLift_comap ι K hK v, ← complexFourierPlaceLift_comap ι K hK w, h]

/-- The divisor conorm is extension of each arithmetic place with multiplicity one. -/
def complexFourierDivisorConorm (hK : FourierFieldGenerators K) : Divisor ℚbar Fa →+ Divisor ℂ Fc :=
  Finsupp.mapDomain.addMonoidHom (complexFourierPlaceLift ι K hK)

private theorem complexFourierDivisorConorm_single (hK : FourierFieldGenerators K)
    (v : Place ℚbar Fa) (n : ℤ) :
    complexFourierDivisorConorm ι K hK (Finsupp.single v n) =
      Finsupp.single (complexFourierPlaceLift ι K hK v) n :=
  Finsupp.mapDomain_single

private theorem complexFourier_isCurveOver (L : Type) [Field L] [IsAlgClosed L] [Algebra ℚ L]
    (h : ∃ x : laurentBaseChange L K, Transcendental L x ∧ FiniteDimensional
      (IntermediateField.adjoin L ({x} : Set (laurentBaseChange L K))) (laurentBaseChange L K)) :
    IsCurveOver L (laurentBaseChange L K) := by
  obtain ⟨x, hx, hfin⟩ := h
  exact isCurveOver_of_isAlgClosed_of_transcendental x hx

private theorem complexFourierDivisorConorm_degree (hK : FourierFieldGenerators K) (D : Divisor ℚbar Fa) :
    Divisor.degree (complexFourierDivisorConorm ι K hK D) = Divisor.degree D := by
  have := complexFourier_isCurveOver K ℚbar hK.1
  have := complexFourier_isCurveOver K ℂ hK.2
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single v n =>
    simp [complexFourierDivisorConorm_single, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]

/-- The arithmetic-to-complex divisor conorm on degree-zero representatives. -/
def complexFourierDegZeroConorm (hK : FourierFieldGenerators K)
    (D : Divisor.degZero (K := ℚbar) (F := Fa)) : Divisor.degZero (K := ℂ) (F := Fc) :=
  ⟨complexFourierDivisorConorm ι K hK D,
    Divisor.mem_degZero.mpr ((complexFourierDivisorConorm_degree ι K hK D).trans
      (Divisor.mem_degZero.mp D.2))⟩

/-- The injective conorm on Picard groups, induced by the actual Fourier coefficient embedding. -/
def complexFourierPicardConorm (hK : FourierFieldGenerators K) : Pic0 ℚbar Fa →+ Pic0 ℂ Fc :=
  (exists_injective_picardComplexFourierConorm ι K hK.1 hK.2).choose

theorem complexFourierPicardConorm_injective (hK : FourierFieldGenerators K) :
    Function.Injective (complexFourierPicardConorm ι K hK) :=
  (exists_injective_picardComplexFourierConorm ι K hK.1 hK.2).choose_spec.1

theorem complexFourierPicardConorm_mk (hK : FourierFieldGenerators K)
    (D : Divisor.degZero (K := ℚbar) (F := Fa)) :
    complexFourierPicardConorm ι K hK (Pic0.mk D) = Pic0.mk (complexFourierDegZeroConorm ι K hK D) := by
  apply (exists_injective_picardComplexFourierConorm ι K hK.1 hK.2).choose_spec.2
  · intro vc v h
    rw [eq_complexFourierPlaceLift ι K hK h]
    exact Finsupp.mapDomain_apply_of_injective (complexFourierPlaceLift_injective ι K hK) (D : Divisor ℚbar Fa) v
  · intro vc hoff
    exact Finsupp.mapDomain_of_notMem_range (f := complexFourierPlaceLift ι K hK)
      (D : Divisor ℚbar Fa) vc (by
      rintro ⟨v, rfl⟩
      exact hoff v (complexFourierPlaceLift_comap ι K hK v))

private theorem exists_complexFourierPlaceLift_of_notMem (hK : FourierFieldGenerators K)
    (vc : Place ℂ Fc) (h : ∃ x : Fa, complexFourierEmbedding ι K x ∉ vc.toValuationSubring) :
    ∃ v, vc = complexFourierPlaceLift ι K hK v := by
  obtain ⟨x, _, hfinite⟩ := hK.1
  obtain ⟨v, hv⟩ := Place.exists_toValuationSubring_eq_comap_ringHom x
    (complexFourierEmbedding ι K) vc.toValuationSubring
    (fun c ↦ by rw [complexFourierEmbedding_constants]; exact vc.algebraMap_mem' _) h
  exact ⟨v, eq_complexFourierPlaceLift ι K hK hv.symm⟩

private theorem inertiaDegAlong_eq_one_of_isCurveOver {L E G : Type}
    [Field L] [IsAlgClosed L] [Field E] [Field G] [Algebra L E] [Algebra L G]
    [IsCurveOver L E] [IsCurveOver L G]
    (a : E →ₐ[L] G) (ha : a.toRingHom.IsIntegral) (v : Place L G) :
    v.inertiaDegAlong a ha = 1 := by
  let := algebraAlong a
  have := isScalarTower_along a
  have := isIntegral_along a ha
  have h := Place.deg_restrict_mul_inertiaDeg (F := E) v
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, one_mul] at h
  exact h

section ConormSquare

variable {Kt : IntermediateField ℚ (LaurentSeries ℚ)}
local notation "Ta" => laurentBaseChange ℚbar Kt
local notation "Tc" => laurentBaseChange ℂ Kt

private theorem restrictAlong_complexFourierPlaceLift
    (hK : FourierFieldGenerators K) (hKt : FourierFieldGenerators Kt)
    {a : Fa →ₐ[ℚbar] Ta} {ac : Fc →ₐ[ℂ] Tc}
    (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hcomm : ∀ f : Fa, complexFourierEmbedding ι Kt (a f) = ac (complexFourierEmbedding ι K f))
    (v : Place ℚbar Ta) :
    (complexFourierPlaceLift ι Kt hKt v).restrictAlong ac hac =
      complexFourierPlaceLift ι K hK (v.restrictAlong a ha) :=
  eq_complexFourierPlaceLift ι K hK (complexFourier_restrictAlong_comap ι K ha hac hcomm
    (complexFourierPlaceLift_comap ι Kt hKt v))

private theorem ramificationIndexAlong_complexFourierPlaceLift
    (hK : FourierFieldGenerators K) (hKt : FourierFieldGenerators Kt)
    {a : Fa →ₐ[ℚbar] Ta} {ac : Fc →ₐ[ℂ] Tc}
    (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hcomm : ∀ f : Fa, complexFourierEmbedding ι Kt (a f) = ac (complexFourierEmbedding ι K f))
    (v : Place ℚbar Ta) :
    (complexFourierPlaceLift ι Kt hKt v).ramificationIndexAlong ac = v.ramificationIndexAlong a := by
  apply complexFourier_ramificationIndexAlong_eq ι K ha hac hcomm
    (complexFourierPlaceLift_ord ι Kt hKt v)
  rw [restrictAlong_complexFourierPlaceLift ι K hK hKt ha hac hcomm]
  exact complexFourierPlaceLift_ord ι K hK (v.restrictAlong a ha)

private theorem fiberAlong_complexFourierPlaceLift
    (hK : FourierFieldGenerators K) (hKt : FourierFieldGenerators Kt)
    {a : Fa →ₐ[ℚbar] Ta} {ac : Fc →ₐ[ℂ] Tc}
    (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hcomm : ∀ f : Fa, complexFourierEmbedding ι Kt (a f) = ac (complexFourierEmbedding ι K f))
    [HasPrincipalDivisors ℚbar Ta] [HasPrincipalDivisors ℂ Tc]
    (v : Place ℚbar Fa) :
    Place.fiberAlong ac hac (complexFourierPlaceLift ι K hK v) =
      (Place.fiberAlong a ha v).map ⟨complexFourierPlaceLift ι Kt hKt,
        complexFourierPlaceLift_injective ι Kt hKt⟩ := by
  classical
  ext vc
  rw [Place.mem_fiberAlong, Finset.mem_map]
  constructor
  · intro hc
    have hn : ∃ f : Fa, f ∉ v.toValuationSubring := by
      by_contra! h
      exact v.ne_top' (eq_top_iff.mpr fun _ _ ↦ h _)
    obtain ⟨f, hf⟩ := hn
    have hnot : complexFourierEmbedding ι Kt (a f) ∉ vc.toValuationSubring := by
      rw [hcomm]
      change complexFourierEmbedding ι K f ∉ (vc.restrictAlong ac hac).toValuationSubring
      rw [hc]
      exact fun h ↦ hf ((SetLike.ext_iff.mp (complexFourierPlaceLift_comap ι K hK v) f).mp h)
    obtain ⟨w, rfl⟩ := exists_complexFourierPlaceLift_of_notMem ι Kt hKt vc ⟨a f, hnot⟩
    refine ⟨w, Place.mem_fiberAlong.mpr (complexFourierPlaceLift_injective ι K hK ?_), rfl⟩
    rwa [← restrictAlong_complexFourierPlaceLift ι K hK hKt ha hac hcomm]
  · rintro ⟨w, hw, rfl⟩
    rw [Place.mem_fiberAlong] at hw
    rw [Function.Embedding.coeFn_mk, restrictAlong_complexFourierPlaceLift ι K hK hKt ha hac hcomm, hw]

/-- Extending Fourier coefficients commutes with the pullback and pushforward of a finite
correspondence on the native divisor groups. The maps are specified in pullback, pushforward order. -/
theorem complexFourierDivisorConorm_correspondence
    (hK : FourierFieldGenerators K) (hKt : FourierFieldGenerators Kt)
    {a b : Fa →ₐ[ℚbar] Ta} {ac bc : Fc →ₐ[ℂ] Tc}
    (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hb : b.toRingHom.IsIntegral) (hbc : bc.toRingHom.IsIntegral)
    (hcommA : ∀ f : Fa, complexFourierEmbedding ι Kt (a f) = ac (complexFourierEmbedding ι K f))
    (hcommB : ∀ f : Fa, complexFourierEmbedding ι Kt (b f) = bc (complexFourierEmbedding ι K f))
    [HasPrincipalDivisors ℚbar Ta] [HasPrincipalDivisors ℂ Tc]
    (D : Divisor ℚbar Fa) :
    complexFourierDivisorConorm ι K hK (Divisor.correspondence a b ha hb D) =
      Divisor.correspondence ac bc hac hbc (complexFourierDivisorConorm ι K hK D) := by
  have := complexFourier_isCurveOver K ℚbar hK.1
  have := complexFourier_isCurveOver K ℂ hK.2
  have := complexFourier_isCurveOver Kt ℚbar hKt.1
  have := complexFourier_isCurveOver Kt ℂ hKt.2
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single v n =>
    simp only [Divisor.correspondence_apply, complexFourierDivisorConorm_single,
      Divisor.pullbackAlong_single, map_sum, Divisor.pushforwardAlong_single,
      fiberAlong_complexFourierPlaceLift ι K hK hKt ha hac hcommA,
      Finset.sum_map, Function.Embedding.coeFn_mk,
      ramificationIndexAlong_complexFourierPlaceLift ι K hK hKt ha hac hcommA,
      restrictAlong_complexFourierPlaceLift ι K hK hKt hb hbc hcommB,
      inertiaDegAlong_eq_one_of_isCurveOver, Nat.cast_one, mul_one]

/-- The arithmetic-to-complex Picard injection commutes with the finite correspondence. -/
theorem complexFourierPicardConorm_correspondence
    (hK : FourierFieldGenerators K) (hKt : FourierFieldGenerators Kt)
    {a b : Fa →ₐ[ℚbar] Ta} {ac bc : Fc →ₐ[ℂ] Tc}
    (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hb : b.toRingHom.IsIntegral) (hbc : bc.toRingHom.IsIntegral)
    (hcommA : ∀ f : Fa, complexFourierEmbedding ι Kt (a f) = ac (complexFourierEmbedding ι K f))
    (hcommB : ∀ f : Fa, complexFourierEmbedding ι Kt (b f) = bc (complexFourierEmbedding ι K f))
    [HasPrincipalDivisors ℚbar Ta] [HasPrincipalDivisors ℂ Tc]
    (hFI : FundamentalIdentityAlong ℚbar a ha) (hFIc : FundamentalIdentityAlong ℂ ac hac)
    (hfin : FiniteAlong ℚbar b) (hfinc : FiniteAlong ℂ bc)
    (hN : NormFormulaAlong ℚbar b hfin) (hNc : NormFormulaAlong ℂ bc hfinc)
    (x : Pic0 ℚbar Fa) :
    complexFourierPicardConorm ι K hK (Pic0.correspondence a b ha hb hFI hfin hN x) =
      Pic0.correspondence ac bc hac hbc hFIc hfinc hNc (complexFourierPicardConorm ι K hK x) := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [Pic0.correspondence_mk, complexFourierPicardConorm_mk,
    complexFourierPicardConorm_mk, Pic0.correspondence_mk]
  refine congrArg Pic0.mk (Subtype.ext ?_)
  simp only [complexFourierDegZeroConorm, Pic0.coe_degZeroCorrespondence]
  exact complexFourierDivisorConorm_correspondence ι K hK hKt ha hac hb hbc hcommA hcommB D

end ConormSquare

section IntermediateHecke

open CongruenceSubgroup

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]

omit [Fact ℓ.Prime] in
/-- The arithmetic and complex fields attached to the intermediate modular curve. -/
theorem intermediateFourierFieldGenerators : FourierFieldGenerators (xHFunctionField M H) := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  exact ⟨JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℚbar
      (CohCarrier.GammaH M H) (translation_mem_GammaH M H),
    JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ
      (CohCarrier.GammaH M H) (translation_mem_GammaH M H)⟩

/-- The arithmetic and complex fields attached to the top curve of the Hecke correspondence. -/
theorem heckeTopFourierFieldGenerators : FourierFieldGenerators (xHTopFunctionFieldC ℚ M H (M * ℓ)) := by
  have : NeZero (M * ℓ) := NeZero.mul
  have : (CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ)).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := Gamma1 (M * ℓ))
      (le_inf ((Gamma1_le_of_dvd (dvd_mul_right M ℓ)).trans (Gamma1_le_GammaH M H))
        (Gamma1_le_Gamma0 _))
  have hT : ModularGroup.T ∈ CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ) :=
    P2MW.S_ModularCurve_heckeDiamondInputsHAll.A2HDIH.T_mem_inf
  exact ⟨JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℚbar _ hT,
    JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ _ hT⟩

local notation "Ha" => laurentBaseChange ℚbar (xHTopFunctionFieldC ℚ M H (M * ℓ))
local notation "Hc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))
local notation "αa" => heckeAlphaHBar ℚbar M H ℓ
local notation "βa" => heckeBetaHBar ℚbar M H ℓ
local notation "αc" => heckeAlphaHBar ℂ M H ℓ
local notation "βc" => heckeBetaHBar ℂ M H ℓ

/-- The injected arithmetic transpose agrees with the transpose on the complex native Fourier
Picard group. -/
theorem complexFourierPicardConorm_heckeTranspose
    (hαa : HeckeAlphaHBarIntegral ℚbar M H ℓ) (hαc : HeckeAlphaHBarIntegral ℂ M H ℓ)
    (hβa : HeckeBetaHBarIntegral ℚbar M H ℓ) (hβc : HeckeBetaHBarIntegral ℂ M H ℓ)
    [HasPrincipalDivisors ℚbar Ha] [HasPrincipalDivisors ℂ Hc]
    (hFIa : FundamentalIdentityAlong ℚbar αa hαa) (hFIc : FundamentalIdentityAlong ℂ αc hαc)
    (hfina : FiniteAlong ℚbar βa) (hfinc : FiniteAlong ℂ βc)
    (hNa : NormFormulaAlong ℚbar βa hfina) (hNc : NormFormulaAlong ℂ βc hfinc)
    (x : Pic0 ℚbar (xHFunctionFieldBar M H)) :
    let c := complexFourierPicardConorm ι (xHFunctionField M H) (intermediateFourierFieldGenerators M H)
    c (heckePic0HBarTranspose hαa hβa hFIa hfina hNa x) =
      heckePic0HBarTranspose hαc hβc hFIc hfinc hNc (c x) :=
  complexFourierPicardConorm_correspondence ι (xHFunctionField M H)
    (intermediateFourierFieldGenerators M H) (heckeTopFourierFieldGenerators M H ℓ)
    hαa hαc hβa hβc (complexFourierEmbedding_heckeAlpha ι M H ℓ)
    (complexFourierEmbedding_heckeBeta ι M H ℓ) hFIa hFIc hfina hfinc hNa hNc x

end IntermediateHecke

#print axioms adjoin_range_complexFourierEmbedding
#print axioms exists_injective_picardComplexFourierConorm
#print axioms exists_injective_picardXHComplexConorm
#print axioms exists_complexFourierPlaceLift
#print axioms complexFourier_restrictAlong_comap
#print axioms complexFourier_ramificationIndexAlong_eq
#print axioms complexFourierDivisorConorm_correspondence
#print axioms complexFourierPicardConorm_mk
#print axioms complexFourierPicardConorm_correspondence
#print axioms complexFourierPicardConorm_heckeTranspose

end
end Paper60.OggHecke
