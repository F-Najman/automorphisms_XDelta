import CheckOldformDegeneracyGeometry
import CheckPicardTorsionExtension

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Paper60.OggHecke.PeriodTate
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "F[" L "," n "]" => laurentBaseChange L (x1FunctionField n)

variable (ι : ℚbar →ₐ[ℚ] ℂ)
variable {N M : ℕ} [NeZero N] [NeZero M]

private theorem levelFourierGenerators (n : ℕ) [NeZero n] : FourierFieldGenerators (x1FunctionField n) := by
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 n :=
    P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIInputs.T_mem_Gamma1 n
  exact ⟨JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℚbar _ hT,
    JOneES.exists_transcendental_finiteDimensional_laurentBaseChange ℂ _ hT⟩

local notation "cEmb[" n "]" => complexFourierEmbedding ι (x1FunctionField n)
local notation "cPlace[" n "]" => complexFourierPlaceLift ι (x1FunctionField n) (levelFourierGenerators n)
local notation "cConorm[" n "]" => complexFourierPicardConorm ι (x1FunctionField n) (levelFourierGenerators n)

private theorem complexLevelPlace_injective (n : ℕ) [NeZero n] :
    Function.Injective (cPlace[n]) := by
  intro v w h
  apply Place.ext
  simpa only [complexFourierPlaceLift_comap] using
    congrArg (fun x : Place ℂ F[ℂ, n] => x.toValuationSubring.comap (cEmb[n])) h

private theorem complexLevelPlace_ord (n : ℕ) [NeZero n] (v : Place ℚbar F[ℚbar, n]) (f : F[ℚbar, n]) :
    (cPlace[n] v).ord (cEmb[n] f) = v.ord f :=
  (exists_complexFourierPlaceLift ι (x1FunctionField n)
    (levelFourierGenerators n).1 (levelFourierGenerators n).2 v).choose_spec.2.1 f

private theorem complexLevelPlace_exists_of_pole (n : ℕ) [NeZero n] (vc : Place ℂ F[ℂ, n])
    (h : ∃ f : F[ℚbar, n], cEmb[n] f ∉ vc.toValuationSubring) :
    ∃ v, vc = cPlace[n] v := by
  obtain ⟨x, _, hfinite⟩ := (levelFourierGenerators n).1
  obtain ⟨v, hv⟩ := Place.exists_toValuationSubring_eq_comap_ringHom x
    (cEmb[n]) vc.toValuationSubring (fun c => by
      have he : cEmb[n] (algebraMap ℚbar F[ℚbar, n] c) = algebraMap ℂ F[ℂ, n] (ι c) := by
        apply Subtype.ext
        change coeffMap ι.toRingHom (algebraMap ℚbar (LaurentSeries ℚbar) c) =
          algebraMap ℂ (LaurentSeries ℂ) (ι c)
        rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]
        rfl
      rw [he]
      exact vc.algebraMap_mem' _) h
  exact ⟨v, eq_complexFourierPlaceLift ι (x1FunctionField n) (levelFourierGenerators n) hv.symm⟩

private theorem conormLevelDivisor_pullback {a : F[ℚbar, N] →ₐ[ℚbar] F[ℚbar, M]}
    {ac : F[ℂ, N] →ₐ[ℂ] F[ℂ, M]} (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hcomm : ∀ f, cEmb[M] (a f) = ac (cEmb[N] f))
    [HasPrincipalDivisors ℚbar F[ℚbar, M]] [HasPrincipalDivisors ℂ F[ℂ, M]]
    (D : Divisor ℚbar F[ℚbar, N]) :
    complexFourierDivisorConorm ι (x1FunctionField M) (levelFourierGenerators M)
      (Divisor.pullbackAlong a ha D) = Divisor.pullbackAlong ac hac
      (complexFourierDivisorConorm ι (x1FunctionField N) (levelFourierGenerators N) D) := by
  have hrestrict (w : Place ℚbar F[ℚbar, M]) :
      (cPlace[M] w).restrictAlong ac hac = cPlace[N] (w.restrictAlong a ha) :=
    eq_complexFourierPlaceLift ι (x1FunctionField N) (levelFourierGenerators N)
      (complexFourier_restrictAlong_comap ι (x1FunctionField N) ha hac hcomm
        (complexFourierPlaceLift_comap ι (x1FunctionField M) (levelFourierGenerators M) w))
  have hram (w : Place ℚbar F[ℚbar, M]) :
      (cPlace[M] w).ramificationIndexAlong ac = w.ramificationIndexAlong a := by
    apply complexFourier_ramificationIndexAlong_eq ι (x1FunctionField N) ha hac hcomm
      (complexLevelPlace_ord ι M w)
    rw [hrestrict]
    exact complexLevelPlace_ord ι N _
  classical
  have hfib (v : Place ℚbar F[ℚbar, N]) :
      Place.fiberAlong ac hac (cPlace[N] v) = (Place.fiberAlong a ha v).map
        ⟨cPlace[M], complexLevelPlace_injective ι M⟩ := by
    ext vc
    rw [Place.mem_fiberAlong, Finset.mem_map]
    constructor
    · intro hc
      obtain ⟨f, hf⟩ : ∃ f : F[ℚbar, N], f ∉ v.toValuationSubring := by
        by_contra! h
        exact v.ne_top' (eq_top_iff.mpr fun _ _ => h _)
      have hnot : cEmb[M] (a f) ∉ vc.toValuationSubring := by
        rw [hcomm]
        change cEmb[N] f ∉ (vc.restrictAlong ac hac).toValuationSubring
        rw [hc]
        exact fun hf' => hf ((SetLike.ext_iff.mp
          (complexFourierPlaceLift_comap ι (x1FunctionField N) (levelFourierGenerators N) v) f).mp hf')
      obtain ⟨w, rfl⟩ := complexLevelPlace_exists_of_pole ι M vc ⟨a f, hnot⟩
      refine ⟨w, Place.mem_fiberAlong.mpr (complexLevelPlace_injective ι N ?_), rfl⟩
      exact (hrestrict w).symm.trans hc
    · rintro ⟨w, hw, rfl⟩
      rw [Place.mem_fiberAlong] at hw
      rw [Function.Embedding.coeFn_mk, hrestrict, hw]
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single v n =>
    simp only [Divisor.pullbackAlong_single, map_sum, complexFourierDivisorConorm,
      Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hfib,
      Finset.sum_map, Function.Embedding.coeFn_mk, hram]

private theorem conormLevelPicard_pullback {a : F[ℚbar, N] →ₐ[ℚbar] F[ℚbar, M]}
    {ac : F[ℂ, N] →ₐ[ℂ] F[ℂ, M]} (ha : a.toRingHom.IsIntegral) (hac : ac.toRingHom.IsIntegral)
    (hcomm : ∀ f, cEmb[M] (a f) = ac (cEmb[N] f))
    [HasPrincipalDivisors ℚbar F[ℚbar, M]] [HasPrincipalDivisors ℂ F[ℂ, M]]
    (hFI : FundamentalIdentityAlong ℚbar a ha) (hFIc : FundamentalIdentityAlong ℂ ac hac)
    (x : JOne N) : cConorm[M] (Pic0.pullbackAlongHom a ha hFI x) =
      Pic0.pullbackAlongHom ac hac hFIc (cConorm[N] x) := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [Pic0.pullbackAlongHom_mk, complexFourierPicardConorm_mk,
    complexFourierPicardConorm_mk, Pic0.pullbackAlongHom_mk]
  refine congrArg Pic0.mk (Subtype.ext ?_)
  simpa only [complexFourierDegZeroConorm, Pic0.coe_pullbackAlongDegZeroHom] using
    conormLevelDivisor_pullback ι ha hac hcomm D

variable {t : ℕ} [NeZero t]

private theorem complexCoeff_levelSubst (h : N * t ∣ M) (x : F[ℚbar, N]) :
    cEmb[M] (x1LevelSubstBar ℚbar t h x) = x1LevelSubstBar ℂ t h (cEmb[N] x) := by
  have hβ := (JOne.degeneracyPullbackInputs N t M h).betaOneDefined
  apply Subtype.ext
  rw [complexFourierEmbedding_coe, coe_x1LevelSubstBar_of _ t h hβ, coe_x1LevelSubstBar_of _ t h hβ,
    complexFourierEmbedding_coe]
  exact P2MW.S_ModularCurve_JOne_degeneracyPullbackPair_galois_smul.X1DegPort.coeffMap_qExpand
    ι.toRingHom t _

/-- Under extension of Fourier coefficients the actual Jacobian degeneracy maps become
pullback through the complex level inclusion and through `q ↦ q^t`. -/
theorem exists_complexLevelPicardDegeneracy (h : N * t ∣ M) :
    ∃ hP : HasPrincipalDivisors ℂ F[ℂ, M],
      ∃ (h₁ : (x1LevelInclBar ℂ ((dvd_mul_right N t).trans h)).toRingHom.IsIntegral)
        (h₂ : (x1LevelSubstBar ℂ t h).toRingHom.IsIntegral)
        (hFI₁ : @FundamentalIdentityAlong ℂ F[ℂ, N] F[ℂ, M] _ _ _ _ _
          (x1LevelInclBar ℂ ((dvd_mul_right N t).trans h)) h₁ hP)
        (hFI₂ : @FundamentalIdentityAlong ℂ F[ℂ, N] F[ℂ, M] _ _ _ _ _
          (x1LevelSubstBar ℂ t h) h₂ hP),
      letI := hP
      ∀ (i : Fin 2) (x : JOne N), cConorm[M] (JOne.degeneracyPullbackPair N M t i x) =
        (![Pic0.pullbackAlongHom (x1LevelInclBar ℂ ((dvd_mul_right N t).trans h)) h₁ hFI₁,
          Pic0.pullbackAlongHom (x1LevelSubstBar ℂ t h) h₂ hFI₂] :
          Fin 2 → (Pic0 ℂ F[ℂ, N] →+ Pic0 ℂ F[ℂ, M])) i (cConorm[N] x) := by
  have hN := (levelFourierGenerators N).2
  have hM := (levelFourierGenerators M).2
  obtain ⟨x, hx, _⟩ := hN
  obtain ⟨y, hy, hfin⟩ := hM
  have := hfin
  have hP := hasPrincipalDivisors_of_transcendental ℂ y hy
  have := hP
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIGeneric in
  have hfin₁ := finiteAlong_of_transcendental (x1LevelInclBar ℂ ((dvd_mul_right N t).trans h)) hx hy
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIGeneric in
  have hfin₂ := finiteAlong_of_transcendental (x1LevelSubstBar ℂ t h) hx hy
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIGeneric in
  have h₁ := isIntegral_of_finiteAlong _ hfin₁
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIGeneric in
  have h₂ := isIntegral_of_finiteAlong _ hfin₂
  have hFI₁ := fundamentalIdentityAlong _ h₁ hfin₁ (AlgebraicCurve.separableAlong_of_charZero _ h₁)
  have hFI₂ := fundamentalIdentityAlong _ h₂ hfin₂ (AlgebraicCurve.separableAlong_of_charZero _ h₂)
  refine ⟨hP, h₁, h₂, hFI₁, hFI₂, ?_⟩
  obtain ⟨_, hβ, ha₁, ha₂, hPa, hFIa₁, hFIa₂⟩ := JOne.degeneracyPullbackInputs N t M h
  have := hPa
  intro i x'
  rw [JOne.degeneracyPullbackPair_eq h hβ ha₁ ha₂ hFIa₁ hFIa₂]
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_zero]
    apply conormLevelPicard_pullback ι ha₁ h₁ _ hFIa₁ hFI₁
    intro f
    apply Subtype.ext
    simp only [complexFourierEmbedding_coe, coe_x1LevelInclBar]
  · simp only [Matrix.cons_val_one]
    exact conormLevelPicard_pullback ι ha₂ h₂ (complexCoeff_levelSubst ι h) hFIa₂ hFI₂ x'

/-- Coefficient extension identifies the full arithmetic Tate module at level `n`
with the Tate module of the native complex Fourier Picard group. -/
def complexLevelTateEquiv (n p : ℕ) [NeZero n] [Fact p.Prime] :
    TateModule p (JOne n) ≃ₗ[ℤ_[p]] TateModule p (Pic0 ℂ F[ℂ, n]) :=
  tateEquivOfInjective (cConorm[n])
    (complexFourierPicardConorm_injective ι (x1FunctionField n) (levelFourierGenerators n))
    (fun y hy => by
      obtain ⟨d, hd, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
      obtain ⟨x, _, hx⟩ := complexFourierPicardConorm_surjectiveOn_torsion ι (x1FunctionField n)
        (levelFourierGenerators n) d hd.ne' y hy
      exact AddMonoidHom.mem_range.mpr ⟨x, hx⟩)

/-- A comparison on Picard points gives the commuting diagram on full Tate modules for
the corresponding complex degeneracy pullback. -/
theorem complexLevelTateEquiv_degeneracy (p : ℕ) [Fact p.Prime] (i : Fin 2)
    (A : Pic0 ℂ F[ℂ, N] →+ Pic0 ℂ F[ℂ, M])
    (hA : ∀ x : JOne N, cConorm[M] (JOne.degeneracyPullbackPair N M t i x) = A (cConorm[N] x)) :
    (complexLevelTateEquiv ι M p).toLinearMap.comp (tateMap p (JOne.degeneracyPullbackPair N M t i)) =
      (tateMap p A).comp (complexLevelTateEquiv ι N p).toLinearMap := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  exact hA (x.1 n)

#print axioms exists_complexLevelPicardDegeneracy
#print axioms complexLevelTateEquiv_degeneracy

end
end Paper60.OggPort
