import Descent
import P2M.Sol.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j
import Theorems.Thm_ModularCurve_diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply
import Theorems.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import Theorems.Thm_ModularCurve_exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_gammaH_of_charZero
import Theorems.Thm_ModularCurve_laurentBaseChange_qExpFunctionFieldC_eq
import Theorems.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.Thm_ModularCurve_exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff
import Definitions.Def_ModularCurve_ArithmeticGalois
import Definitions.Def_ModularCurve_XHOperators

/-!
# Arithmetic descent on Paper 60's field `xHFunctionFieldBar M H`

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), continuing `Descent.lean`.

* `rho_inclBar`: on `F_H = xHFunctionFieldBar M H ⊆ F_{Γ₁(M)}`, every FLT diamond
  `ρ γ` (`IsDiamondPullbackModL` at level `Γ₁(M)`) restricts to Paper 60's diamond
  `diamondAutHBar M H (gamma0Units γ)`, the positive diamond at the lower-right entry.
  The proof adapts FLT's `symm_incl_eq` (P2M solution of the natural-diamond theorem): the
  rescaling of slashed forms to integral ones is copied from there, and Paper 60's diamond is
  evaluated through FLT's forward slash action
  (`diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply`).
* `diamondAutHBar_eq_one_of_mem`: Paper 60's diamond is trivial on `F_H` for `u ∈ H`.
* `marked_descent`: the embeddings `ψ P` of `F_H` over `j`, restricted from the marked family
  of `arithmetic_descent`, depend only on `H P` and satisfy
  `ψ (σ P) (D (χ(σ)) (c_σ f)) = σ (ψ P f)` with Paper 60's diamond `D = diamondAutHBar`, its
  coefficient action `c_σ = arithmeticRingAut`, and `χ = hζ.autToPow ℚ` at the same `ζ` as the
  Weber expansion.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (exists_isIntegralQExp_pow_smul_slash exists_intCast_smul intSeriesC_C_mul exists_gamma0_diag
    gamma0Units_eq_of_entry mem_GammaH_of_gamma0Units_mem gamma0Units_mem_of_mem)

open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD
  (val_one_nsmul nsmul_of_addOrderOf_eq c₄_ne_zero_of_transcendental_j c₆_ne_zero_of_transcendental_j)

local notation "ℚbar" => AlgebraicClosure ℚ

universe v

theorem coeffMap_intSeriesC {K L : Type*} [Field K] [Field L] (φ : K →+* L) (p : PowerSeries ℤ) :
    coeffMap φ (intSeriesC K p) = intSeriesC L p := by
  have hK : p.map (Int.castRingHom K) =
      PowerSeries.mk fun n => ((PowerSeries.coeff n p : ℤ) : K) := by ext n; simp
  have hL : p.map (Int.castRingHom L) =
      PowerSeries.mk fun n => ((PowerSeries.coeff n p : ℤ) : L) := by ext n; simp
  rw [intSeriesC, intSeriesC, hK, hL]
  exact coeffMap_toricPowerSeries φ _ _ fun n => map_intCast φ _

/-- Copied from the ogg-port companion `CheckDiamondCoefficientExtension` (private there). -/
def toRingAutHom' {G F : Type*} [Group G] [Field F] {_ : Algebra ℚ F}
    (ρ : G →* (F ≃ₐ[ℚ] F)) : G →* RingAut F :=
  MonoidHom.mk' (fun g => (ρ g).toRingEquiv) (fun g h => by
    show (ρ (g * h)).toRingEquiv = _
    rw [map_mul]
    rfl)

theorem toRingAutHom'_eq_one {G F : Type*} [Group G] [Field F] {_ : Algebra ℚ F}
    (ρ : G →* (F ≃ₐ[ℚ] F)) (g : G) (h : ρ g = 1) : toRingAutHom' ρ g = 1 := by
  show (ρ g).toRingEquiv = 1
  rw [h]
  rfl

/-- An algebra map out of `laurentBaseChange L F₀` is determined on the rational series. -/
theorem algHom_ext_laurentBaseChange {L Ω' : Type*} [Field L] [Algebra ℚ L] [Field Ω']
    [Algebra L Ω'] (F₀ : IntermediateField ℚ (LaurentSeries ℚ))
    {φ φ' : laurentBaseChange L F₀ →ₐ[L] Ω'}
    (h : ∀ w : F₀, φ ⟨coeffEmb L (w : LaurentSeries ℚ), coeffEmb_mem_laurentBaseChange L w.2⟩ =
      φ' ⟨coeffEmb L (w : LaurentSeries ℚ), coeffEmb_mem_laurentBaseChange L w.2⟩) :
    φ = φ' := by
  let E : IntermediateField L (laurentBaseChange L F₀) :=
    { carrier := {y | φ y = φ' y}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_mul] at *; rw [ha, hb]
      one_mem' := by simp only [Set.mem_setOf_eq, map_one]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *; rw [ha, hb]
      zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]
      algebraMap_mem' := fun r => by simp only [Set.mem_setOf_eq, AlgHom.commutes]
      inv_mem' := fun a ha => by
        simp only [Set.mem_setOf_eq, map_inv₀] at *; rw [ha] }
  have hle : IntermediateField.adjoin L (⇑(coeffEmb L) '' (F₀ : Set (LaurentSeries ℚ))) ≤
      IntermediateField.lift E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    exact (IntermediateField.mem_lift
      (⟨_, coeffEmb_mem_laurentBaseChange L hw⟩ : laurentBaseChange L F₀)).mpr (h ⟨w, hw⟩)
  exact AlgHom.ext fun y => (IntermediateField.mem_lift y).mp (hle y.2)

section Level

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem xHFunctionFieldBar_eq :
    xHFunctionFieldBar M H = qExpFunctionFieldC ℚbar (CohCarrier.GammaH M H) :=
  laurentBaseChange_qExpFunctionFieldC_eq ℚbar (CohCarrier.GammaH M H)

theorem xHFunctionFieldBar_le :
    xHFunctionFieldBar M H ≤ qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) := by
  rw [xHFunctionFieldBar_eq]
  exact qExpFunctionFieldC_mono ℚbar (ModularCurve.GammaH_mono bot_le)

/-- The inclusion `F_H ⊆ F_{Γ₁(M)}` of Fourier fields over `ℚbar`. -/
abbrev inclBar : xHFunctionFieldBar M H →ₐ[ℚbar] qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) :=
  IntermediateField.inclusion (xHFunctionFieldBar_le M H)

/-- Paper 60's diamond is trivial on `F_H` for `u ∈ H`. -/
theorem diamondAutHBar_eq_one_of_mem {u : (ZMod M)ˣ} (hu : u ∈ H) : diamondAutHBar M H u = 1 := by
  obtain ⟨ρ₀, hρ₀Γ, -, -, hρ₀slash⟩ :=
    ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_gammaH_of_charZero ℚ M H
  obtain ⟨γ, hγ0, hγ1⟩ := exists_gamma0_diag M u
  have hγH : (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H :=
    mem_GammaH_of_gamma0Units_mem M γ (by rw [gamma0Units_eq_of_entry M γ u⁻¹ hγ1]; exact inv_mem hu)
  have key : (diamondAutHBar M H u).toAlgHom = AlgHom.id ℚbar (xHFunctionFieldBar M H) := by
    apply algHom_ext_laurentBaseChange
    intro w
    show diamondAutHBar M H u _ = _
    apply Subtype.ext
    rw [ModularCurve.diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply M H (toRingAutHom' ρ₀)
      (fun g hg => toRingAutHom'_eq_one ρ₀ g (hρ₀Γ g hg))
      (fun g _ f₁ f₂ f₃ f₄ _ _ _ _ c hc h₁ h₂ h₃ h₄ hs₁ hs₂ h₀ h₀' =>
        hρ₀slash g f₁ f₂ f₃ f₄ c hc h₁ h₂ h₃ h₄ hs₁ hs₂ h₀ h₀') u γ hγ0 w]
    show coeffEmb ℚbar ((ρ₀ γ w : qExpFunctionFieldC ℚ (CohCarrier.GammaH M H)) : LaurentSeries ℚ) = _
    rw [hρ₀Γ γ hγH]
    rfl
  exact AlgEquiv.ext fun y => DFunLike.congr_fun key y

/-- On `F_H`, the inverse of an FLT diamond at level `Γ₁(M)` is Paper 60's diamond at the
upper-left entry `(gamma0Units γ)⁻¹`. -/
theorem rho_symm_inclBar
    (ρ : CongruenceSubgroup.Gamma0 M →* (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) ≃ₐ[ℚbar]
      qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)))
    (hρ : IsDiamondPullbackModL ℚbar M ⊥ ρ) (γ : CongruenceSubgroup.Gamma0 M)
    (z : xHFunctionFieldBar M H) :
    (ρ γ).symm (inclBar M H z) =
      inclBar M H (diamondAutHBar M H (CohCarrier.gamma0Units M γ)⁻¹ z) := by
  classical
  have hMK : (M : ℚbar) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  obtain ⟨ρ₀, hρ₀Γ, -, -, hρ₀slash⟩ :=
    ModularCurve.exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_gammaH_of_charZero ℚ M H
  set a' := (CohCarrier.gamma0Units M γ)⁻¹ with ha'
  have hγa : (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod M) = (a' : ZMod M) := rfl
  have hrat : ∀ w : xHFunctionField M H,
      ((diamondAutHBar M H a' ⟨coeffEmb ℚbar (w : LaurentSeries ℚ),
          coeffEmb_mem_laurentBaseChange ℚbar w.2⟩ : xHFunctionFieldBar M H) : LaurentSeries ℚbar) =
        coeffEmb ℚbar ((ρ₀ γ w : qExpFunctionFieldC ℚ (CohCarrier.GammaH M H)) : LaurentSeries ℚ) :=
    fun w => ModularCurve.diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply M H
      (toRingAutHom' ρ₀) (fun g hg => toRingAutHom'_eq_one ρ₀ g (hρ₀Γ g hg))
      (fun g _ f₁ f₂ f₃ f₄ _ _ _ _ c hc h₁ h₂ h₃ h₄ hs₁ hs₂ h₀ h₀' =>
        hρ₀slash g f₁ f₂ f₃ f₄ c hc h₁ h₂ h₃ h₄ hs₁ hs₂ h₀ h₀') a' γ hγa w
  have hFa := xHFunctionFieldBar_eq M H
  have hint : ∀ p : PowerSeries ℤ, intSeriesC ℚbar p = coeffEmb ℚbar (intSeriesC ℚ p) := fun p =>
    (coeffMap_intSeriesC (algebraMap ℚ ℚbar) p).symm
  let E : IntermediateField ℚbar (xHFunctionFieldBar M H) :=
    { carrier := {y | (ρ γ).symm (inclBar M H y) = inclBar M H (diamondAutHBar M H a' y)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_mul] at *; rw [ha, hb]
      one_mem' := by simp only [Set.mem_setOf_eq, map_one]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *; rw [ha, hb]
      zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]
      algebraMap_mem' := fun r => by
        simp only [Set.mem_setOf_eq, AlgHom.commutes, AlgEquiv.commutes]
      inv_mem' := fun a ha => by
        simp only [Set.mem_setOf_eq, map_inv₀] at *; rw [ha] }
  suffices hgen : intFormRatiosC ℚbar (CohCarrier.GammaH M H) ⊆
      (IntermediateField.lift E : Set (LaurentSeries ℚbar)) by
    have hle : xHFunctionFieldBar M H ≤ IntermediateField.lift E :=
      hFa.le.trans (IntermediateField.adjoin_le_iff.mpr hgen)
    exact (IntermediateField.mem_lift z).mp (hle z.2)
  intro z hz
  have hzH : z ∈ xHFunctionFieldBar M H := by
    rw [hFa]; exact IntermediateField.subset_adjoin ℚbar _ hz
  obtain ⟨κ, a, b, pa, pb, ha, hb, hb0, rfl⟩ := hz
  refine (IntermediateField.mem_lift (⟨_, hzH⟩ : xHFunctionFieldBar M H)).mpr ?_
  change (ρ γ).symm (inclBar M H ⟨_, hzH⟩) = inclBar M H (diamondAutHBar M H a' ⟨_, hzH⟩)
  obtain ⟨n₁, f₁, p₁, hf₁, hf₁eq⟩ := exists_isIntegralQExp_pow_smul_slash H a ha γ γ.2
  obtain ⟨n₂, g₁, p₂, hg₁, hg₁eq⟩ := exists_isIntegralQExp_pow_smul_slash H b hb γ γ.2
  set N : ℕ := n₁ + n₂ with hN
  obtain ⟨f₁', hf₁', hf₁'eq⟩ := exists_intCast_smul H f₁ hf₁ ((M : ℤ) ^ n₂)
  obtain ⟨g₁', hg₁', hg₁'eq⟩ := exists_intCast_smul H g₁ hg₁ ((M : ℤ) ^ n₁)
  obtain ⟨f, hf, hfeq⟩ := exists_intCast_smul H a ha ((M : ℤ) ^ N)
  obtain ⟨g, hg, hgeq⟩ := exists_intCast_smul H b hb ((M : ℤ) ^ N)
  have hMN : ∀ m₁ m₂ : ℕ, ((((M : ℤ) ^ m₁ : ℤ) : ℂ) • ((M : ℂ) ^ m₂ • ((⇑a : ℍ → ℂ) ∣[κ] (γ : SL(2, ℤ)))) : ℍ → ℂ) =
      ((((M : ℤ) ^ (m₂ + m₁) : ℤ) : ℂ) • (⇑a : ℍ → ℂ)) ∣[κ] (γ : SL(2, ℤ)) := by
    intro m₁ m₂
    rw [ModularForm.SL_smul_slash, smul_smul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ← pow_add, add_comm]
  have hfs : (⇑f₁' : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[κ] (γ : SL(2, ℤ)) := by
    rw [hf₁'eq, hf₁eq, hfeq, hN]; exact hMN n₂ n₁
  have hgs : (⇑g₁' : ℍ → ℂ) = (⇑g : ℍ → ℂ) ∣[κ] (γ : SL(2, ℤ)) := by
    have hMN' : ∀ m₁ m₂ : ℕ, ((((M : ℤ) ^ m₁ : ℤ) : ℂ) • ((M : ℂ) ^ m₂ • ((⇑b : ℍ → ℂ) ∣[κ] (γ : SL(2, ℤ)))) : ℍ → ℂ) =
        ((((M : ℤ) ^ (m₂ + m₁) : ℤ) : ℂ) • (⇑b : ℍ → ℂ)) ∣[κ] (γ : SL(2, ℤ)) := by
      intro m₁ m₂
      rw [ModularForm.SL_smul_slash, smul_smul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ← pow_add, add_comm]
    rw [hg₁'eq, hg₁eq, hgeq, hN, add_comm n₁ n₂]; exact hMN' n₁ n₂

  have hMK' : (HahnSeries.C (((M : ℤ) ^ N : ℤ) : ℚbar) : LaurentSeries ℚbar) ≠ 0 := by
    apply HahnSeries.C_ne_zero
    rw [Int.cast_pow, Int.cast_natCast]
    exact pow_ne_zero N hMK
  have hpg : intSeriesC ℚbar (PowerSeries.C ((M : ℤ) ^ N) * pb) ≠ 0 := by
    rw [intSeriesC_C_mul]; exact mul_ne_zero hMK' hb0
  have hratio : intSeriesC ℚbar (PowerSeries.C ((M : ℤ) ^ N) * pa) / intSeriesC ℚbar (PowerSeries.C ((M : ℤ) ^ N) * pb) =
      intSeriesC ℚbar pa / intSeriesC ℚbar pb := by
    rw [intSeriesC_C_mul, intSeriesC_C_mul, mul_div_mul_left _ _ hMK']
  have hx₁ : intSeriesC ℚbar (PowerSeries.C ((M : ℤ) ^ n₂) * p₁) /
      intSeriesC ℚbar (PowerSeries.C ((M : ℤ) ^ n₁) * p₂) ∈ xHFunctionFieldBar M H := by
    rw [hFa]
    exact P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH.div_mem
      H f₁' g₁' hf₁' hg₁'
  set x₁ : xHFunctionFieldBar M H := ⟨_, hx₁⟩ with hx₁def
  have hle : ((CohCarrier.GammaH M ⊥ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) :=
    Subgroup.map_mono (ModularCurve.GammaH_mono bot_le)
  have hB : ρ γ (inclBar M H x₁) = inclBar M H ⟨_, hzH⟩ := by
    apply Subtype.ext
    exact (hρ γ κ (restrictForm hle f) (restrictForm hle g) (restrictForm hle f₁')
      (restrictForm hle g₁') _ _ _ _ hf hg hf₁' hg₁' hfs hgs hpg (inclBar M H x₁) rfl).trans hratio
  have hb0ℚ : intSeriesC ℚ pb ≠ 0 := fun h0 => hb0 (by rw [hint, h0, map_zero])
  by_cases hg0 : intSeriesC ℚ (PowerSeries.C ((M : ℤ) ^ n₁) * p₂) = 0
  · have hx0 : x₁ = 0 := Subtype.ext (by
      show intSeriesC ℚbar _ / intSeriesC ℚbar _ = 0
      rw [hint (PowerSeries.C ((M : ℤ) ^ n₁) * p₂), hg0, map_zero, div_zero])
    have hz0 : (⟨_, hzH⟩ : xHFunctionFieldBar M H) = 0 := by
      have h1 : inclBar M H ⟨_, hzH⟩ = 0 := by rw [← hB, hx0, map_zero, map_zero]
      have h2 := congrArg Subtype.val h1
      exact Subtype.ext h2
    rw [hz0, map_zero, map_zero, map_zero, map_zero]
  have hf₁c : (⇑f₁' : UpperHalfPlane → ℂ) =
      ((M : ℂ) ^ N) • ((⇑a : UpperHalfPlane → ℂ) ∣[κ] ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
    rw [hf₁'eq, hf₁eq, smul_smul]
    congr 1
    simp only [hN]; push_cast; ring
  have hg₁c : (⇑g₁' : UpperHalfPlane → ℂ) =
      ((M : ℂ) ^ N) • ((⇑b : UpperHalfPlane → ℂ) ∣[κ] ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
    rw [hg₁'eq, hg₁eq, smul_smul]
    congr 1
    simp only [hN]; push_cast; ring
  set w : xHFunctionField M H :=
    ⟨intSeriesC ℚ pa / intSeriesC ℚ pb, div_mem_qExpFunctionFieldC a b ha hb hb0ℚ⟩ with hwdef
  have hwz : (⟨_, hzH⟩ : xHFunctionFieldBar M H) =
      ⟨coeffEmb ℚbar (w : LaurentSeries ℚ), coeffEmb_mem_laurentBaseChange ℚbar w.2⟩ :=
    Subtype.ext (by
      show _ = coeffEmb ℚbar (intSeriesC ℚ pa / intSeriesC ℚ pb)
      rw [map_div₀, ← hint, ← hint])
  have hslash : ((ρ₀ γ w : qExpFunctionFieldC ℚ (CohCarrier.GammaH M H)) : LaurentSeries ℚ) =
      intSeriesC ℚ (PowerSeries.C ((M : ℤ) ^ n₂) * p₁) /
        intSeriesC ℚ (PowerSeries.C ((M : ℤ) ^ n₁) * p₂) :=
    hρ₀slash γ a b f₁' g₁' ((M : ℂ) ^ N) (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M)))
      ha hb hf₁' hg₁' hf₁c hg₁c hb0ℚ hg0
  have hD : diamondAutHBar M H a' ⟨_, hzH⟩ = x₁ := by
    rw [hwz]
    apply Subtype.ext
    rw [hrat, hslash, map_div₀, ← hint, ← hint]
  rw [hD, ← hB, AlgEquiv.symm_apply_apply]

/-- **The bridge.** On `F_H`, every FLT diamond at level `Γ₁(M)` is Paper 60's diamond at the
lower-right entry: `ρ γ ∘ incl = incl ∘ diamondAutHBar M H (gamma0Units γ)`. -/
theorem rho_inclBar
    (ρ : CongruenceSubgroup.Gamma0 M →* (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) ≃ₐ[ℚbar]
      qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)))
    (hρ : IsDiamondPullbackModL ℚbar M ⊥ ρ) (γ : CongruenceSubgroup.Gamma0 M)
    (y : xHFunctionFieldBar M H) :
    ρ γ (inclBar M H y) = inclBar M H (diamondAutHBar M H (CohCarrier.gamma0Units M γ) y) := by
  have h := rho_symm_inclBar M H ρ hρ γ (diamondAutHBar M H (CohCarrier.gamma0Units M γ) y)
  rw [← AlgEquiv.mul_apply, ← (diamondAutHBar_mul_and_diamondAutHBar_one M H).1, inv_mul_cancel,
    (diamondAutHBar_mul_and_diamondAutHBar_one M H).2, AlgEquiv.one_apply] at h
  rw [← h, AlgEquiv.apply_symm_apply]

set_option synthInstance.maxHeartbeats 400000 in
/-- Every embedding of `F_H` into an algebraically closed field extends to `F_{Γ₁(M)}`:
`F_{Γ₁(M)}` is finite over `ℚbar(j) ⊆ F_H` (FLT's degree bound). -/
theorem exists_extend_inclBar (Ω : Type*) [Field Ω] [Algebra ℚbar Ω] [IsAlgClosed Ω]
    (φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ω) :
    ∃ φ' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ω,
      φ'.comp (inclBar M H) = φ := by
  classical
  let Fb := qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)
  letI : Algebra (xHFunctionFieldBar M H) Fb := (inclBar M H).toRingHom.toAlgebra
  haveI : IsScalarTower ℚbar (xHFunctionFieldBar M H) Fb :=
    IsScalarTower.of_algebraMap_eq fun r => ((inclBar M H).commutes r).symm
  have hxmem : jqModC ℚbar ∈ Fb :=
    IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
  have hxΔmem : jqModC ℚbar ∈ xHFunctionFieldBar M H := by
    rw [xHFunctionFieldBar_eq]
    exact IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
  let x : Fb := ⟨_, hxmem⟩
  haveI : (CohCarrier.GammaH M ⊥).FiniteIndex := by
    rw [ModularCurve.GammaH_bot]; infer_instance
  obtain ⟨hfin, -⟩ :=
    ModularCurve.finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index ℚbar
      (CohCarrier.GammaH M ⊥) (ModularCurve.translation_mem_GammaH M ⊥)
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)) le_sup_left
      (fun γ hγ =>
        P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD.mem_or_neg_mem_of_mem_sup
          (CohCarrier.GammaH M ⊥) γ hγ) x rfl
  set Kx := IntermediateField.adjoin ℚbar ({x} : Set Fb) with hKx
  haveI := hfin
  haveI hI : Algebra.IsIntegral Kx Fb := Algebra.IsIntegral.of_finite Kx Fb
  have hKR : Kx ≤ (inclBar M H).fieldRange := by
    rw [hKx, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨⟨_, hxΔmem⟩, rfl⟩
  have hint : ∀ s : Fb, IsIntegral (xHFunctionFieldBar M H) s := by
    intro s
    have hs : IsIntegral Kx s := Algebra.IsIntegral.isIntegral s
    have hp0 : minpoly Kx s ≠ 0 := minpoly.ne_zero hs
    have hlift : (minpoly Kx s).map (algebraMap Kx Fb) ∈
        Polynomial.lifts (algebraMap (xHFunctionFieldBar M H) Fb) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 (hKR ((minpoly Kx s).coeff n).2)
      exact ⟨a, ha⟩
    obtain ⟨q, hq⟩ := Polynomial.mem_lifts _ |>.1 hlift
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hq
      exact hp0 ((Polynomial.map_eq_zero_iff (algebraMap Kx Fb).injective).1 hq.symm)
    refine (IsAlgebraic.isIntegral ⟨q, hq0, ?_⟩)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map,
      ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨φ', hφ'⟩ := IntermediateField.exists_algHom_of_splits' (F := ℚbar) (E := Fb) (K := Ω)
    (L := xHFunctionFieldBar M H) φ (fun s => ⟨hint s, IsAlgClosed.splits _⟩)
  exact ⟨φ', AlgHom.ext fun a => DFunLike.congr_fun hφ' a⟩

/-- **Arithmetic descent on `F_H = xHFunctionFieldBar M H`.** Let `ζ ∈ ℚbar` be a primitive
`M`-th root of unity, used in the Weber expansion `weberSeries ℚbar M ζ`, and let `E₀/k₀` have
transcendental `j` with `k = ℚbar(j)` and `Ω = k̄`. There are

* `restr σ ∈ Gal(ℚbar/ℚ)`, the action of `σ ∈ Aut(Ω/k₀)` on the constants;
* the marked embeddings `ψ₁ P` of the `Γ₁(M)` field, with the Weber value of `t P` at the Weber
  generator of label `t`, and separated by `j` and the generator of label `1`;
* their restrictions `ψ P` to `F_H`,

such that `ψ P` sends `j` to `j`, depends only on the orbit `H P`, every embedding of `F_H`
over `j` is some `ψ P`, `ψ P = ψ Q` exactly when `Q = ± u P` with `u ∈ H`, and
`ψ (σ P) (D (χ (restr σ)) (c_{restr σ} f)) = σ (ψ P f)`. Here `D = diamondAutHBar M H`,
`c = arithmeticRingAut`, and `χ = hζ.autToPow ℚ` is the cyclotomic character at `ζ`. -/
theorem marked_descent (hM2 : 2 ≤ M) (ζ : ℚbar) (hζ : IsPrimitiveRoot ζ M)
    (k₀ k Ω : Type v) [Field k₀] [Field k] [Field Ω] [DecidableEq Ω] [Algebra ℚbar k]
    [Algebra ℚbar Ω] [Algebra k Ω] [IsScalarTower ℚbar k Ω] [IsAlgClosure k Ω] [Algebra k₀ k]
    [Algebra k₀ Ω] [IsScalarTower k₀ k Ω] (E₀ : WeierstrassCurve k₀) [E₀.IsElliptic]
    (hE : Transcendental ℚbar (algebraMap k₀ k E₀.j))
    (hgen : IntermediateField.adjoin ℚbar ({algebraMap k₀ k E₀.j} : Set k) = ⊤) :
    ∃ (restr : (Ω ≃ₐ[k₀] Ω) → (ℚbar ≃ₐ[ℚ] ℚbar))
      (ψ₁ : (E₀.baseChange Ω).toAffine.Point →
        (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ω))
      (ψ : (E₀.baseChange Ω).toAffine.Point → (xHFunctionFieldBar M H →ₐ[ℚbar] Ω)),
      (∀ (σ : Ω ≃ₐ[k₀] Ω) (r : ℚbar), σ (algebraMap ℚbar Ω r) = algebraMap ℚbar Ω (restr σ r)) ∧
      (∀ P, addOrderOf P = M → ∀ (t : (ZMod M)ˣ) (y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) = weberSeries ℚbar M ζ t →
        ∃ (a b : Ω) (h : (E₀.baseChange Ω).toAffine.Nonsingular a b),
          (t : ZMod M).val • P = .some a b h ∧
          (E₀.baseChange Ω).c₄ * (12 * a + (E₀.baseChange Ω).b₂) =
            (E₀.baseChange Ω).c₆ * ψ₁ P y) ∧
      (∀ φ φ' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ω,
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap k₀ Ω E₀.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = jqModC ℚbar → φ' y = algebraMap k₀ Ω E₀.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = weberSeries ℚbar M ζ 1 → φ y = φ' y) → φ = φ') ∧
      (∀ (P) (y : xHFunctionFieldBar M H) (y' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) = y' → ψ P y = ψ₁ P y') ∧
      (∀ P, addOrderOf P = M → ∀ y : xHFunctionFieldBar M H,
        (y : LaurentSeries ℚbar) = jqModC ℚbar → ψ P y = algebraMap k₀ Ω E₀.j) ∧
      (∀ P, addOrderOf P = M → ∀ u ∈ H, ψ ((u : ZMod M).val • P) = ψ P) ∧
      (∀ P, addOrderOf P = M → ∀ (σ : Ω ≃ₐ[k₀] Ω) (f : xHFunctionFieldBar M H),
        ψ (Point.map (σ : Ω →ₐ[k₀] Ω) P)
            (diamondAutHBar M H (hζ.autToPow ℚ (restr σ))
              (arithmeticRingAut (xHFunctionField M H) (restr σ) f)) =
          σ (ψ P f)) ∧
      (∀ φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ω,
        (∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
          φ y = algebraMap k₀ Ω E₀.j) → ∃ P, addOrderOf P = M ∧ φ = ψ P) ∧
      (∀ P Q, addOrderOf P = M → addOrderOf Q = M →
        (ψ P = ψ Q ↔ ∃ u ∈ H, Q = (u : ZMod M).val • P ∨ Q = -((u : ZMod M).val • P))) := by
  classical
  have hM : (M : ℚbar) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚbar Ω).injective
  obtain ⟨ρ, hρ, hfixH⟩ := ModularCurve.exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff ℚbar M hM
  obtain ⟨w₁, w₂, hw₁, -, hwρ⟩ :=
    ModularCurve.exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq
      ℚbar M hM2 ζ hζ
  have hxmem : jqModC ℚbar ∈ qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) :=
    IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
  obtain ⟨ψ₁, h1, huniq, harith, hdiam, hexh⟩ :=
    arithmetic_descent ℚbar M hM2 ζ hζ ⟨_, hxmem⟩ rfl w₁ hw₁ k₀ k Ω E₀ hE hgen ρ hρ
  haveI : IsScalarTower ℚ ℚbar Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let restr : (Ω ≃ₐ[k₀] Ω) → (ℚbar ≃ₐ[ℚ] ℚbar) := fun σ =>
    (σ.toRingEquiv.toRatAlgEquiv : Ω →ₐ[ℚ] Ω).restrictNormal' ℚbar
  have hrestr : ∀ (σ : Ω ≃ₐ[k₀] Ω) (r : ℚbar),
      σ (algebraMap ℚbar Ω r) = algebraMap ℚbar Ω (restr σ r) := fun σ r =>
    (AlgHom.restrictNormal_commutes (σ.toRingEquiv.toRatAlgEquiv : Ω →ₐ[ℚ] Ω) ℚbar r).symm
  let ψ : (E₀.baseChange Ω).toAffine.Point → (xHFunctionFieldBar M H →ₐ[ℚbar] Ω) :=
    fun P => (ψ₁ P).comp (inclBar M H)
  have horb : ∀ P, addOrderOf P = M → ∀ u ∈ H, ψ ((u : ZMod M).val • P) = ψ P := by
    intro P hP u hu
    obtain ⟨γ, -, hγ1⟩ := exists_gamma0_diag M u
    have hγu : CohCarrier.gamma0Units M γ = u⁻¹ := gamma0Units_eq_of_entry M γ u⁻¹ hγ1
    have hd := hdiam P hP γ
    rw [hγu, inv_inv] at hd
    apply AlgHom.ext
    intro y
    show ψ₁ (_ • P) (inclBar M H y) = ψ₁ P (inclBar M H y)
    rw [← hd]
    show ψ₁ P (ρ γ (inclBar M H y)) = _
    rw [rho_inclBar M H ρ hρ γ y, hγu, diamondAutHBar_eq_one_of_mem M H (inv_mem hu),
      AlgEquiv.one_apply]
  refine ⟨restr, ψ₁, ψ, hrestr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP t y hy
    have hyw : y = w₁ t := Subtype.ext (hy.trans (hw₁ t).symm)
    subst hyw
    exact (h1 P hP).2 t
  · intro φ φ' hφ hφ' hw
    exact huniq φ φ' (hφ _ rfl) (hφ' _ rfl) (hw _ (hw₁ 1))
  · intro P y y' hyy'
    show ψ₁ P (inclBar M H y) = ψ₁ P y'
    congr 1
    exact Subtype.ext hyy'
  · intro P hP y hy
    show ψ₁ P (inclBar M H y) = _
    have hyx : inclBar M H y = ⟨_, hxmem⟩ := Subtype.ext hy
    rw [hyx]
    exact (h1 P hP).1
  · exact horb
  · intro P hP σ f
    set s := restr σ with hs
    set u := hζ.autToPow ℚ s with hu
    obtain ⟨γ, -, hγ1⟩ := exists_gamma0_diag M u⁻¹
    have hγu : CohCarrier.gamma0Units M γ = u := by
      have := gamma0Units_eq_of_entry M γ u⁻¹⁻¹ hγ1
      rwa [inv_inv] at this
    show ψ₁ _ (inclBar M H (diamondAutHBar M H u (arithmeticRingAut (xHFunctionField M H) s f))) =
      σ (ψ₁ P (inclBar M H f))
    rw [← hγu, ← rho_inclBar M H ρ hρ γ]
    exact harith P hP σ s.toRingEquiv (hrestr σ) γ
      (by rw [hγu, hu]; exact (hζ.autToPow_spec ℚ s).symm) (inclBar M H f) _ rfl
  · intro φ hφ
    haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
    obtain ⟨φ', hφ'⟩ := exists_extend_inclBar M H Ω φ
    have hxΔmem : jqModC ℚbar ∈ xHFunctionFieldBar M H := by
      rw [xHFunctionFieldBar_eq]
      exact IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
    have hφ'x : φ' ⟨_, hxmem⟩ = algebraMap k₀ Ω E₀.j := by
      have hx' : (⟨_, hxmem⟩ : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) =
          inclBar M H ⟨_, hxΔmem⟩ := Subtype.ext rfl
      rw [hx', ← AlgHom.comp_apply, hφ']
      exact hφ _ rfl
    obtain ⟨P, hP, rfl⟩ := hexh φ' hφ'x
    exact ⟨P, hP, hφ'.symm⟩
  · intro P Q hP hQ
    have hjtr : Transcendental ℚbar (E₀.baseChange Ω).j := by
      change Transcendental ℚbar (E₀.map (algebraMap k₀ Ω)).j
      rw [WeierstrassCurve.map_j, IsScalarTower.algebraMap_apply k₀ k Ω]
      exact (transcendental_algebraMap_iff (algebraMap k Ω).injective).2 hE
    have hc₄ : (E₀.baseChange Ω).c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j _ hjtr
    have hc₆ : (E₀.baseChange Ω).c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j _ hjtr
    have hx_eq : ∀ a a' w : Ω,
        (E₀.baseChange Ω).c₄ * (12 * a + (E₀.baseChange Ω).b₂) = (E₀.baseChange Ω).c₆ * w →
        (E₀.baseChange Ω).c₄ * (12 * a' + (E₀.baseChange Ω).b₂) = (E₀.baseChange Ω).c₆ * w →
        a = a' := by
      intro a a' w h h'
      have h0 : (E₀.baseChange Ω).c₄ * (12 * (a - a')) = 0 := by linear_combination h - h'
      have h12 : (12 : Ω) ≠ 0 := by norm_num
      exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hc₄)).resolve_left h12)
    have hneg : ∀ R : (E₀.baseChange Ω).toAffine.Point, addOrderOf R = M → ψ₁ (-R) = ψ₁ R := by
      intro R hR
      have hR' : addOrderOf (-R) = M := by rw [addOrderOf_neg, hR]
      refine huniq _ _ (h1 _ hR').1 (h1 _ hR).1 ?_
      obtain ⟨a, b, h, hRa, hra⟩ := (h1 _ hR).2 1
      obtain ⟨a', b', h', hRa', hra'⟩ := (h1 _ hR').2 1
      rw [Units.val_one, val_one_nsmul M (nsmul_of_addOrderOf_eq M hR')] at hRa'
      rw [Units.val_one, val_one_nsmul M (nsmul_of_addOrderOf_eq M hR)] at hRa
      rw [hRa, Point.neg_some] at hRa'
      have haa : a = a' := (Point.some.inj hRa').1
      subst haa
      exact mul_left_cancel₀ hc₆ (hra'.symm.trans hra)
    have hordu : ∀ u : (ZMod M)ˣ, addOrderOf ((u : ZMod M).val • P) = M := fun u => by
      rw [Nat.Coprime.addOrderOf_nsmul (by rw [hP]; exact (ZMod.val_coe_unit_coprime u).symm), hP]
    constructor
    · intro hPQ
      classical
      let poly : Polynomial (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :=
        ∏ u : H, (Polynomial.X - Polynomial.C (w₁ (u : (ZMod M)ˣ)))
      have hfixpoly : ∀ γ : CongruenceSubgroup.Gamma0 M, (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H →
          poly.map (ρ γ : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+*
            qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) = poly := by
        intro γ hγ
        have hd : CohCarrier.gamma0Units M γ ∈ H := gamma0Units_mem_of_mem M γ hγ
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
      have hagree : poly.map (ψ₁ P : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ω) =
          poly.map (ψ₁ Q : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ω) := by
        ext n
        rw [Polynomial.coeff_map, Polynomial.coeff_map]
        exact congrArg (fun φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ω => φ ⟨_, hcoeff n⟩) hPQ
      have hroot : (poly.map (ψ₁ Q : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ω)).eval
          (ψ₁ Q (w₁ 1)) = 0 := by
        simp only [poly, Polynomial.map_prod, Polynomial.eval_prod, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ (1 : H)) (by simp)
      rw [← hagree] at hroot
      simp only [poly, Polynomial.map_prod, Polynomial.eval_prod, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hroot
      obtain ⟨u, -, hu⟩ := Finset.prod_eq_zero_iff.1 hroot
      have hu' : ψ₁ Q (w₁ 1) = ψ₁ P (w₁ (u : (ZMod M)ˣ)) := sub_eq_zero.1 hu
      obtain ⟨a, b, h, hQa, hra⟩ := (h1 Q hQ).2 1
      rw [Units.val_one, val_one_nsmul M (nsmul_of_addOrderOf_eq M hQ)] at hQa
      obtain ⟨a', b', h', hPa', hra'⟩ := (h1 P hP).2 u
      rw [hu'] at hra
      have haa := hx_eq a a' _ hra hra'
      subst haa
      refine ⟨u, u.2, ?_⟩
      rw [hQa, hPa']
      exact (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 rfl
    · rintro ⟨u, hu, hQu | hQu⟩
      · rw [hQu]; exact (horb P hP u hu).symm
      · rw [hQu]
        have hn : ψ (-((u : ZMod M).val • P)) = ψ ((u : ZMod M).val • P) := by
          show (ψ₁ _).comp (inclBar M H) = (ψ₁ _).comp (inclBar M H)
          rw [hneg _ (hordu u)]
        rw [hn, horb P hP u hu]

end Level

end Paper60.Descent

#print axioms Paper60.Descent.diamondAutHBar_eq_one_of_mem
#print axioms Paper60.Descent.rho_inclBar
#print axioms Paper60.Descent.marked_descent
