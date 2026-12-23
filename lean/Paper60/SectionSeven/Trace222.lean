import Paper60.CharacterHeckeWork.ResidualTraceAssembly.Result
import Paper60.EtaEulerExpansion
import Paper60.EtaQuotientForms

/-!
# Reduction of the level-222 strict trace to a Fourier certificate

Sixteen eta quotients give weight-two cusp forms of level 222. The three
displayed combinations of those forms and their first Hecke images reduce
the strict trace inequality to Fourier identities through the Sturm bound.

See `notes/2026-12-13-level222.md` for the integer calculation and its
formal coefficient verification in `AllIntermediate.lean`.
-/

namespace Paper60.SectionSeven.Trace222

open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.ModularForm
open scoped MatrixGroups ModularForm
open scoped BigOperators
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply)
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen)
open Paper60.CharacterHeckeWork.Hecke1440 (trace_sq_ge_sum_eigen)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
  (StrictTraceX0 StrictTraceDelta strictTraceX0_of strictTraceDelta_of_X0)

noncomputable section

private abbrev S := SH (Gamma0 222)
private abbrev T := heckeGamma0 222 5

def etaExp (i : Fin 16) (d : ℕ) : ℤ :=
  match d with
  | 1 => ![-2, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3] i
  | 2 => ![3, 1, 2, 2, 0, 1, 1, 2, -1, 0, 0, 1, -1, -1, 0, -2] i
  | 3 => ![3, 2, 0, 2, 1, -1, 1, 1, 0, 0, 2, 0, -1, 1, -1, -2] i
  | 6 => ![-2, 0, 1, -1, 1, 2, 0, -1, 2, 1, -1, 0, 2, 0, 1, 3] i
  | 37 => ![3, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, -2] i
  | 74 => ![-2, 0, -1, -1, 1, 0, 0, -1, 2, 1, 1, 0, 2, 2, 1, 3] i
  | 111 => ![-2, -1, 1, -1, 0, 2, 0, 0, 1, 1, -1, 1, 2, 0, 2, 3] i
  | 222 => ![3, 1, 0, 2, 0, -1, 1, 2, -1, 0, 2, 1, -1, 1, 0, -2] i
  | _ => 0
def etaOrd (i : Fin 16) : ℕ := ![17, 8, 5, 14, 5, 2, 11, 17, 2, 8, 17, 14, 5, 14, 11, 2] i

private theorem eta_weight :
    ∀ i : Fin 16, (∑ δ ∈ (222 : ℕ).divisors, etaExp i δ) = 2 * 2 := by decide +kernel

private theorem eta_initial :
    ∀ i : Fin 16, (∑ δ ∈ (222 : ℕ).divisors, (δ : ℤ) * etaExp i δ) =
      24 * (etaOrd i : ℤ) := by decide +kernel

private theorem eta_second :
    ∀ i : Fin 16, (24 : ℤ) ∣ ∑ δ ∈ (222 : ℕ).divisors, ((222 / δ : ℕ) : ℤ) * etaExp i δ := by
  decide +kernel

private theorem eta_positive :
    ∀ (i : Fin 16) (d : ℕ), d ∈ (222 : ℕ).divisors →
      0 < etaQuotientOrder 222 (etaExp i) d := by decide +kernel

private theorem kroneckerSym_zpow_reduce {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hsq : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hsq
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by
      congr 1
      omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hsq, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

private theorem eta_character_product :
    ∀ (i : Fin 16) (d : ℕ), d < 222 → Nat.Coprime d 222 →
      (∏ δ ∈ (222 : ℕ).divisors, kroneckerSym (δ : ℤ) (d : ℤ) ^ (etaExp i δ % 2).toNat) =
        1 := by decide +kernel

private theorem gammaTop : gammaDelta 222 ⊤ = Gamma0 222 := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private theorem eta_first (i : Fin 16) :
    (24 : ℤ) ∣ ∑ δ ∈ (222 : ℕ).divisors, (δ : ℤ) * etaExp i δ :=
  ⟨etaOrd i, eta_initial i⟩

private theorem eta_character_trivial (i : Fin 16) :
    (⊤ : Subgroup (ZMod 222)ˣ) ≤ (etaQuotientChar 222 (etaExp i) 2 (eta_weight i)
      (eta_first i) (eta_second i)).ker := by
  intro u _
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  set d : ℕ := (u : ZMod 222).val with hd
  have hcop : Nat.Coprime d 222 := ZMod.val_coe_unit_coprime u
  have hdlt : d < 222 := ZMod.val_lt _
  have hcast : (((d : ℤ)) : ZMod 222) = (u : ZMod 222) := by
    rw [Int.cast_natCast, hd, ZMod.natCast_zmod_val]
  rw [etaQuotientChar_apply (eta_weight i) (eta_first i) (eta_second i)
    u hcast, Units.val_one]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by simp), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (eta_character_product i d hdlt hcop)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hg : (δ : ℤ).gcd (d : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hδ) hcop.symm
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce hg (etaExp i δ)

def etaForm (i : Fin 16) : S where
  toFun := fun τ ↦ etaQuotient 222 (etaExp i) τ
  slash_action_eq' A hA := by
    have hc := (etaQuotientCuspFormGammaDelta 222 ⊤ (etaExp i) 2 (eta_weight i)
      (eta_first i) (eta_second i) (eta_positive i) (eta_character_trivial i)).slash_action_eq'
    rw [← gammaTop] at hA
    exact hc A hA
  holo' := mdifferentiable_etaQuotient 222 (etaExp i)
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (isZeroAtImInfty_etaQuotient_slash_iff 222 (etaExp i) (eta_weight i) γ).mpr
      ((forall_etaQuotientOrder_iff 222 (etaExp i)).mpr (eta_positive i) _)

set_option maxHeartbeats 0 in
theorem qexp_etaForm (i : Fin 16) :
    qExpansion 1 (etaForm i : ℍ → ℂ) =
      (etaEulerSeries 222 (etaExp i) (etaOrd i)).map (Int.castRingHom ℂ) := by
  change qExpansion 1 (fun τ : ℍ ↦ etaQuotient 222 (etaExp i) τ) = _
  exact qExpansion_etaQuotient_eq_etaEulerSeries 222 _ _ (eta_initial i)

theorem trace_bound_of_plane_and_line (F G J : S)
    (hF : T F = G) (hG : T G = G + (11 : ℂ) • F) (hJ : T J = (-4 : ℂ) • J)
    (hF1 : coeffLin 222 1 F = 0) (hG1 : coeffLin 222 1 G ≠ 0) (hJ0 : J ≠ 0) :
    39 ≤ (LinearMap.trace ℂ S (T ^ 2)).re := by
  let a := (1 + Real.sqrt 45) / 2
  let b := (1 - Real.sqrt 45) / 2
  have hs : Real.sqrt 45 ^ 2 = 45 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 45 := Real.sqrt_pos.mpr (by norm_num)
  have hab : a ≠ b := by dsimp [a, b]; linarith
  have ha4 : a ≠ -4 := by dsimp [a]; linarith
  have hb4 : b ≠ -4 := by
    intro h
    have hh : Real.sqrt 45 = 9 := by dsimp [b] at h; linarith
    rw [hh] at hs
    norm_num at hs
  have hdim (x : ℝ) (hx : x * (x - 1) = 11) :
      1 ≤ Module.finrank ℂ (eigenW 222 5 (x : ℂ)) := by
    let f := G + ((x : ℂ) - 1) • F
    have hne : f ≠ 0 := by
      intro hf
      have hh := congrArg (coeffLin 222 1) hf
      simp only [f, map_add, map_smul, hF1, smul_zero, add_zero, map_zero] at hh
      exact hG1 hh
    have hxe : (x : ℂ) * ((x : ℂ) - 1) = 11 := by exact_mod_cast hx
    have hEig : T f = (x : ℂ) • f := by
      simp only [f, map_add, map_smul, hF, hG, smul_add, smul_smul, hxe]
      module
    have hh := card_le_finrank_eigen (dvd_refl 222) (p := 5) (by decide)
      (by decide) hne hEig
    rw [show (222 / 222 : ℕ).divisors.card = 1 by decide] at hh
    exact hh
  have ha : a * (a - 1) = 11 := by dsimp [a]; nlinarith
  have hb : b * (b - 1) = 11 := by dsimp [b]; nlinarith
  have hj : 1 ≤ Module.finrank ℂ (eigenW 222 5 ((-4 : ℝ) : ℂ)) := by
    have hEig : T J = ((-4 : ℝ) : ℂ) • J := by simpa using hJ
    have hh := card_le_finrank_eigen (dvd_refl 222) (p := 5) (by decide)
      (by decide) hJ0 hEig
    rw [show (222 / 222 : ℕ).divisors.card = 1 by decide] at hh
    exact hh
  have htrace := (trace_sq_ge_sum_eigen (N := 222) (p := 5) (by decide) {a, b, -4}).1
  have hnot : a ∉ ({b, -4} : Finset ℝ) := by simp [hab, ha4]
  rw [Finset.sum_insert hnot, Finset.sum_pair hb4] at htrace
  have hdima : (1 : ℝ) ≤ Module.finrank ℂ (eigenW 222 5 (a : ℂ)) := by
    exact_mod_cast hdim a ha
  have hdimb : (1 : ℝ) ≤ Module.finrank ℂ (eigenW 222 5 (b : ℂ)) := by
    exact_mod_cast hdim b hb
  have hdimj : (1 : ℝ) ≤ Module.finrank ℂ (eigenW 222 5 ((-4 : ℝ) : ℂ)) := by
    exact_mod_cast hj
  have hsum : a ^ 2 + b ^ 2 = 23 := by dsimp [a,b]; nlinarith
  have ha' := mul_le_mul_of_nonneg_left hdima (sq_nonneg a)
  have hb' := mul_le_mul_of_nonneg_left hdimb (sq_nonneg b)
  have hj' := mul_le_mul_of_nonneg_left hdimj (sq_nonneg (-4 : ℝ))
  linarith

/-- The three vectors in the basis of eta quotients and their first Hecke images. -/
def weights : Fin 3 → Fin 2 → Fin 16 → ℤ :=
  ![![![-13, 23, -24, 18, 34, -10, 82, 23, 8, 53, -24, 34, 0, -10, 8, 0],
      ![3, 5, 0, 2, 0, 0, -4, 5, 0, 3, 0, 0, 0, 0, 0, 0]],
    ![![-137, 331, -216, 282, 398, -50, 758, 331, 88, 493, -216, 398, 0, -50, 88, 0],
      ![9, -5, -12, 10, 0, 0, -44, -5, 0, 45, -12, 0, 0, 0, 0, 0]],
    ![![37, -91, 60, -78, -110, 6, -214, -91, -20, -133, 60, -110, 0, 6, -20, 0],
      ![-3, -1, 4, 2, 0, 0, 8, -1, 0, -11, 4, 0, 0, 0, 0, 0]]]

/-- The three explicit weight-two cusp forms used in the level-222 trace calculation. -/
def certificateForm (j : Fin 3) : S :=
  (∑ i : Fin 16, (weights j 0 i : ℂ) • etaForm i) +
    ∑ i : Fin 16, (weights j 1 i : ℂ) • T (etaForm i)

def formCoeff (j : Fin 3) (n : ℕ) : ℂ :=
  (qExpansion 1 (certificateForm j : ℍ → ℂ)).coeff n

def heckeCoeff (j : Fin 3) (n : ℕ) : ℂ :=
  formCoeff j (5 * n) + if 5 ∣ n then 5 * formCoeff j (n / 5) else 0

/-- The finite Fourier coefficient check for the level-222 trace.
The coefficients refer to the actual forms. The Sturm check needs the eta
coefficients through degree 1900 because the forms include a first Hecke image. -/
def FourierCertificate : Prop :=
  formCoeff 0 1 = 0 ∧ formCoeff 1 1 = -12 ∧ formCoeff 2 1 = 4 ∧
    ∀ n ≤ 76, heckeCoeff 0 n = formCoeff 1 n ∧
      heckeCoeff 1 n = formCoeff 1 n + 11 * formCoeff 0 n ∧
      heckeCoeff 2 n = -4 * formCoeff 2 n

private theorem index_G222 :
    Nat.card (𝒮ℒ ⧸ ((Gamma0 222).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 456 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (222 : ℕ) = 2 * (3 * 37) by decide,
    Gamma0_index_mul_of_coprime (by decide), Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_index 2 (by decide), Gamma0_prime_index 3 (by decide),
    Gamma0_prime_index 37 (by decide)]

private theorem eq_of_coeff222 (f g : S)
    (h : ∀ n ≤ 76, coeffLin 222 n f = coeffLin 222 n g) : f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G222] at hi
  have hi' : i ≤ 76 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  simpa only [coeffLin_apply] using h i hi'

private theorem heckeCoeff_eq (j : Fin 3) (n : ℕ) :
    coeffLin 222 n (T (certificateForm j)) = heckeCoeff j n := by
  rw [coeffLin_apply]
  exact Paper60.CharacterHeckeWork.Hecke510.coeff_hecke (by decide) (by decide) _ _

/-- The explicitly stated finite coefficient identities imply the strict trace
test on every intermediate modular curve of level 222. -/
theorem strictTraceDelta_of_fourierCertificate (h : FourierCertificate) :
    StrictTraceDelta 222 5 := by
  obtain ⟨h0, h1, h2, h⟩ := h
  have hF : T (certificateForm 0) = certificateForm 1 := by
    apply eq_of_coeff222
    intro n hn
    rw [heckeCoeff_eq, (h n hn).1, coeffLin_apply]
    rfl
  have hG : T (certificateForm 1) = certificateForm 1 + (11 : ℂ) • certificateForm 0 := by
    apply eq_of_coeff222
    intro n hn
    rw [heckeCoeff_eq, (h n hn).2.1, map_add, map_smul, smul_eq_mul,
      coeffLin_apply, coeffLin_apply]
    rfl
  have hJ : T (certificateForm 2) = (-4 : ℂ) • certificateForm 2 := by
    apply eq_of_coeff222
    intro n hn
    rw [heckeCoeff_eq, (h n hn).2.2, map_smul, smul_eq_mul, coeffLin_apply]
    rfl
  have hF1 : coeffLin 222 1 (certificateForm 0) = 0 := by
    rw [coeffLin_apply]
    exact h0
  have hG1 : coeffLin 222 1 (certificateForm 1) ≠ 0 := by
    rw [coeffLin_apply]
    change formCoeff 1 1 ≠ 0
    rw [h1]
    norm_num
  have hJ0 : certificateForm 2 ≠ 0 := by
    intro he
    have hh := congrArg (coeffLin 222 1) he
    rw [map_zero, coeffLin_apply] at hh
    change formCoeff 2 1 = 0 at hh
    rw [h2] at hh
    norm_num at hh
  have ht := trace_bound_of_plane_and_line _ _ _ hF hG hJ hF1 hG1 hJ0
  apply strictTraceDelta_of_X0 (by decide)
  apply strictTraceX0_of (c := 36) (by norm_num)
  linarith

end

end Paper60.SectionSeven.Trace222
