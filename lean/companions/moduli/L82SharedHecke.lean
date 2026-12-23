import L82SharedSep

/-! # Lemma 8.2(b): from cusp-form Hecke identities to the Tate-level hypotheses

Worker 3, Paper 60. The Tate realization of the integral Hecke polynomial ring
(`exists_tateHeckeEval`, CheckFLTNewformHeckeCharacters.lean) kills every polynomial that
vanishes on `S₂(Γ_Δ(N))`. Combined with Eichler–Shimura on `V₂(J_Δ(N))`
(`TateRealization.quadratic`: `⟨p⟩ F² − T_p F + p = 0`) this turns

* `QuadSeparates` (Frobenius separation) into three Hecke identities on cusp forms
  (`quadSeparates_of_cusp`),
* `w * w = m • w`, `norm ∘ w = 0`, `complement ∘ w = 0` on the geometric Jacobian into Hecke
  identities on cusp forms (`sq_of_cusp`, `norm_mul_of_cusp`, `complement_mul_of_cusp`),

using faithfulness of the Tate module on algebraic endomorphisms. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Lemma82

open Polynomial
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.OggPort Paper60.OggPort.TateRealization
open Paper60.CMComparison Paper60.SectionThree Paper60.Forget Paper60.Forget.Blocks Paper60.Descent
open Paper60.OggHecke Paper60.OggHecke.TateComparison
open scoped TensorProduct

local notation "Qb" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "EndJ" => AddMonoid.End (JH N Δ)
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ)
local notation "Ev" => extendedAction Δ 2 ℚ_[2]

variable (N Δ) in
/-- The Tate realization of the Hecke polynomial ring. -/
theorem exists_tateEval : ∃ r : PolynomialAt N →+* Module.End ℚ_[2] V,
    (∀ j, r (MvPolynomial.X j) = Ev (generator Δ j)) ∧
    ∀ f, cuspHeckeEval N Δ ∅ f = 0 → r f = 0 := by
  obtain ⟨F, hF, hk⟩ := exists_tateHeckeEval N Δ ∅ 2 (heckeDiamondInputsHAll N Δ)
  refine ⟨(TateHeckeAlgebra N Δ ∅ 2).val.toRingHom.comp F, fun j => ?_, fun f hf => ?_⟩
  · rw [RingHom.comp_apply, hF]
    rfl
  · rw [RingHom.comp_apply, (hk f).mpr hf, map_zero]

omit [NeZero N] in
theorem eval_eq (r : PolynomialAt N →+* Module.End ℚ_[2] V)
    (hr : ∀ j, r (MvPolynomial.X j) = Ev (generator Δ j))
    {P : PolynomialAt N} {w : EndJ} (hw : Evaluates Δ P w) : r P = Ev w := by
  induction hw with
  | constant m =>
    rw [map_zsmul, map_one, Int.smul_one_eq_cast]
    exact map_intCast (r.comp MvPolynomial.C) m
  | add _ _ hu hv => rw [map_add, map_add, hu, hv]
  | step j _ hu => rw [mul_comm, map_mul, map_mul, hr, hu]

/-- Faithfulness of `V₂` on Hecke polynomials. -/
theorem eq_of_ev {u v : EndJ} (hu : ∀ I : PicModel ↥(xHFunctionFieldBar N Δ), I.fourier.Algebraic u)
    (hv : ∀ I : PicModel ↥(xHFunctionFieldBar N Δ), I.fourier.Algebraic v) (h : Ev u = Ev v) :
    u = v := by
  obtain ⟨I, -⟩ := exists_fourier_model N Δ
  have hfree : Module.Free ℤ_[2] (TateModule 2 (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N 2 Δ).2
  exact I.fourier.tate_faithful 2 (hu I) (hv I)
    (LinearMap.baseChangeHom_injective ℤ_[2] (TateModule 2 (JH N Δ)) ℚ_[2] h)

theorem algebraic_of_evaluates {P : PolynomialAt N} {w : EndJ} (hw : Evaluates Δ P w)
    (I : PicModel ↥(xHFunctionFieldBar N Δ)) : I.fourier.Algebraic w :=
  I.fourier.eval_algebraic I.all_generators hw

/-- `w * w = m • w` from the cusp-form identity `P² = m P`. -/
theorem sq_of_cusp {P : PolynomialAt N} {w : EndJ} (hw : Evaluates Δ P w) (m : ℤ)
    (h : cuspHeckeEval N Δ ∅ (P * P - MvPolynomial.C m * P) = 0) : w * w = m • w := by
  obtain ⟨r, hr, hk⟩ := exists_tateEval N Δ
  have he := eval_eq r hr hw
  apply eq_of_ev (fun I => (algebraic_of_evaluates hw I).mul (algebraic_of_evaluates hw I))
    (fun I => (algebraic_of_evaluates hw I).zsmul m)
  have h0 := hk _ h
  have hc : r (MvPolynomial.C m) = (m : Module.End ℚ_[2] V) :=
    map_intCast (r.comp MvPolynomial.C) m
  rw [map_sub, map_mul, map_mul, hc, he, sub_eq_zero] at h0
  rw [map_mul, map_zsmul, h0, zsmul_eq_mul]

/-! ### Frobenius separation from Hecke identities -/

section Prime
variable {p : ℕ}

/-- The variable `T_p`. -/
def tVar (N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) : PolynomialAt N :=
  MvPolynomial.X (.inl ⟨p, hp, hN, by simp⟩)

/-- The variable `⟨p⟩` (diamond at the unit `p mod N`). -/
def dVar (N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) : PolynomialAt N :=
  MvPolynomial.X (.inr (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hN)))

/-- `T_p² - 2p⟨p⟩ + a`: on a piece where `T_p = c`, `⟨p⟩ = s = ±1`, `a = 2ps - c²`, and
`Frob²` is a root of `X² + aX + p²`. -/
def plusFactor (N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) (a : ℤ) : PolynomialAt N :=
  tVar N hp hN ^ 2 - MvPolynomial.C (2 * (p : ℤ)) * dVar N hp hN + MvPolynomial.C a

open Paper60.Row48Hecke.Normality in
/-- **Frobenius separation from cusp-form identities.** If on `S₂(Γ_Δ(N))`
`⟨p⟩² = 1`, `T_p ∘ P = 0` and `∏_{a} (T_p² - 2p⟨p⟩ + a) ∘ (m - P) = 0`, then the evaluation `w` of
`P` is separated by Frobenius at `p` in the sense of `QuadSeparates`. -/
theorem quadSeparates_of_cusp (hp : p.Prime) (hN : ¬ p ∣ N) (hp2 : p ≠ 2)
    {P : PolynomialAt N} {w : EndJ} (hw : Evaluates Δ P w) {m : ℤ} (hm : m ≠ 0) (as : List ℤ)
    (h1 : cuspHeckeEval N Δ ∅ (dVar N hp hN ^ 2 - 1) = 0)
    (h2 : cuspHeckeEval N Δ ∅ (tVar N hp hN * P) = 0)
    (h3 : cuspHeckeEval N Δ ∅
      ((as.map (plusFactor N hp hN)).prod * (MvPolynomial.C m - P)) = 0) :
    QuadSeparates N Δ w m p as := by
  obtain ⟨r, hr, hk⟩ := exists_tateEval N Δ
  have he := eval_eq r hr hw
  obtain ⟨A, σ, hA, hσ⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p, hp⟩
  let F := frob N Δ 2 σ
  let H := r (tVar N hp hN)
  let D := r (dVar N hp hN)
  let e := Ev w
  have hH : H = op N Δ 2 (CohCarrier.Gen.T p hp (by simp) hN) := hr _
  have hD : D = op N Δ 2 (CohCarrier.Gen.dia
      (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hN))) := hr _
  have ES : D * F ^ 2 - H * F + (p : Module.End ℚ_[2] V) = 0 := by
    rw [hH, hD]
    exact quadratic N Δ 2 σ hp hN hp2 A hA hσ
  have hFH : Commute F H := by rw [hH]; exact frob_commutes N Δ 2 σ _
  have hFD : Commute F D := by rw [hD]; exact frob_commutes N Δ 2 σ _
  have hHD : Commute H D := (Commute.all _ _).map r
  have hD2 : D ^ 2 = 1 := by
    have := hk _ h1
    rwa [map_sub, map_pow, map_one, sub_eq_zero] at this
  have hHe0 : H * e = 0 := by
    have := hk _ h2
    rwa [map_mul, he] at this
  have hc (a : ℤ) : r (MvPolynomial.C a) = (a : Module.End ℚ_[2] V) :=
    map_intCast (r.comp MvPolynomial.C) a
  let Y : Module.End ℚ_[2] V := r (as.map (plusFactor N hp hN)).prod
  have hY : Y * ((m : Module.End ℚ_[2] V) - e) = 0 := by
    have := hk _ h3
    rwa [map_mul, map_sub, he, hc] at this
  -- the commutative algebra generated by F, H, D
  let _ : CommRing (commAlg F H D) := commAlgCommRing hFH hFD hHD
  let g : commAlg F H D := ⟨F, mem_commAlg (by simp)⟩
  let h : commAlg F H D := ⟨H, mem_commAlg (by simp)⟩
  let d : commAlg F H D := ⟨D, mem_commAlg (by simp)⟩
  have eS : d * g ^ 2 - h * g + (p : commAlg F H D) = 0 := Subtype.ext ES
  have eD : d ^ 2 = 1 := Subtype.ext hD2
  have hfac (a : ℤ) : aeval (g ^ 2) (quadT ℚ_[2] p a) =
      (h ^ 2 - (2 * (p : ℤ) : commAlg F H D) * d + (a : commAlg F H D)) * g ^ 2 := by
    simp only [quadT, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
    simp only [← Algebra.algebraMap_eq_smul_one, map_intCast, map_natCast]
    push_cast
    linear_combination (d * g ^ 2 + h * g + (p : commAlg F H D)) * eS - g ^ 4 * eD
  have hprod : ∀ bs : List ℤ, aeval (g ^ 2) (bs.map (quadT ℚ_[2] p)).prod =
      (bs.map fun a : ℤ => h ^ 2 - (2 * (p : ℤ) : commAlg F H D) * d + (a : commAlg F H D)).prod *
        g ^ (2 * bs.length) := by
    intro bs
    induction bs with
    | nil => simp
    | cons a bs ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hfac, ih, List.map_cons, List.prod_cons,
        List.length_cons]
      ring
  have hYc : ((as.map fun a : ℤ =>
      h ^ 2 - (2 * (p : ℤ) : commAlg F H D) * d + (a : commAlg F H D)).prod :
        Module.End ℚ_[2] V) = Y := by
    rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
    change _ = r (as.map (plusFactor N hp hN)).prod
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, plusFactor, map_add, map_sub, map_mul, map_pow, hc,
      Subalgebra.coe_val, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul,
      Subalgebra.coe_pow]
    rfl
  refine ⟨σ, fun x hx => ?_, fun x hx => ?_⟩
  · -- on `w = m`: `T_p = 0`, so `⟨p⟩ F² = -p` and `F⁴ = p²`
    have hHx : H x = 0 := by
      have h0 := LinearMap.congr_fun hHe0 x
      change H (e x) = 0 at h0
      rw [hx, map_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast hm)
    have hHFx : H (F x) = 0 := by
      change (H * F) x = 0
      rw [← hFH.eq]
      change F (H x) = 0
      rw [hHx, map_zero]
    have hES := LinearMap.congr_fun ES x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, hHFx, sub_zero,
      natCast_apply_eq_smul, LinearMap.zero_apply] at hES
    -- `D (F² x) = -p x`
    have h1' : D ((F ^ 2) x) = -((p : ℚ_[2]) • x) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_smul_eq_nsmul ℚ_[2]] at *
      exact hES
    have hDD (y : V) : D (D y) = y := by
      change (D ^ 2) y = y
      rw [hD2]
      rfl
    have hW : (F ^ 2) x = -((p : ℚ_[2]) • D x) := by
      rw [← hDD ((F ^ 2) x), h1', map_neg, map_smul]
    have hWD : Commute (F ^ 2) D := hFD.pow_left 2
    simp only [map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply]
    rw [pow_two (F ^ 2), mul_apply_eq_comp, hW, map_neg, map_smul]
    change -((p : ℚ_[2]) • (F ^ 2 * D) x) - _ = 0
    rw [hWD.eq, mul_apply_eq_comp, h1', smul_neg, neg_neg, smul_smul, ← pow_two,
      ← map_pow, Module.algebraMap_end_apply, sub_self]
  · -- on `ker w`: `∏ (T_p² - 2p⟨p⟩ + a)` kills `x`
    have hYx : Y x = 0 := by
      have h0 := LinearMap.congr_fun hY x
      change Y ((m : Module.End ℚ_[2] V) x - e x) = 0 at h0
      have hmx : (m : Module.End ℚ_[2] V) x = (m : ℚ_[2]) • x := by
        rw [← map_intCast (algebraMap ℚ_[2] (Module.End ℚ_[2] V)), Module.algebraMap_end_apply]
      rw [hx, sub_zero, hmx, map_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast hm)
    have hco : aeval (F ^ 2) (as.map (quadT ℚ_[2] p)).prod =
        ((aeval (g ^ 2) (as.map (quadT ℚ_[2] p)).prod : commAlg F H D) : Module.End ℚ_[2] V) := by
      rw [Polynomial.aeval_subalgebra_coe]
      rfl
    rw [hco, hprod as, mul_comm, Subalgebra.coe_mul, mul_apply_eq_comp, hYc, hYx, map_zero]

end Prime

/-! ### The deck norm and the complement through diamonds -/

section Deck
variable {Δ' : Subgroup (ZMod N)ˣ}

/-- For a deck group of order two generated by the diamond `⟨e₀⟩`, the norm is `1 + ⟨e₀⟩`
(pushforward along the diamond automorphism). -/
theorem norm_eq_one_add (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hc : Nat.card (Deck.group N Δ Δ') = 2)
    {e₀ : (ZMod N)ˣ} (he₀ : e₀ ∈ Δ') (hne : e₀ ∉ Δ) :
    Images.norm N Δ Δ' = 1 + move (diamondAutHBar N Δ e₀)⁻¹ := by
  have hd : (diamondAutHBar N Δ e₀)⁻¹ ∈ Deck.group N Δ Δ' :=
    (Deck.group N Δ Δ').inv_mem ((Deck.mem_group Δ' _).mpr ⟨e₀, he₀, rfl⟩)
  have hd1 : (diamondAutHBar N Δ e₀)⁻¹ ≠ 1 :=
    inv_ne_one.mpr (mt (Deck.diamond_eq_one_iff hs e₀).mp hne)
  ext x
  exact norm_two hc _ hd hd1 x

omit [NeZero N] in
theorem ev_diamond (r : PolynomialAt N →+* Module.End ℚ_[2] V)
    (hr : ∀ j, r (MvPolynomial.X j) = Ev (generator Δ j)) (e₀ : (ZMod N)ˣ) :
    r (MvPolynomial.X (.inr e₀)) = Ev (move (diamondAutHBar N Δ e₀)⁻¹) :=
  hr _

/-- `norm ∘ w = 0` from the cusp-form identity `(1 + ⟨e₀⟩) P = 0`. -/
theorem norm_mul_of_cusp (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hc : Nat.card (Deck.group N Δ Δ') = 2)
    {e₀ : (ZMod N)ˣ} (he₀ : e₀ ∈ Δ') (hne : e₀ ∉ Δ) {P : PolynomialAt N} {w : EndJ}
    (hw : Evaluates Δ P w)
    (h : cuspHeckeEval N Δ ∅ ((1 + MvPolynomial.X (.inr e₀)) * P) = 0) :
    Images.norm N Δ Δ' * w = 0 := by
  obtain ⟨r, hr, hk⟩ := exists_tateEval N Δ
  apply eq_of_ev (fun I => (Images.norm_algebraic I Δ').mul (algebraic_of_evaluates hw I))
    (fun I => I.fourier.alg_zero)
  have h0 := hk _ h
  rw [map_mul, map_add, map_one, ev_diamond r hr, eval_eq r hr hw] at h0
  rw [map_zero, map_mul, norm_eq_one_add hs hc he₀ hne, map_add, map_one]
  exact h0

/-- `complement ∘ (m₁ - w₁)(m₂ - w₂) = 0` from the cusp-form identity
`(1 - ⟨e₀⟩)(m₁ - P₁)(m₂ - P₂) = 0`. -/
theorem complement_mul_of_cusp (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hc : Nat.card (Deck.group N Δ Δ') = 2)
    {e₀ : (ZMod N)ˣ} (he₀ : e₀ ∈ Δ') (hne : e₀ ∉ Δ) {P₁ P₂ : PolynomialAt N} {w₁ w₂ : EndJ}
    (hw₁ : Evaluates Δ P₁ w₁) (hw₂ : Evaluates Δ P₂ w₂) (m₁ m₂ : ℤ)
    (h : cuspHeckeEval N Δ ∅ ((1 - MvPolynomial.X (.inr e₀)) *
      ((MvPolynomial.C m₁ - P₁) * (MvPolynomial.C m₂ - P₂))) = 0) :
    Images.complement N Δ Δ' * ((m₁ • (1 : EndJ) - w₁) * (m₂ • (1 : EndJ) - w₂)) = 0 := by
  obtain ⟨r, hr, hk⟩ := exists_tateEval N Δ
  have halg (I : PicModel ↥(xHFunctionFieldBar N Δ)) (m : ℤ) {P : PolynomialAt N} {w : EndJ}
      (hw : Evaluates Δ P w) : I.fourier.Algebraic (m • (1 : EndJ) - w) := by
    rw [sub_eq_add_neg]
    exact (I.fourier.alg_id.zsmul m).add (algebraic_of_evaluates hw I).neg
  apply eq_of_ev (fun I => (Images.complement_algebraic I Δ').mul
      ((halg I m₁ hw₁).mul (halg I m₂ hw₂)))
    (fun I => I.fourier.alg_zero)
  have hcC (a : ℤ) : r (MvPolynomial.C a) = (a : Module.End ℚ_[2] V) :=
    map_intCast (r.comp MvPolynomial.C) a
  have h0 := hk _ h
  rw [map_mul, map_sub, map_one, ev_diamond r hr, map_mul, map_sub, map_sub, hcC, hcC,
    eval_eq r hr hw₁, eval_eq r hr hw₂] at h0
  have hcm : Images.complement N Δ Δ' = 1 - move (diamondAutHBar N Δ e₀)⁻¹ := by
    ext x
    have h1 := DFunLike.congr_fun (complement_eq (Δ' := Δ') hc) x
    have h2 := DFunLike.congr_fun (norm_eq_one_add hs hc he₀ hne) x
    change Images.complement N Δ Δ' x = (2 : ℤ) • x - Images.norm N Δ Δ' x at h1
    change Images.norm N Δ Δ' x = x + move (diamondAutHBar N Δ e₀)⁻¹ x at h2
    change Images.complement N Δ Δ' x = x - move (diamondAutHBar N Δ e₀)⁻¹ x
    rw [h1, h2, two_zsmul]
    abel
  have hsm (m : ℤ) : Ev (m • (1 : EndJ)) = (m : Module.End ℚ_[2] V) := by
    rw [map_zsmul, map_one, Int.smul_one_eq_cast]
  rw [map_zero, map_mul, map_mul, map_sub, map_sub, hsm, hsm, hcm, map_sub, map_one]
  exact h0

end Deck

#print axioms quadSeparates_of_cusp
#print axioms sq_of_cusp
#print axioms norm_mul_of_cusp
#print axioms complement_mul_of_cusp

end Paper60.Lemma82
