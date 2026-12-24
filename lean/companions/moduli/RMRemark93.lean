import CheckArithmeticCuspsRational
import CheckGoodReduction
import RMRemark93Special

/-! # Remark 9.3 (`rem:momose`): the reductions of `(0ᵢ) - (0₁)` have order `21`

Manuscript `main.tex` (git `fd7834f`), Remark 9.3:

> In the treatment of $N=37$, it is claimed that the class of the divisor $(0_i)-(0_1)$ of two cusps on
> $X_{\Delta_{37}}(37)$ has order $7$ in $J_{\Delta_{37}}(37)(\Q)$. We compute that its reductions modulo
> $3,5,7,11$ and $13$ have order $21$.

The order `21` of the rational class is `Cusps37.remark93_rational` (ogg-port, Fricke labelling of the
arithmetic Fourier model), and injectivity of reduction on prime-to-`ℓ` torsion gives order `21` at
`5, 11, 13` (`Cusps37.reduction_order_at_5_11_13`, not imported here). At `3` and `7` that argument only
gives the prime-to-`ℓ` part. Here the reduction has order `21` at **every** prime `ℓ ≠ 37`, in particular
at `3` and `7`, for every valuation subring `A` of `ℚ̄` over `ℓ`:

1. The three arithmetic places `P, Q, R` above the Fourier cusp `∞` of `X₀(37)` satisfy
   `[R - P] = 5 [Q - P]` on the arithmetic Jacobian: the analytic relation
   `Yang37.target_principal .relation` is transported through the injective Picard conorm.
2. Reduction is a homomorphism sending `[v - w]` to `[r v - r w]` (`reductionQExpModL_mk`), so the same
   relation holds for the reduced places on the special function field, which has genus `4`.
3. A class of order `21` has nonzero reduction (injectivity on prime-to-`ℓ` torsion applied to `ℓ z`
   when `ℓ ∣ 21`); so the reduced places are distinct, and `RMRemark93Special.five_orders_impossible`
   (Riemann–Roch for `L(7R̄)` over `F̄_ℓ`) excludes `3 · red A = 0` and `7 · red A = 0`.
4. The rational class `(0ᵢ) - (0₁)` (`Cusps37.rationalDifference`) is `c · [Q - P]` with
   `c ∈ {±1, ±4, ±5}`, prime to `21`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.RMRemark93

open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.OggHecke Paper60.Yang37
open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups OnePoint IntermediateField

open private complexFourierDivisorConorm_single from CheckPicardCoefficientExtension

noncomputable section

local notation "Qb" => AlgebraicClosure ℚ
local notation "Pl" => AlgebraicCurve.Place Qb (xHFunctionFieldBar 37 delta37)
local notation "XX" => Analytic.Curve (gammaDelta 37 delta37)

local instance curveCompact : CompactSpace XX :=
  (gammaDelta 37 delta37).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-! ### The genus -/

theorem genus_delta37 : Analytic.genus (gammaDelta 37 delta37) = 4 := by
  let _ := (gammaDelta 37 delta37).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
  let _ := Level37.forgetful.finiteCWType_codomain
  have h := riemannHurwitz Level37.forgetful
  rw [(ramificationDegree_eq_zero_iff Level37.forgetful).mpr Level37.forgetful_unramified,
    Level37.forgetful_degree] at h
  have hY : (RiemannSurface.genus (Analytic.Curve Level37.G) : ℤ) = 2 := by
    exact_mod_cast gammaDelta37_genus
  rw [hY] at h
  change RiemannSurface.genus (Analytic.Curve Level37.H) = 4
  omega

/-! ### The three places over the cusp `∞` and the arithmetic relation -/

variable (ι : Qb →ₐ[ℚ] ℂ)

/-- The arithmetic place over the analytic cusp `downstairs ∞ i`. -/
def infPlace (i : I) : Pl :=
  cuspPlace 37 delta37 ι ((gammaDelta 37 delta37).cuspOrbitOfSL2Z (cuspMatrix .infinity i))

theorem arithmeticPoint_infPlace (i : I) :
    arithmeticPoint 37 delta37 ι (infPlace ι i) = downstairs .infinity i :=
  arithmeticPoint_cuspPlace _ _ _ _

/-- `[v - w]` as a degree-zero divisor. -/
abbrev dd (v w : Pl) : Divisor.degZero (K := Qb) (F := xHFunctionFieldBar 37 delta37) :=
  arithmeticDifference 37 delta37 v w

/-- The analytic divisor `(R - P) - 5 (Q - P)` of `Yang37.target_principal .relation`. -/
theorem relation_conorm :
    complexFourierPicardConorm ι (xHFunctionField 37 delta37)
      (intermediateFourierFieldGenerators 37 delta37)
      (Pic0.mk (dd (infPlace ι 3) (infPlace ι 0) - (5 : ℕ) • dd (infPlace ι 1) (infPlace ι 0))) =
    0 := by
  let D : WeilDivisor XX := targetDivisor .relation
  have hd : WeilDivisor.degree D = 0 := by
    simp [D, targetDivisor, markedDifference]
  have hz : analyticPicZeroMk D hd = 0 := Subtype.ext (target_principal .relation)
  have he : complexFourierPicardConorm ι (xHFunctionField 37 delta37)
      (intermediateFourierFieldGenerators 37 delta37)
      (Pic0.mk (dd (infPlace ι 3) (infPlace ι 0) - (5 : ℕ) • dd (infPlace ι 1) (infPlace ι 0))) =
      analyticToNativePic0Equiv (analyticFourierEquiv 37 delta37) (downstairs .infinity 0)
        (analyticPicZeroMk D hd) := by
    rw [complexFourierPicardConorm_mk, analyticToNativePic0Equiv_mk]
    congr 1
    apply Subtype.ext
    change complexFourierDivisorConorm ι (xHFunctionField 37 delta37)
        (intermediateFourierFieldGenerators 37 delta37)
        ((Finsupp.single (infPlace ι 3) 1 - Finsupp.single (infPlace ι 0) 1) -
          (5 : ℕ) • (Finsupp.single (infPlace ι 1) 1 - Finsupp.single (infPlace ι 0) 1)) =
      WeilDivisor.pushforward (analyticToNativePlaceEquiv (analyticFourierEquiv 37 delta37))
        ((WeilDivisor.ofPoint (downstairs .infinity 3) - WeilDivisor.ofPoint (downstairs .infinity 0)) -
          (5 : ℕ) • (WeilDivisor.ofPoint (downstairs .infinity 1) -
            WeilDivisor.ofPoint (downstairs .infinity 0)))
    rw [map_sub, map_nsmul, map_sub, map_sub, complexFourierDivisorConorm_single,
      complexFourierDivisorConorm_single, complexFourierDivisorConorm_single,
      map_sub, map_nsmul, map_sub, map_sub, WeilDivisor.pushforward_ofPoint,
      WeilDivisor.pushforward_ofPoint, WeilDivisor.pushforward_ofPoint,
      ← arithmeticPoint_infPlace ι 3, ← arithmeticPoint_infPlace ι 0, ← arithmeticPoint_infPlace ι 1,
      arithmeticPoint_spec, arithmeticPoint_spec, arithmeticPoint_spec]
    rfl
  rw [he, hz, map_zero]

/-- **The arithmetic relation `[R - P] = 5 [Q - P]`** for `P, Q, R` over `downstairs ∞ 0, 1, 3`. -/
theorem relation_arith :
    Pic0.mk (dd (infPlace ι 3) (infPlace ι 0)) = (5 : ℕ) • Pic0.mk (dd (infPlace ι 1) (infPlace ι 0)) := by
  have h := complexFourierPicardConorm_injective ι (xHFunctionField 37 delta37)
    (intermediateFourierFieldGenerators 37 delta37)
    ((relation_conorm ι).trans (map_zero _).symm)
  rw [← mkH_apply, map_sub, map_nsmul, mkH_apply, mkH_apply, sub_eq_zero] at h
  exact h

theorem infPlace_above (i : I) (hi : i = 0 ∨ i = 1 ∨ i = 3) :
    Cusps37.Above (infPlace ι i) (fourierInfinity 37 ⊤ ι) := by
  rw [Cusps37.above_iff ι, arithmeticPoint_infPlace, arithmeticPoint_fourierInfinity]
  exact (downstairs_fibre .infinity _).mpr (by rcases hi with rfl | rfl | rfl <;> simp)

theorem infPlace_ne : infPlace ι 0 ≠ infPlace ι 1 ∧ infPlace ι 0 ≠ infPlace ι 3 ∧
    infPlace ι 1 ≠ infPlace ι 3 := by
  obtain ⟨h1, h2, h3⟩ := downstairs_distinct .infinity
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_⟩ <;>
  · rw [← arithmeticPoint_infPlace ι, ← arithmeticPoint_infPlace ι, h]

/-- `A = [Q - P]` has order `21` on the arithmetic Jacobian. -/
theorem order_A : addOrderOf (Pic0.mk (dd (infPlace ι 1) (infPlace ι 0))) = 21 :=
  Cusps37.remark93 (fourierInfinity 37 ⊤ ι)
    ((isArithmeticCusp_iff 37 ⊤ ι _).mpr ⟨_, arithmeticPoint_fourierInfinity _ _ _⟩)
    _ _ (infPlace_above ι 1 (by simp)) (infPlace_above ι 0 (by simp)) (infPlace_ne ι).1.symm

/-! ### Reduction -/

section Reduction

variable {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 37) (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ)

local notation "kA" => IsLocalRing.ResidueField A
local notation "FF" => qExpFunctionFieldC kA (CohCarrier.GammaH 37 delta37)

/-- The reduction map `J(ℚ̄) → J(F̄_ℓ)` of the FLT companion (`reductionQExpModL`) on `JH 37 Δ₃₇`. -/
def redH : JH 37 delta37 →+ Pic0 kA FF :=
  reductionQExpModL A (CohCarrier.GammaH 37 delta37)

include hℓ hA in
/-- A class of order `21` has nonzero reduction at every prime `ℓ ≠ 37`. -/
theorem red_ne_zero (z : JH 37 delta37) (hz : addOrderOf z = 21) : redH A z ≠ 0 := by
  have hp : ℓ.Prime := Fact.out
  intro h0
  have hinj := Paper60.OggAudit.reductionQExpModL_gammaH_injOn_nsmul_eq_zero 37 delta37 hℓ A hA
  by_cases h21 : ℓ ∣ 21
  · -- `ℓ = 3` or `ℓ = 7`: use `ℓ z`, of order `21 / ℓ`
    have hl : ℓ = 3 ∨ ℓ = 7 := by
      have : ℓ ≤ 21 := Nat.le_of_dvd (by norm_num) h21
      interval_cases ℓ <;> first | (left; rfl) | (right; rfl) | (exfalso; revert h21 hp; decide)
    have hm : ¬ ℓ ∣ 21 / ℓ := by rcases hl with rfl | rfl <;> decide
    have hz1 : (21 / ℓ) • (ℓ • z) = 0 := by
      rw [smul_smul, Nat.div_mul_cancel h21, ← hz, addOrderOf_nsmul_eq_zero]
    have hz0 : (21 / ℓ) • (0 : JH 37 delta37) = 0 := smul_zero _
    have hr : redH A (ℓ • z) = redH A 0 := by rw [map_nsmul, h0, smul_zero, map_zero]
    have heq : ℓ • z = 0 := hinj (21 / ℓ) hm hz1 hz0 hr
    have hlt : addOrderOf z ∣ ℓ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr heq
    rw [hz] at hlt
    have := Nat.le_of_dvd hp.pos hlt
    rcases hl with rfl | rfl <;> omega
  · have hz1 : (21 : ℕ) • z = 0 := by rw [← hz, addOrderOf_nsmul_eq_zero]
    have hz0 : (21 : ℕ) • (0 : JH 37 delta37) = 0 := smul_zero _
    have hr : redH A z = redH A 0 := by rw [h0, map_zero]
    have heq : z = 0 := hinj 21 h21 hz1 hz0 hr
    rw [heq, addOrderOf_zero] at hz
    omega

theorem mapDomain_single_sub {α β : Type*} (f : α → β) (v w : α) :
    Finsupp.mapDomain f (Finsupp.single v (1 : ℤ) - Finsupp.single w 1) =
      Finsupp.single (f v) 1 - Finsupp.single (f w) 1 := by
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

theorem redH_mk (h : ReductionInputsQExpModL A (CohCarrier.GammaH 37 delta37)) (v w : Pl) :
    redH A (Pic0.mk (dd v w)) =
      Pic0.mk (laurentReductionDegZero (placeReductionQExpModL h)
        (isPlaceReductionQExpModL_placeReductionQExpModL h).1 (dd v w)) :=
  reductionQExpModL_mk h (dd v w)

theorem coe_red_dd (h : ReductionInputsQExpModL A (CohCarrier.GammaH 37 delta37)) (v w : Pl) :
    ((laurentReductionDegZero (placeReductionQExpModL h)
        (isPlaceReductionQExpModL_placeReductionQExpModL h).1 (dd v w) :
        AlgebraicCurve.Divisor kA FF)) =
      Finsupp.single (placeReductionQExpModL h v) 1 - Finsupp.single (placeReductionQExpModL h w) 1 := by
  rw [coe_laurentReductionDegZero]
  exact mapDomain_single_sub _ v w

include hℓ hA in
/-- **The reduction of `A = [Q - P]` has order `21` at every prime `ℓ ≠ 37`.** -/
theorem order_red_A : addOrderOf (redH A (Pic0.mk (dd (infPlace ι 1) (infPlace ι 0)))) = 21 := by
  have hp : ℓ.Prime := Fact.out
  have : CharP kA ℓ := A.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed kA := A.isAlgClosed_residueField
  obtain ⟨hx, h⟩ := exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
    37 delta37 hℓ A hA
  let r := placeReductionQExpModL h
  let hdeg := (isPlaceReductionQExpModL_placeReductionQExpModL h).1
  let P := infPlace ι 0
  let Q := infPlace ι 1
  let R := infPlace ι 3
  have hA21 := order_A ι
  let dQP := laurentReductionDegZero r hdeg (dd Q P)
  let dRP := laurentReductionDegZero r hdeg (dd R P)
  have hredQP : redH A (Pic0.mk (dd Q P)) = Pic0.mk dQP := redH_mk A h Q P
  have hredRP : redH A (Pic0.mk (dd R P)) = Pic0.mk dRP := redH_mk A h R P
  have hrel : Pic0.mk dRP = (5 : ℕ) • Pic0.mk dQP := by
    rw [← hredRP, ← hredQP, ← map_nsmul]
    exact congrArg (redH A) (relation_arith ι)
  set a := redH A (Pic0.mk (dd Q P)) with ha
  -- `21 a = 0`, and `a`, `4 a`, `5 a` are nonzero
  have h21 : (21 : ℕ) • a = 0 := by
    rw [ha, ← map_nsmul]
    change redH A ((21 : ℕ) • Pic0.mk (dd (infPlace ι 1) (infPlace ι 0))) = 0
    rw [← hA21, addOrderOf_nsmul_eq_zero, map_zero]
  have hne (c : ℕ) (hc : Nat.Coprime c 21) : c • a ≠ 0 := by
    rw [ha, ← map_nsmul]
    apply red_ne_zero hℓ A hA
    rw [addOrderOf_nsmul' _ (by rintro rfl; norm_num at hc)]
    change addOrderOf (Pic0.mk (dd (infPlace ι 1) (infPlace ι 0))) / _ = 21
    rw [hA21, Nat.Coprime.gcd_eq_one hc.symm, Nat.div_one]
  have ha0 : a ≠ 0 := by simpa using hne 1 (by norm_num)
  have ha4 : (4 : ℕ) • a ≠ 0 := hne 4 (by norm_num)
  have ha5 : (5 : ℕ) • a ≠ 0 := hne 5 (by norm_num)
  have hcQP := coe_red_dd A h Q P
  have hcRP := coe_red_dd A h R P
  -- the reduced places are distinct
  have hPQ : r P ≠ r Q := by
    intro he
    apply ha0
    rw [hredQP]
    have : dQP = 0 := Subtype.ext (by
      change (dQP : AlgebraicCurve.Divisor kA FF) = 0
      rw [hcQP]
      change Finsupp.single (r Q) 1 - Finsupp.single (r P) 1 = 0
      rw [he, sub_self])
    rw [this]
    rfl
  have hPR : r P ≠ r R := by
    intro he
    apply ha5
    have : dRP = 0 := Subtype.ext (by
      change (dRP : AlgebraicCurve.Divisor kA FF) = 0
      rw [hcRP]
      change Finsupp.single (r R) 1 - Finsupp.single (r P) 1 = 0
      rw [he, sub_self])
    rw [hredQP, ← hrel, this]
    rfl
  have hQR : r Q ≠ r R := by
    intro he
    apply ha4
    have e : dRP = dQP := Subtype.ext (by
      change (dRP : AlgebraicCurve.Divisor kA FF) = dQP
      rw [hcQP, hcRP]
      change Finsupp.single (r R) 1 - Finsupp.single (r P) 1 =
        Finsupp.single (r Q) 1 - Finsupp.single (r P) 1
      rw [he])
    have : (5 : ℕ) • Pic0.mk dQP - Pic0.mk dQP = 0 := by rw [← hrel, e, sub_self]
    rw [hredQP, ← this]
    abel
  -- conclude
  have hdvd : addOrderOf a ∣ 21 := addOrderOf_dvd_of_nsmul_eq_zero h21
  by_contra hno
  have hsmall : (3 : ℕ) • Pic0.mk dQP = 0 ∨ (7 : ℕ) • Pic0.mk dQP = 0 := by
    rw [← hredQP]
    have hdiv : addOrderOf a ∈ Nat.divisors 21 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
    have hcases : addOrderOf a = 1 ∨ addOrderOf a = 3 ∨ addOrderOf a = 7 := by
      have : Nat.divisors 21 = {1, 3, 7, 21} := by decide
      rw [this] at hdiv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
      omega
    rcases hcases with h1 | h3 | h7
    · left
      rw [AddMonoid.addOrderOf_eq_one_iff.mp h1, smul_zero]
    · left
      rw [← h3, addOrderOf_nsmul_eq_zero]
    · right
      rw [← h7, addOrderOf_nsmul_eq_zero]
  have hx' : ∃ x : FF, Transcendental kA x ∧ FiniteDimensional kA⟮x⟯ FF := hx
  have hg : genusFF kA FF = 4 := by
    change genusFF kA (xHFunctionFieldC kA 37 delta37) = 4
    rw [genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd 37 delta37 hℓ,
      Specialization.genusFF_eq_analyticGenus, genus_delta37]
  exact five_orders_impossible hx' hg (r P) (r Q) (r R) hPQ hPR hQR dQP dRP hcQP hcRP
    hrel hsmall

end Reduction

/-! ### The labelled cusps `(0ᵢ)` and the final statement -/

theorem zeroPlace_cases (x : Cusps37.ZeroFibre) :
    Cusps37.zeroPlace ι x = infPlace ι 0 ∨ Cusps37.zeroPlace ι x = infPlace ι 1 ∨
      Cusps37.zeroPlace ι x = infPlace ι 3 := by
  have h := (Cusps37.above_iff ι _ _).mp (Cusps37.zeroPlace_above ι x)
  rw [arithmeticPoint_fourierInfinity] at h
  have h' := (downstairs_fibre .infinity _).mp h
  have key (i : I) (hi : arithmeticPoint 37 delta37 ι (Cusps37.zeroPlace ι x) = downstairs .infinity i) :
      Cusps37.zeroPlace ι x = infPlace ι i :=
    arithmeticPoint_injective 37 delta37 ι (hi.trans (arithmeticPoint_infPlace ι i).symm)
  rcases h' with h0 | h1 | h3
  · exact .inl (key 0 h0)
  · exact .inr (.inl (key 1 h1))
  · exact .inr (.inr (key 3 h3))

theorem dd_swap (v w : Pl) : dd w v = -dd v w :=
  Subtype.ext (by
    change Finsupp.single w (1 : ℤ) - Finsupp.single v 1 = -(Finsupp.single v 1 - Finsupp.single w 1)
    abel)

theorem dd_trans (u v w : Pl) : dd u w = dd u v + dd v w :=
  Subtype.ext (by
    change Finsupp.single u (1 : ℤ) - Finsupp.single w 1 =
      (Finsupp.single u 1 - Finsupp.single v 1) + (Finsupp.single v 1 - Finsupp.single w 1)
    abel)

section Final

variable {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 37) (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ)

include hℓ hA in
theorem order_red_multiple (c : ℕ) (hc : Nat.Coprime c 21) (s : Bool) :
    addOrderOf (redH A ((if s then -1 else 1 : ℤ) • (c • Pic0.mk (dd (infPlace ι 1) (infPlace ι 0))))) =
      21 := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have h : addOrderOf (redH A (c • Pic0.mk (dd (infPlace ι 1) (infPlace ι 0)))) = 21 := by
    rw [map_nsmul, addOrderOf_nsmul' _ hc0, order_red_A ι hℓ A hA, Nat.Coprime.gcd_eq_one hc.symm,
      Nat.div_one]
  cases s
  · simpa using h
  · simpa [map_neg, addOrderOf_neg] using h

include hℓ hA in
/-- **The reduction of any difference of two distinct places over the cusp `∞` has order `21`.** -/
theorem order_red_dd (i j : I) (hi : i = 0 ∨ i = 1 ∨ i = 3) (hj : j = 0 ∨ j = 1 ∨ j = 3)
    (hij : infPlace ι i ≠ infPlace ι j) :
    addOrderOf (redH A (Pic0.mk (dd (infPlace ι i) (infPlace ι j)))) = 21 := by
  have hrel := relation_arith ι
  have mk_add (d e : Divisor.degZero (K := Qb) (F := xHFunctionFieldBar 37 delta37)) :
      Pic0.mk (d + e) = Pic0.mk d + Pic0.mk e := Pic0.mk_add d e
  have mk_neg (d : Divisor.degZero (K := Qb) (F := xHFunctionFieldBar 37 delta37)) :
      Pic0.mk (-d) = -Pic0.mk d := by
    rw [← mkH_apply, map_neg, mkH_apply]
  set a := Pic0.mk (dd (infPlace ι 1) (infPlace ι 0)) with ha
  have o1 := order_red_multiple ι hℓ A hA 1 (by norm_num)
  have o4 := order_red_multiple ι hℓ A hA 4 (by norm_num)
  have o5 := order_red_multiple ι hℓ A hA 5 (by norm_num)
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · -- [P - Q] = -A
    have e : Pic0.mk (dd (infPlace ι 0) (infPlace ι 1)) = (-1 : ℤ) • ((1 : ℕ) • a) := by
      rw [dd_swap, mk_neg, ← ha]; simp
    rw [e]; exact o1 true
  · -- [P - R] = -5A
    have e : Pic0.mk (dd (infPlace ι 0) (infPlace ι 3)) = (-1 : ℤ) • ((5 : ℕ) • a) := by
      rw [dd_swap, mk_neg, hrel]; simp
    rw [e]; exact o5 true
  · -- [Q - P] = A
    have e : Pic0.mk (dd (infPlace ι 1) (infPlace ι 0)) = (1 : ℤ) • ((1 : ℕ) • a) := by
      rw [← ha]; simp
    rw [e]; exact o1 false
  · exact absurd rfl hij
  · -- [Q - R] = [Q - P] + [P - R] = A - 5A = -4A
    have e : Pic0.mk (dd (infPlace ι 1) (infPlace ι 3)) = (-1 : ℤ) • ((4 : ℕ) • a) := by
      rw [dd_trans _ (infPlace ι 0), mk_add, dd_swap (infPlace ι 3), mk_neg, hrel, ← ha]
      simp only [neg_one_smul]
      abel
    rw [e]; exact o4 true
  · -- [R - P] = 5A
    have e : Pic0.mk (dd (infPlace ι 3) (infPlace ι 0)) = (1 : ℤ) • ((5 : ℕ) • a) := by
      rw [hrel]; simp
    rw [e]; exact o5 false
  · -- [R - Q] = [R - P] + [P - Q] = 5A - A = 4A
    have e : Pic0.mk (dd (infPlace ι 3) (infPlace ι 1)) = (1 : ℤ) • ((4 : ℕ) • a) := by
      rw [dd_trans _ (infPlace ι 0), mk_add, dd_swap (infPlace ι 1), mk_neg, hrel, ← ha]
      simp only [one_smul]
      abel
    rw [e]; exact o4 false
  · exact absurd rfl hij

include hℓ hA in
/-- **Remark 9.3, reductions.** For distinct `x, y` in the zero fibre (the cusps `0ᵢ`), the rational
class `(0ᵢ) - (0ⱼ)` (`Cusps37.rationalDifference`) has reduction of order exactly `21` at every prime
`ℓ ≠ 37`, for every valuation subring `A` of `ℚ̄` lying over `ℓ`. -/
theorem remark93_reduction (x y : Cusps37.ZeroFibre) (hne : x ≠ y) :
    addOrderOf (reductionQExpModL A (CohCarrier.GammaH 37 delta37)
      (Cusps37.rationalDifference ι x y : JH 37 delta37)) = 21 := by
  change addOrderOf (redH A (Pic0.mk (dd (Cusps37.zeroPlace ι x) (Cusps37.zeroPlace ι y)))) = 21
  have hxy : Cusps37.zeroPlace ι x ≠ Cusps37.zeroPlace ι y := (Cusps37.zeroPlace_injective ι).ne hne
  rcases zeroPlace_cases ι x with hx | hx | hx <;> rcases zeroPlace_cases ι y with hy | hy | hy <;>
    rw [hx, hy] at hxy ⊢ <;>
    exact order_red_dd ι hℓ A hA _ _ (by simp) (by simp) hxy

end Final

/-- **Remark 9.3 at the primes `3, 5, 7, 11, 13`** of the manuscript. -/
theorem remark93_reduction_3_5_7_11_13 (x y : Cusps37.ZeroFibre) (hne : x ≠ y)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 11 ∨ ℓ = 13)
    (A : ValuationSubring Qb) (hA : A.LiesOverPrime ℓ) :
    addOrderOf (reductionQExpModL A (CohCarrier.GammaH 37 delta37)
      (Cusps37.rationalDifference ι x y : JH 37 delta37)) = 21 :=
  remark93_reduction ι (by rcases hℓ with rfl | rfl | rfl | rfl | rfl <;> decide) A hA x y hne

/-- The rational class itself has order `21` (`Cusps37.remark93_rational`, restated). -/
theorem remark93_rational_order (x y : Cusps37.ZeroFibre) (hne : x ≠ y) :
    addOrderOf (Cusps37.rationalDifference ι x y) = 21 :=
  Cusps37.remark93_rational ι x y hne

end

end Paper60.RMRemark93

#print axioms Paper60.RMRemark93.genus_delta37
#print axioms Paper60.RMRemark93.relation_arith
#print axioms Paper60.RMRemark93.red_ne_zero
#print axioms Paper60.RMRemark93.order_red_A
#print axioms Paper60.RMRemark93.order_red_dd
#print axioms Paper60.RMRemark93.remark93_reduction
#print axioms Paper60.RMRemark93.remark93_reduction_3_5_7_11_13
#print axioms Paper60.RMRemark93.remark93_rational_order
