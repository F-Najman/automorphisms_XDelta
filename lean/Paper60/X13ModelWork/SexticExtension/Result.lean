import Paper60.X13ModelWork.CuspDivisor.Result
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.KummerPolynomial

/-!
# The sextic `f₁₃` is not a square in `ℂ(X)` (stage `SexticExtension`, parent P12)

`f₁₃ = x⁶ − 2x⁵ + x⁴ − 2x³ + 6x² − 4x + 1` (`SmallX1Models.f13Poly`).

* **Valuation argument** (`not_isSquare_ratFunc_of_separable`). Suppose a separable `f` has a
  root `a ∈ K` and `f = (p/q)²` in `K(X)`. Then `f q² = p²` in `K[X]`. Comparing root
  multiplicities at `a` gives `1 + 2·ord_a q = 2·ord_a p`, which is impossible.
* `f₁₃` is separable (`SmallX1Models.f13Poly_separable`) and has degree 6, so it has a root
  over any algebraically closed field.
* **Transport.** For transcendental `x` we have `K⟮x⟯ ≅ K(X)` (Mathlib's
  `RatFunc.algEquivOfTranscendental`). So `f(x)` is not a square in `K⟮x⟯`, and `T² − f(x)` is
  irreducible over `K⟮x⟯` (Kummer, `p = 2`). That polynomial is the minimal polynomial of any
  `y` with `y² = f(x)`, so `[K⟮x⟯⟮y⟯ : K⟮x⟯] = 2`.
* **Modular coordinates.** `xMero` has a pole at the cusp `∞` (CuspDivisor), so it is
  nonconstant and hence transcendental over `ℂ`. CompactDescent gives `yMero² = f₁₃(xMero)`.
-/

namespace Paper60.X13ModelWork.SexticExtension

open Polynomial IntermediateField
open Paper60.IndependentWork

noncomputable section

/-! ## 1. Valuation at a simple root -/

/-- A separable polynomial with a root `a` in the base field is not a square in `K(X)`:
the valuation at `a` is `1` on the left and even on the right. -/
theorem not_isSquare_ratFunc_of_separable {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable) {a : K} (ha : f.IsRoot a) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) f) := by
  classical
  rintro ⟨r, hr⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  have hd : r.denom ≠ 0 := r.denom_ne_zero
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have key : f * r.denom ^ 2 = r.num ^ 2 := by
    apply hinj
    have h1 := r.num_div_denom
    have hd' : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by
      simpa using (map_ne_zero_iff _ hinj).2 hd
    have hrD : r * algebraMap K[X] (RatFunc K) r.denom = algebraMap K[X] (RatFunc K) r.num := by
      nth_rewrite 1 [← h1]
      exact div_mul_cancel₀ _ hd'
    rw [map_mul, map_pow, map_pow, hr, ← hrD]
    ring
  have hfd : f * r.denom ^ 2 ≠ 0 := mul_ne_zero hf0 (pow_ne_zero _ hd)
  have hn : r.num ^ 2 ≠ 0 := key ▸ hfd
  have m1 := rootMultiplicity_mul (x := a) hfd
  have m2 := rootMultiplicity_mul (x := a) (show r.num * r.num ≠ 0 by rwa [← sq])
  have m3 := rootMultiplicity_mul (x := a) (show r.denom * r.denom ≠ 0 by
    rw [← sq]; exact pow_ne_zero _ hd)
  have hle := rootMultiplicity_le_one_of_separable hf a
  have hpos := (rootMultiplicity_pos hf0).2 ha
  rw [key, sq] at m1
  rw [sq] at m1
  rw [m2, m3] at m1
  omega

/-! ## 2. The sextic `f₁₃` -/

theorem natDegree_f13Poly {K : Type*} [Field K] : (SmallX1Models.f13Poly K).natDegree = 6 := by
  unfold SmallX1Models.f13Poly; compute_degree!

theorem exists_root_f13Poly {K : Type*} [Field K] [IsAlgClosed K] :
    ∃ a : K, (SmallX1Models.f13Poly K).IsRoot a :=
  IsAlgClosed.exists_root _ (by
    rw [degree_eq_natDegree (by intro h; simpa [h] using (natDegree_f13Poly (K := K)))]
    rw [natDegree_f13Poly]; decide)

/-- `f₁₃` is not a square in `K(X)` for `K` algebraically closed of characteristic not `2, 13`. -/
theorem f13_not_isSquare_ratFunc {K : Type*} [Field K] [IsAlgClosed K] (h : (104 : K) ≠ 0) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) (SmallX1Models.f13Poly K)) := by
  obtain ⟨a, ha⟩ := exists_root_f13Poly (K := K)
  exact not_isSquare_ratFunc_of_separable (SmallX1Models.f13Poly_separable h) ha

theorem f13_not_isSquare_ratFunc_complex :
    ¬ IsSquare (algebraMap ℂ[X] (RatFunc ℂ) (SmallX1Models.f13Poly ℂ)) :=
  f13_not_isSquare_ratFunc (by norm_num)

/-! ## 3. Square roots over a simple transcendental extension `K⟮x⟯ ≅ K(X)` -/

section Extension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Over an algebraically closed field, every nonconstant element is transcendental. -/
theorem transcendental_of_notMem_range [IsAlgClosed K] {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) : Transcendental K x := by
  intro halg
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 (natDegree_eq_of_degree_eq_some hdeg)
  exact hx ⟨c, hc⟩

/-- The embedding `K(X) → L`, `X ↦ x`, for transcendental `x`. Its range is `K⟮x⟯`. -/
def ratFuncEmb (x : L) (hx : Transcendental K x) : RatFunc K →ₐ[K] L :=
  (K⟮x⟯.val).comp (RatFunc.algEquivOfTranscendental x hx : RatFunc K →ₐ[K] K⟮x⟯)

theorem ratFuncEmb_X {x : L} (hx : Transcendental K x) : ratFuncEmb x hx RatFunc.X = x := by
  simp [ratFuncEmb]

theorem ratFuncEmb_algebraMap {x : L} (hx : Transcendental K x) (g : K[X]) :
    ratFuncEmb x hx (algebraMap K[X] (RatFunc K) g) = aeval x g := by
  simp [ratFuncEmb]

theorem ratFuncEmb_injective {x : L} (hx : Transcendental K x) :
    Function.Injective (ratFuncEmb x hx) :=
  (ratFuncEmb x hx).toRingHom.injective

theorem mem_range_ratFuncEmb_iff {x : L} (hx : Transcendental K x) (z : L) :
    (∃ r, ratFuncEmb x hx r = z) ↔ z ∈ K⟮x⟯ := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ((RatFunc.algEquivOfTranscendental x hx) r).2
  · intro hz
    exact ⟨(RatFunc.algEquivOfTranscendental x hx).symm ⟨z, hz⟩, by simp [ratFuncEmb]⟩

/-- Transport of a non-square from `K(X)` to `K⟮x⟯`. -/
theorem not_isSquare_aeval_gen {f : K[X]} (hf : ¬ IsSquare (algebraMap K[X] (RatFunc K) f))
    {x : L} (hx : Transcendental K x) : ¬ IsSquare (aeval (AdjoinSimple.gen K x) f) := by
  rintro ⟨z, hz⟩
  apply hf
  refine ⟨(RatFunc.algEquivOfTranscendental x hx).symm z, ?_⟩
  rw [← map_mul, ← hz, RatFunc.algEquivOfTranscendental_symm_aeval]

/-- No element of `K⟮x⟯` squares to `f(x)`. -/
theorem sq_ne_aeval_of_mem {f : K[X]} (hf : ¬ IsSquare (algebraMap K[X] (RatFunc K) f))
    {x : L} (hx : Transcendental K x) {z : L} (hz : z ∈ K⟮x⟯) : z ^ 2 ≠ aeval x f := by
  intro h
  apply not_isSquare_aeval_gen hf hx
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  simp [← h, sq]

/-- If `y² = f(x)` then `y ∉ K⟮x⟯`. -/
theorem notMem_adjoin_of_sq_eq {f : K[X]} (hf : ¬ IsSquare (algebraMap K[X] (RatFunc K) f))
    {x : L} (hx : Transcendental K x) {y : L} (hy : y ^ 2 = aeval x f) : y ∉ K⟮x⟯ :=
  fun hmem ↦ sq_ne_aeval_of_mem hf hx hmem hy

theorem aeval_sqrtPoly {f : K[X]} {x y : L} (hy : y ^ 2 = aeval x f) :
    aeval y (X ^ 2 - C (aeval (AdjoinSimple.gen K x) f)) = 0 := by
  simp [hy, AdjoinSimple.coe_aeval_gen_apply]

/-- The minimal polynomial of `y` over `K⟮x⟯` is `T² − f(x)`. -/
theorem minpoly_eq_of_sq_eq {f : K[X]} (hf : ¬ IsSquare (algebraMap K[X] (RatFunc K) f))
    {x : L} (hx : Transcendental K x) {y : L} (hy : y ^ 2 = aeval x f) :
    minpoly K⟮x⟯ y = X ^ 2 - C (aeval (AdjoinSimple.gen K x) f) := by
  refine (minpoly.eq_of_irreducible_of_monic ?_ (aeval_sqrtPoly hy)
    (monic_X_pow_sub_C _ two_ne_zero)).symm
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  exact not_isSquare_aeval_gen hf hx ⟨b, by rw [← hb, sq]⟩

theorem isIntegral_of_sq_eq {f : K[X]} {x y : L} (hy : y ^ 2 = aeval x f) :
    IsIntegral K⟮x⟯ y :=
  ⟨_, monic_X_pow_sub_C _ two_ne_zero, by rw [← aeval_def]; exact aeval_sqrtPoly hy⟩

/-- **Degree two.** `[K⟮x⟯⟮y⟯ : K⟮x⟯] = 2`. -/
theorem finrank_adjoin_of_sq_eq {f : K[X]} (hf : ¬ IsSquare (algebraMap K[X] (RatFunc K) f))
    {x : L} (hx : Transcendental K x) {y : L} (hy : y ^ 2 = aeval x f) :
    Module.finrank K⟮x⟯ K⟮x⟯⟮y⟯ = 2 := by
  rw [adjoin.finrank (isIntegral_of_sq_eq hy), minpoly_eq_of_sq_eq hf hx hy,
    natDegree_X_pow_sub_C]

/-- The whole package for an arbitrary non-square `f` and transcendental `x`. -/
theorem sqrt_extension {f : K[X]} (hf : ¬ IsSquare (algebraMap K[X] (RatFunc K) f))
    {x : L} (hx : Transcendental K x) {y : L} (hy : y ^ 2 = aeval x f) :
    y ∉ K⟮x⟯ ∧ (∀ r : RatFunc K, ratFuncEmb x hx r ≠ y) ∧
    minpoly K⟮x⟯ y = X ^ 2 - C (aeval (AdjoinSimple.gen K x) f) ∧
    Module.finrank K⟮x⟯ K⟮x⟯⟮y⟯ = 2 ∧
    K⟮x⟯⟮y⟯.restrictScalars K = K⟮x, y⟯ :=
  ⟨notMem_adjoin_of_sq_eq hf hx hy,
    fun r hr ↦ notMem_adjoin_of_sq_eq hf hx hy ((mem_range_ratFuncEmb_iff hx y).1 ⟨r, hr⟩),
    minpoly_eq_of_sq_eq hf hx hy, finrank_adjoin_of_sq_eq hf hx hy,
    adjoin_simple_adjoin_simple K x y⟩

/-- **The `f₁₃` case**, for `K` algebraically closed with `104 ≠ 0` and any nonconstant `x`
with a square root `y` of `f₁₃(x)` in `L`. -/
theorem f13_sqrt_extension [IsAlgClosed K] (h104 : (104 : K) ≠ 0) {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) {y : L}
    (hy : y ^ 2 = aeval x (SmallX1Models.f13Poly K)) :
    y ∉ K⟮x⟯ ∧ (∀ r : RatFunc K, ratFuncEmb x (transcendental_of_notMem_range hx) r ≠ y) ∧
    minpoly K⟮x⟯ y = X ^ 2 - C (aeval (AdjoinSimple.gen K x) (SmallX1Models.f13Poly K)) ∧
    Module.finrank K⟮x⟯ K⟮x⟯⟮y⟯ = 2 ∧
    K⟮x⟯⟮y⟯.restrictScalars K = K⟮x, y⟯ :=
  sqrt_extension (f13_not_isSquare_ratFunc h104) _ hy

end Extension

/-! ## 4. The modular coordinates on `X₁(13)` -/

section Modular

open CompactDescent CuspDivisor TauCeti.RiemannSurface CongruenceSubgroup

/-- The function field `ℂ(X₁(13))` of the actual compact curve. -/
abbrev FX13 : Type := MeromorphicFunction (Paper60.Analytic.Curve (Gamma1 13))

/-- `xMero` is not a constant: it has a pole at the cusp `∞`. -/
theorem xMero_notMem_range : xMero ∉ Set.range (algebraMap ℂ FX13) := by
  rintro ⟨c, hc⟩
  have h := (xMero_eq_infty_iff cuspInfty).2 (Or.inl rfl)
  rw [← hc, MeromorphicFunction.coe_algebraMap] at h
  exact OnePoint.coe_ne_infty c h

theorem transcendental_xMero : Transcendental ℂ xMero :=
  transcendental_of_notMem_range xMero_notMem_range

/-- The embedding `ℂ(X) → ℂ(X₁(13))`, `X ↦ xMero`. -/
def ratFuncToX13 : RatFunc ℂ →ₐ[ℂ] FX13 := ratFuncEmb xMero transcendental_xMero

theorem ratFuncToX13_X : ratFuncToX13 RatFunc.X = xMero := ratFuncEmb_X _

theorem ratFuncToX13_algebraMap (g : ℂ[X]) :
    ratFuncToX13 (algebraMap ℂ[X] (RatFunc ℂ) g) = aeval xMero g :=
  ratFuncEmb_algebraMap _ g

theorem mem_range_ratFuncToX13_iff (z : FX13) :
    (∃ r, ratFuncToX13 r = z) ↔ z ∈ ℂ⟮xMero⟯ :=
  mem_range_ratFuncEmb_iff _ z

theorem yMero_notMem_adjoin : yMero ∉ ℂ⟮xMero⟯ :=
  notMem_adjoin_of_sq_eq f13_not_isSquare_ratFunc_complex transcendental_xMero yMero_sq_eq_aeval

theorem minpoly_yMero :
    minpoly ℂ⟮xMero⟯ yMero =
      X ^ 2 - C (aeval (AdjoinSimple.gen ℂ xMero) (SmallX1Models.f13Poly ℂ)) :=
  minpoly_eq_of_sq_eq f13_not_isSquare_ratFunc_complex transcendental_xMero yMero_sq_eq_aeval

theorem finrank_adjoin_yMero : Module.finrank ℂ⟮xMero⟯ ℂ⟮xMero⟯⟮yMero⟯ = 2 :=
  finrank_adjoin_of_sq_eq f13_not_isSquare_ratFunc_complex transcendental_xMero yMero_sq_eq_aeval

end Modular

/-! ## 5. Endpoint -/

open CompactDescent in
/-- **Stage `SexticExtension`.**
1. `f₁₃` is not a square in `ℂ(X)`.
2. For every field `L ⊇ ℂ`, every nonconstant `x ∈ L` and every `y ∈ L` with `y² = f₁₃(x)`:
   `y ∉ ℂ⟮x⟯`, `y` is not the image of any element of `ℂ(X)` under `X ↦ x`, its minimal polynomial
   over `ℂ⟮x⟯` is `T² − f₁₃(x)`, `[ℂ⟮x⟯⟮y⟯ : ℂ⟮x⟯] = 2`, and `ℂ⟮x⟯⟮y⟯ = ℂ⟮x, y⟯` over `ℂ`.
3. The same for the actual coordinates `x = xMero`, `y = yMero` on `X₁(13)`, unconditionally. -/
theorem result :
    ¬ IsSquare (algebraMap ℂ[X] (RatFunc ℂ) (SmallX1Models.f13Poly ℂ)) ∧
    (∀ (L : Type) [Field L] [Algebra ℂ L] (x y : L), x ∉ Set.range (algebraMap ℂ L) →
      y ^ 2 = aeval x (SmallX1Models.f13Poly ℂ) →
      y ∉ ℂ⟮x⟯ ∧
      (∀ hx : Transcendental ℂ x, ∀ r : RatFunc ℂ, ratFuncEmb x hx r ≠ y) ∧
      minpoly ℂ⟮x⟯ y = X ^ 2 - C (aeval (AdjoinSimple.gen ℂ x) (SmallX1Models.f13Poly ℂ)) ∧
      Module.finrank ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ = 2 ∧
      ℂ⟮x⟯⟮y⟯.restrictScalars ℂ = ℂ⟮x, y⟯) ∧
    Transcendental ℂ xMero ∧
    yMero ∉ ℂ⟮xMero⟯ ∧
    (∀ r : RatFunc ℂ, ratFuncToX13 r ≠ yMero) ∧
    minpoly ℂ⟮xMero⟯ yMero =
      X ^ 2 - C (aeval (AdjoinSimple.gen ℂ xMero) (SmallX1Models.f13Poly ℂ)) ∧
    Module.finrank ℂ⟮xMero⟯ ℂ⟮xMero⟯⟮yMero⟯ = 2 ∧
    ℂ⟮xMero⟯⟮yMero⟯.restrictScalars ℂ = ℂ⟮xMero, yMero⟯ := by
  refine ⟨f13_not_isSquare_ratFunc_complex, fun L _ _ x y hx hy ↦ ?_, transcendental_xMero,
    yMero_notMem_adjoin, fun r hr ↦ yMero_notMem_adjoin ((mem_range_ratFuncToX13_iff _).1 ⟨r, hr⟩),
    minpoly_yMero, finrank_adjoin_yMero, adjoin_simple_adjoin_simple ℂ xMero yMero⟩
  obtain ⟨h1, -, h3, h4, h5⟩ := f13_sqrt_extension (by norm_num) hx hy
  exact ⟨h1, fun hx' r hr ↦ h1 ((mem_range_ratFuncEmb_iff hx' y).1 ⟨r, hr⟩), h3, h4, h5⟩

end

end Paper60.X13ModelWork.SexticExtension
