import FibreDefs
import ReduceInj

/-!
# Weber values, orbit polynomials and reduction of torsion

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items F5/F6 (general
part) and R3 of `queue/HANDOFF.md`.

* `wv W`: the Weber value `c₄ (12 x + b₂) / c₆` on the points of any Weierstrass curve `W`
  (`0` at the origin), with `weberValue E₀ = wv (E₀⁄Ω)`; `orbitPolyW W M H P`, the orbit
  polynomial, with `orbitPoly E₀ = orbitPolyW (E₀⁄Ω)`.
* `orbitPolyW_map`: compatibility with `Point.map` along a field map;
  `exists_pointEquiv_orbitPolyW`: compatibility with equal curves.
* `exists_orbitPolyW_reduce` (R3): over a valuation ring `A` of a field `L` with `N` a unit in the
  residue field and `c₆` a unit, the orbit polynomial of an `N`-torsion point has coefficients in
  `A`, and its residue is the orbit polynomial of the reduced point under FLT's `reduceHom`.
  The torsion coordinates lie in `A` by FLT's `X_mem_of_nsmul_eq_zero'`; reduction is injective
  on `N`-torsion by FLT's `eq_of_reduceHom_eq_of_nsmul_eq_zero` (`ReduceInj.lean`, a verbatim
  copy of the P2M solution).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

noncomputable section

namespace Paper60.Descent

section WeberCurve

variable {F : Type*} [Field F] [DecidableEq F]

/-- The Weber value `c₄ (12 x + b₂) / c₆` on the points of `W`; `0` at the origin. -/
def wv (W : WeierstrassCurve F) : W.toAffine.Point → F
  | .zero => 0
  | .some x _ _ => W.c₄ * (12 * x + W.b₂) / W.c₆

theorem wv_some (W : WeierstrassCurve F) {x y : F} (h : W.toAffine.Nonsingular x y) :
    wv W (.some x y h) = W.c₄ * (12 * x + W.b₂) / W.c₆ := rfl

theorem wv_zero (W : WeierstrassCurve F) : wv W 0 = 0 := rfl

theorem weberValue_eq_wv {k₀ Ω : Type*} [Field k₀] [Field Ω] [DecidableEq Ω] [Algebra k₀ Ω]
    (E₀ : WeierstrassCurve k₀) (Q : (E₀.baseChange Ω).toAffine.Point) :
    weberValue E₀ Q = wv (E₀.baseChange Ω) Q := by
  cases Q <;> rfl

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- The orbit polynomial `∏_{u ∈ H} (T - wv (u P))` on any curve. -/
def orbitPolyW (W : WeierstrassCurve F) (P : W.toAffine.Point) : Polynomial F :=
  ∏ u : H, (Polynomial.X - Polynomial.C (wv W (((u : (ZMod M)ˣ) : ZMod M).val • P)))

theorem orbitPoly_eq_orbitPolyW {k₀ Ω : Type*} [Field k₀] [Field Ω] [DecidableEq Ω]
    [Algebra k₀ Ω] (E₀ : WeierstrassCurve k₀) (P : (E₀.baseChange Ω).toAffine.Point) :
    orbitPoly E₀ M H P = orbitPolyW M H (E₀.baseChange Ω) P := by
  unfold orbitPoly orbitPolyW
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [weberValue_eq_wv]

/-- Equal curves have coordinate-preserving point equivalences compatible with orbit
polynomials. -/
theorem exists_pointEquiv_orbitPolyW {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    ∃ e : W₁.toAffine.Point ≃+ W₂.toAffine.Point,
      (∀ (x y : F) (h₁ : W₁.toAffine.Nonsingular x y), ∃ h₂ : W₂.toAffine.Nonsingular x y,
        e (.some x y h₁) = .some x y h₂) ∧
      (∀ P, wv W₂ (e P) = wv W₁ P) ∧
      ∀ P, orbitPolyW M H W₂ (e P) = orbitPolyW M H W₁ P := by
  subst h
  exact ⟨AddEquiv.refl _, fun x y h₁ => ⟨h₁, rfl⟩, fun P => rfl, fun P => rfl⟩

end WeberCurve

section BaseChange

variable {R F K : Type*} [CommRing R] [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  [Algebra R F] [Algebra R K] (W : WeierstrassCurve R)

theorem wv_map (f : F →ₐ[R] K) (Q : (W.baseChange F).toAffine.Point) :
    wv (W.baseChange K) (Point.map f Q) = f (wv (W.baseChange F) Q) := by
  cases Q with
  | zero => exact (map_zero f).symm
  | some x y h =>
    rw [Point.map_some, wv_some, wv_some]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_c₆, map_div₀, map_mul, map_add, map_ofNat, AlgHom.commutes]

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem orbitPolyW_map (f : F →ₐ[R] K) (P : (W.baseChange F).toAffine.Point) :
    (orbitPolyW M H (W.baseChange F) P).map (f : F →+* K) =
      orbitPolyW M H (W.baseChange K) (Point.map f P) := by
  rw [orbitPolyW, orbitPolyW, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← map_nsmul (Point.map f),
    wv_map]
  rfl

end BaseChange

section Reduction

variable {L : Type*} [Field L] [DecidableEq L] {A : ValuationSubring L}
  [DecidableEq (ResidueField A)] {W : WeierstrassCurve A} (hΔ : (W.map (residue A)).Δ ≠ 0)

/-- The Weber value of an `N`-torsion point lies in `A` and reduces to the Weber value of the
reduced point, when `N` and `c₆` are units. -/
theorem wv_reduce {N : ℕ} (hN : (N : ResidueField A) ≠ 0) (hc₆ : residue A W.c₆ ≠ 0)
    (Q : (W.map A.subtype).toAffine.Point) (hQ : N • Q = 0) :
    ∃ hw : wv (W.map A.subtype) Q ∈ A,
      residue A ⟨_, hw⟩ = wv (W.map (residue A)) (reduceHom hΔ Q) := by
  cases Q with
  | zero =>
    refine ⟨A.zero_mem, ?_⟩
    show residue A 0 = wv _ (reducePoint hΔ .zero)
    rw [map_zero]
    rfl
  | some x y h =>
    have hx : x ∈ A := X_mem_of_nsmul_eq_zero' W hN h hQ
    have hc₆' : (W.c₆ : L) ∉ A.nonunits := fun hm =>
      hc₆ ((A.coe_mem_nonunits_iff_residue_eq_zero W.c₆).mp hm)
    have hnum : (W.c₄ : L) * (12 * x + (W.b₂ : L)) ∈ A :=
      A.toSubring.mul_mem W.c₄.2 (A.toSubring.add_mem (A.toSubring.mul_mem
        (by exact_mod_cast (12 : A).2) hx) W.b₂.2)
    have hwv : wv (W.map A.subtype) (.some x y h) = (W.c₄ : L) * (12 * x + (W.b₂ : L)) / W.c₆ := by
      rw [wv_some, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂, WeierstrassCurve.map_c₆]
      rfl
    have hmem : (W.c₄ : L) * (12 * x + (W.b₂ : L)) / W.c₆ ∈ A :=
      A.div_mem_of_mem_of_notMem_nonunits hnum hc₆'
    refine ⟨hwv ▸ hmem, ?_⟩
    have hred : reduceHom hΔ (.some x y h) = .some (residue A ⟨x, hx⟩)
        (residue A ⟨y, Affine.Y_mem_of_X_mem W h.1 hx⟩) (Affine.nonsingular_residue W hΔ h.1) :=
      reducePoint_some_of_mem hΔ h hx
    rw [hred]
    conv_rhs => rw [wv_some, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_c₆]
    have h1 : residue A ⟨wv (W.map A.subtype) (.some x y h), hwv ▸ hmem⟩ =
        residue A ⟨(W.c₄ : L) * (12 * x + (W.b₂ : L)) / W.c₆, hmem⟩ :=
      congrArg (residue A) (Subtype.ext hwv)
    rw [h1, A.residue_div hnum W.c₆.2 hc₆' hmem]
    have h2 : residue A ⟨(W.c₄ : L) * (12 * x + (W.b₂ : L)), hnum⟩ =
        residue A W.c₄ * (12 * residue A ⟨x, hx⟩ + residue A W.b₂) := by
      rw [← map_ofNat (residue A) 12, ← map_mul, ← map_add, ← map_mul]
      rfl
    rw [h2]

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
/-- **R3. Reduction of orbit polynomials.** The orbit polynomial of an `M`-torsion point has an
integral model `B` whose residue is the orbit polynomial of the reduced point. -/
theorem exists_orbitPolyW_reduce (hN : (M : ResidueField A) ≠ 0) (hc₆ : residue A W.c₆ ≠ 0)
    (P : (W.map A.subtype).toAffine.Point) (hP : M • P = 0) :
    ∃ B : Polynomial A, B.map A.subtype = orbitPolyW M H (W.map A.subtype) P ∧
      B.map (residue A) = orbitPolyW M H (W.map (residue A)) (reduceHom hΔ P) := by
  have hu : ∀ u : H, M • ((((u : (ZMod M)ˣ) : ZMod M).val) • P) = 0 := fun u => by
    rw [smul_comm, hP, smul_zero]
  choose hmem hres using fun u : H => wv_reduce hΔ hN hc₆ _ (hu u)
  refine ⟨∏ u : H, (Polynomial.X - Polynomial.C ⟨_, hmem u⟩), ?_, ?_⟩
  · rw [Polynomial.map_prod, orbitPolyW]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  · rw [Polynomial.map_prod, orbitPolyW]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hres u, map_nsmul]

end Reduction

end Paper60.Descent

#print axioms Paper60.Descent.orbitPolyW_map
#print axioms Paper60.Descent.exists_orbitPolyW_reduce
