import CMCuspImage
import Theorems.Thm_TateModule_finite_free_finrank_eq_of_natCard_torsionBy_pow_eq
import CheckConductorDescent

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false

/-! Paper 60, §§2–3. One integral Hecke operator on divisor classes, its image
on forms, its complex period image and its Tate ranks at all primes. -/
namespace Paper60.CMComparison

open Paper60.OggPort Paper60.OggHecke AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped Classical TensorProduct
noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {Q : PolynomialAt N} {u : AddMonoid.End (JH N Δ)} {m : ℤ}

theorem Evaluates.commutes_galois (hu : Evaluates Δ Q u) (σ : Gal) (x : JH N Δ) :
    σ • u x = u (σ • x) := by
  induction hu with
  | constant m =>
    change σ • (m • x) = m • (σ • x)
    exact map_zsmul (DistribSMul.toAddMonoidHom (JH N Δ) σ) m x
  | @add _ _ v w _ _ ih₁ ih₂ =>
    change σ • (v x + w x) = v (σ • x) + w (σ • x)
    rw [smul_add, ih₁, ih₂]
  | @step A v j _ ih =>
    change σ • genOpH N Δ ∅ (TateComparison.toGen N ∅ j) (v x) =
      genOpH N Δ ∅ (TateComparison.toGen N ∅ j) (v (σ • x))
    rw [galois_smul_genOpH_comm, ih]

theorem Evaluates.stable_galois (hu : Evaluates Δ Q u) (σ : Gal) (y : JH N Δ)
    (hy : y ∈ u.range) : σ • y ∈ u.range := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨σ • x, (hu.commutes_galois σ x).symm⟩

/-- This records the actual operator and the classical normalization. The last field
says which simultaneous characters the polynomial selects at one good auxiliary prime.
There is no image-rank, lattice-dimension or algebraicity assumption. -/
structure CMOperator (Δ : Subgroup (ZMod N)ˣ) where
  scale : ℤ
  polynomial : PolynomialAt N
  op : AddMonoid.End (JH N Δ)
  nonzero : scale ≠ 0
  evaluation : Evaluates Δ polynomial op
  values : ClassicalValues Δ scale polynomial
  selection : ∃ (p : ℕ) (_ : Fact p.Prime), ¬ p ∣ N ∧ SelectsCM Δ p scale polynomial

theorem exists_cm_operator (Δ : Subgroup (ZMod N)ˣ) : Nonempty (CMOperator Δ) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N + 1)
  let : Fact p.Prime := ⟨hprime⟩
  have hn : ¬ p ∣ N := fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos N) h)) hp
  obtain ⟨m, Q, hm, hs, hv⟩ := exists_classical_selection Δ p hn
  obtain ⟨v, h⟩ := exists_evaluation Δ Q
  exact ⟨⟨m, Q, v, hm, h, hv, p, this, hn, hs⟩⟩

namespace CMOperator

variable (A : CMOperator Δ)

/-- Geometric points in the Fourier Picard group. -/
abbrev image : AddSubgroup (JH N Δ) := A.op.range

abbrev tangent : Module.End ℂ (PeriodSpace Δ) := coverAction Δ A.polynomial

theorem identities : A.tangent * A.tangent = A.scale • A.tangent ∧
    A.op * A.op = A.scale • A.op := by
  obtain ⟨_, _, hp, h⟩ := A.selection
  exact h.identities hp A.evaluation

theorem stable : ∀ z ∈ periods Δ, A.tangent z ∈ periods Δ := by
  obtain ⟨_, hi⟩ := exists_marking Δ
  exact hi.stable A.evaluation

def onTorus : Module.End ℤ (Torus Δ) := descended (periods Δ) A.tangent A.stable

theorem torus_compatibility :
    ∃ ι : JH N Δ →+ Torus Δ, Marking Δ ι ∧ ∀ x, ι (A.op x) = A.onTorus (ι x) := by
  obtain ⟨ι, hi⟩ := exists_marking Δ
  refine ⟨ι, hi, fun x => ?_⟩
  obtain ⟨z, hz⟩ := (periods Δ).mkQ_surjective (ι x)
  rw [hi.apply A.evaluation x z hz.symm, ← hz]
  rfl

theorem classical_image :
    LinearMap.range (DiamondCompare.eval N Δ A.polynomial) = cmSubspaceDelta N Δ := by
  obtain ⟨_, _, hp, h⟩ := A.selection
  exact cusp_image_eq Δ h hp A.nonzero A.evaluation A.values

theorem tangent_dimension :
    Module.finrank ℂ (LinearMap.range A.tangent) = Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  obtain ⟨_, _, hp, h⟩ := A.selection
  exact h.cover_rank hp A.evaluation

theorem torus_image :
    LinearMap.range A.onTorus = torusImage (periods Δ) A.tangent ∧
    HasPeriodImage (periods Δ) A.tangent (Module.finrank ℂ (cmSubspaceDelta N Δ)) := by
  obtain ⟨_, _, hp, h⟩ := A.selection
  exact ⟨descended_range _ _ A.stable, h.period_image hp A.evaluation⟩

theorem sum_on_points : Function.Surjective (addImages A.scale A.op) ∧
    Finite (addImages A.scale A.op).ker :=
  jacobian_sum A.op A.nonzero A.identities.2

theorem rank_image (r : ℕ) [Fact r.Prime] :
    Module.finrank ℤ_[r] (TateModule r A.image) = 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  obtain ⟨_, _, hp, h⟩ := A.selection
  exact h.arithmetic_image_rank hp A.nonzero A.evaluation r

theorem rational_projector (r : ℕ) [Fact r.Prime] :
    projector Δ r A.scale A.op ∈ TateComparison.TateHeckeAlgebra N Δ ∅ r ∧
    IsIdempotentElem (projector Δ r A.scale A.op) ∧
    Module.finrank ℚ_[r] (LinearMap.range (projector Δ r A.scale A.op)) =
      2 * Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  have hid := congrArg (tateAction Δ r) A.identities.2
  rw [map_mul, map_zsmul] at hid
  obtain ⟨he, heq⟩ := projector_of_integral (p := r) (Δ := Δ) (u := A.op) A.nonzero hid
  let : Module.Finite ℤ_[r] (TateModule r (JH N Δ)) := (moduleFinite_and_free_padicInt_tateModule_jH N r Δ).1
  let : Module.Free ℤ_[r] (TateModule r (JH N Δ)) := (moduleFinite_and_free_padicInt_tateModule_jH N r Δ).2
  refine ⟨Subalgebra.smul_mem _ (A.evaluation.mem_hecke r) _, he, ?_⟩
  rw [heq, rank_baseChange, A.evaluation.period_rank r, A.tangent_dimension]

theorem cm_iff (r : ℕ) [Fact r.Prime] :
    Module.finrank ℤ_[r] (TateModule r A.image) < Analytic.genus (gammaDelta N Δ) - 1 ↔
      2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < Analytic.genus (gammaDelta N Δ) - 1 := by
  rw [A.rank_image]

/-- Corollary 3.4 with the CM hypothesis on the arithmetic image. -/
theorem corollary34 (r : ℕ) [Fact r.Prime]
    (κ : CyclotomicField N ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
    (hcm : Module.finrank ℤ_[r] (TateModule r A.image) < Analytic.genus (gammaDelta N Δ) - 1)
    (a : ↥(xHFunctionFieldBar N Δ) ≃ₐ[AlgebraicClosure ℚ] ↥(xHFunctionFieldBar N Δ)) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
      (∀ s t : Gal, levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ t →
        cyclotomicDiamondConj N Δ κ s a = cyclotomicDiamondConj N Δ κ t a) ∧
      ∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
        cyclotomicDiamondConj N Δ κ s a =
          arithmeticDiamond N Δ d * a * (arithmeticDiamond N Δ d)⁻¹ := by
  apply fourierAut_corollary34 Δ κ _ a
  have h := (A.cm_iff r).mp hcm
  omega

end CMOperator

namespace CMOperator

variable (A B : CMOperator Δ)

/-- Untransporting the common range through the same change of subgroup. -/
theorem range_same :
    LinearMap.range (cuspHeckeEval N Δ ∅ A.polynomial) =
      LinearMap.range (cuspHeckeEval N Δ ∅ B.polynomial) := by
  let e := DiamondCompare.identify N Δ
  have hr (C : CMOperator Δ) (x : CuspForm (CohCarrier.GammaH N Δ) 2) :
      x ∈ LinearMap.range (cuspHeckeEval N Δ ∅ C.polynomial) ↔ e x ∈ cmSubspaceDelta N Δ := by
    rw [← C.classical_image]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨e y, ?_⟩
      change e (cuspHeckeEval N Δ ∅ C.polynomial (e.symm (e y))) = _
      rw [e.symm_apply_apply]
    · rintro ⟨y, hy⟩
      exact ⟨e.symm y, e.injective hy⟩
  ext x
  exact (hr A x).trans (hr B x).symm

theorem absorb (z : PeriodSpace Δ) :
    A.tangent (B.tangent z) = A.scale • B.tangent z := by
  let E := cuspHeckeEval N Δ ∅
  have hc : E B.polynomial * E A.polynomial = E A.polynomial * E B.polynomial := by
    rw [← map_mul, ← map_mul, mul_comm]
  apply LinearMap.ext
  intro x
  change z ((E B.polynomial * E A.polynomial) x) = A.scale • z (E B.polynomial x)
  rw [hc, mul_apply_eq_comp]
  obtain ⟨y, hy⟩ : E B.polynomial x ∈ LinearMap.range (E A.polynomial) := by
    rw [A.range_same B]
    exact LinearMap.mem_range_self _ _
  rw [← hy]
  exact DFunLike.congr_fun (DFunLike.congr_fun A.identities.1 z) y

theorem absorb_arithmetic (x : JH N Δ) :
    A.op (B.op x) = A.scale • B.op x := by
  obtain ⟨ι, hi⟩ := exists_marking Δ
  obtain ⟨z, hz⟩ := (periods Δ).mkQ_surjective (ι x)
  apply hi.inj
  have hb := hi.apply B.evaluation x z hz.symm
  have ha := hi.apply A.evaluation _ _ hb
  rw [ha, map_zsmul, hb]
  exact (congrArg (periods Δ).mkQ (A.absorb B z)).trans (map_zsmul _ _ _)

theorem divisible (a : ℤ) (ha : a ≠ 0) (x : JH N Δ) : ∃ y : JH N Δ, a • y = x := by
  let F := ↥(xHFunctionFieldBar N Δ)
  let K := AlgebraicClosure ℚ
  have hg : TauCeti.IsFunctionField K F := (intermediateFourierFieldGenerators N Δ).1
  have : IsCurveOver K F := by
    obtain ⟨z, hz, hfin⟩ := hg
    exact isCurveOver_of_isAlgClosed_of_transcendental z hz
  obtain ⟨y, hy⟩ := Pic0.exists_nsmul_eq K F hg a.natAbs (Int.natAbs_ne_zero.mpr ha) x
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs] at hy
  rcases le_total 0 a with ha' | ha'
  · exact ⟨y, by rwa [abs_of_nonneg ha'] at hy⟩
  · exact ⟨-y, by rw [abs_of_nonpos ha', neg_zsmul] at hy; exact (zsmul_neg y a).trans hy⟩

/-- Independence of the choice of common coefficient field, auxiliary prime and separating polynomial. -/
theorem image_unique : A.image = B.image := by
  have incl (C D : CMOperator Δ) : C.image ≤ D.image := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := divisible _ D.nonzero x
    exact ⟨C.op y, (D.absorb_arithmetic C y).trans (map_zsmul C.op _ _).symm⟩
  exact le_antisymm (incl A B) (incl B A)
end CMOperator

/-- Canonical CM subgroup of arithmetic divisor classes. -/
def cmPoints (Δ : Subgroup (ZMod N)ˣ) : AddSubgroup (JH N Δ) :=
  (Classical.choice (exists_cm_operator Δ)).image

theorem CMOperator.image_eq (A : CMOperator Δ) : A.image = cmPoints Δ :=
  A.image_unique (Classical.choice (exists_cm_operator Δ))

/-- Exact agreement on arithmetic points. Dividing by the scale in the torus introduces
a torsion discrepancy. The marking contains all torsion, so it can be corrected. -/
theorem CMOperator.preimage_eq (A : CMOperator Δ) {ι : JH N Δ →+ Torus Δ}
    (hi : Marking Δ ι) (x : JH N Δ) :
    ι x ∈ LinearMap.range A.onTorus ↔ x ∈ cmPoints Δ := by
  have hw (a : JH N Δ) : ι (A.op a) = A.onTorus (ι a) := by
    obtain ⟨z, hz⟩ := (periods Δ).mkQ_surjective (ι a)
    rw [hi.apply A.evaluation a z hz.symm, ← hz]
    rfl
  rw [← A.image_eq]
  constructor
  · rintro ⟨w, hw'⟩
    obtain ⟨v, rfl⟩ := (periods Δ).mkQ_surjective w
    have hm : (A.scale : ℂ) ≠ 0 := by exact_mod_cast A.nonzero
    let t := (periods Δ).mkQ ((A.scale : ℂ)⁻¹ • v)
    have ht : A.scale • t = (periods Δ).mkQ v := by
      unfold t
      rw [← map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, smul_inv_smul₀ hm]
    let z := A.onTorus t
    have hz : A.scale • z = ι x := by
      unfold z
      rw [← map_zsmul, ht, hw']
    have hv : A.onTorus z = ι x := by
      have hh : A.onTorus * A.onTorus = A.scale • A.onTorus :=
        descended_identity _ _ A.stable A.identities.1
      exact (DFunLike.congr_fun hh t).trans hz
    obtain ⟨y, hy⟩ := divisible A.scale A.nonzero x
    have hfin : IsOfFinAddOrder (z - ι y) := by
      apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      refine ⟨A.scale, A.nonzero, ?_⟩
      rw [smul_sub, hz, ← map_zsmul, hy, sub_self]
    obtain ⟨b, hb⟩ := hi.torsion _ hfin
    refine ⟨b + y, hi.inj ((hw (b + y)).trans ?_)⟩
    rw [map_add, hb, sub_add_cancel, hv]
  · rintro ⟨a, rfl⟩
    exact ⟨ι a, (hw a).symm⟩

theorem cmPoints_galois (Δ : Subgroup (ZMod N)ˣ) (σ : Gal)
    (x : JH N Δ) (hx : x ∈ cmPoints Δ) : σ • x ∈ cmPoints Δ :=
  (Classical.choice (exists_cm_operator Δ)).evaluation.stable_galois σ x hx

theorem cmPoints_rank (Δ : Subgroup (ZMod N)ˣ) (r : ℕ) [Fact r.Prime] :
    Module.finrank ℤ_[r] (TateModule r (cmPoints Δ)) =
      2 * Module.finrank ℂ (cmSubspaceDelta N Δ) :=
  (Classical.choice (exists_cm_operator Δ)).rank_image r

/-- The arithmetic point statement sufficient for a subsequent comparison with the
geometric image. A model with the usual torsion count suffices. -/
theorem dimension_of_torsion_counts (Δ : Subgroup (ZMod N)ˣ) (r : ℕ) [Fact r.Prime]
    {B : Type} [AddCommGroup B] (ι : B ≃+ cmPoints Δ) (d : ℕ)
    (hB : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ B ((r ^ n : ℕ) : ℤ)) = (r ^ n) ^ (2*d)) :
    d = Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  let e := PeriodTate.tateEquivOfInjective (p := r) ι.toAddMonoidHom ι.injective
    (fun x _ => ι.surjective x)
  have hc := (TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq r B _ hB).2.2.1
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (hc.symm.trans (e.finrank_eq.trans (cmPoints_rank Δ r)))

/-- The simultaneous comparison. The period-image assertion uses a discrete lattice
spanning its complex coordinates over the reals. The finite-kernel assertion is on
the actual group of geometric divisor classes, with the coefficient Galois action. -/
theorem cm_comparison (Δ : Subgroup (ZMod N)ˣ) :
    ∃ (m : ℤ) (Q : PolynomialAt N) (u : AddMonoid.End (JH N Δ)),
      m ≠ 0 ∧ Evaluates Δ Q u ∧ ClassicalValues Δ m Q ∧
      LinearMap.range (DiamondCompare.eval N Δ Q) = cmSubspaceDelta N Δ ∧
      u.range = cmPoints Δ ∧ u * u = m • u ∧
      (∀ (σ : Gal) (x : JH N Δ), σ • u x = u (σ • x)) ∧
      Function.Surjective (addImages m u) ∧ Finite (addImages m u).ker ∧
      (∃ (ι : JH N Δ →+ Torus Δ) (v : Module.End ℤ (Torus Δ)),
        Marking Δ ι ∧ (∀ x, ι (u x) = v (ι x)) ∧
        (∀ z, v ((periods Δ).mkQ z) = (periods Δ).mkQ (coverAction Δ Q z)) ∧
        LinearMap.range v = torusImage (periods Δ) (coverAction Δ Q) ∧
        ∀ x, ι x ∈ LinearMap.range v ↔ x ∈ cmPoints Δ) ∧
      HasPeriodImage (periods Δ) (coverAction Δ Q) (Module.finrank ℂ (cmSubspaceDelta N Δ)) ∧
      ∀ r : ℕ, ∀ [Fact r.Prime],
        Module.finrank ℤ_[r] (TateModule r (cmPoints Δ)) =
          2 * Module.finrank ℂ (cmSubspaceDelta N Δ) ∧
        projector Δ r m u ∈ TateComparison.TateHeckeAlgebra N Δ ∅ r ∧
        IsIdempotentElem (projector Δ r m u) ∧
        Module.finrank ℚ_[r] (LinearMap.range (projector Δ r m u)) =
          2 * Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  obtain ⟨A⟩ := exists_cm_operator Δ
  obtain ⟨ι, hι, hi⟩ := A.torus_compatibility
  exact ⟨A.scale, A.polynomial, A.op, A.nonzero, A.evaluation, A.values, A.classical_image,
    A.image_eq, A.identities.2, A.evaluation.commutes_galois, A.sum_on_points.1, A.sum_on_points.2,
    ⟨ι, A.onTorus, hι, hi, fun _ => rfl, A.torus_image.1, A.preimage_eq hι⟩, A.torus_image.2,
    fun r _ => ⟨cmPoints_rank Δ r, A.rational_projector r⟩⟩

#print axioms CMOperator.image_unique
#print axioms cmPoints_rank
#print axioms dimension_of_torsion_counts
#print axioms cm_comparison
#print axioms CMOperator.corollary34

end
end Paper60.CMComparison
