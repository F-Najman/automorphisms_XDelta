import CMTate
import CheckTatePeriodLattice
import Theorems.Thm_ModularCurve_exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison
open Paper60.OggPort Paper60.OggHecke AlgebraicCurve ModularCurve
open scoped TensorProduct Classical
noncomputable section

open TensorProduct

/-! A rank comparison for any complex-linear endomorphism that preserves a full period
lattice and induces the given map on arithmetic points. -/

theorem rank_eq_of_conjugate {R X Y : Type} [CommRing R] [IsDomain R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (e : X ≃ₗ[R] Y) (f : Module.End R X) (g : Module.End R Y)
    (h : ∀ x, e (f x) = g (e x)) :
    Module.finrank R (LinearMap.range f) = Module.finrank R (LinearMap.range g) := by
  have he : (LinearMap.range f).map e.toLinearMap = LinearMap.range g := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (h x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨f (e.symm x), LinearMap.mem_range_self _ _, (h _).trans (by rw [e.apply_symm_apply])⟩
  rw [← he, LinearEquiv.finrank_map_eq]

/-- A lattice basis which is a real basis identifies the real scalar extension with
the period vector space. -/
theorem rank_real_lattice {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (L : Submodule ℤ V)
    {n : ℕ} (b : Module.Basis (Fin n) ℤ L)
    (hli : LinearIndependent ℝ fun i => (b i : V))
    (hsp : Submodule.span ℝ (Set.range fun i => (b i : V)) = ⊤)
    (U : Module.End ℂ V) (UZ : Module.End ℤ L)
    (hz : ∀ l : L, (UZ l : V) = U l) :
    Module.finrank ℤ (LinearMap.range UZ) = 2 * Module.finrank ℂ (LinearMap.range U) := by
  let : Module.Free ℤ L := Module.Free.of_basis b
  let : Module.Finite ℤ L := Module.Finite.of_basis b
  let bR := Module.Basis.mk hli hsp.ge
  let eR := ((Algebra.TensorProduct.basis ℝ b).repr.trans bR.repr.symm)
  have heRlin : eR.toLinearMap = L.subtype.liftBaseChange ℝ := by
    apply (Algebra.TensorProduct.basis ℝ b).ext
    intro i
    change eR ((Algebra.TensorProduct.basis ℝ b) i) = _
    simp [eR, bR, LinearMap.liftBaseChange_tmul]
  have heR (z : ℝ ⊗[ℤ] L) :
      eR ((UZ.baseChange ℝ) z) = U.restrictScalars ℝ (eR z) := by
    change eR.toLinearMap ((UZ.baseChange ℝ) z) =
      U.restrictScalars ℝ (eR.toLinearMap z)
    rw [heRlin]
    induction z using TensorProduct.inductionOn with
    | tmul a l =>
        rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
          LinearMap.liftBaseChange_tmul, map_smul]
        exact congrArg (fun z : V => a • z) (hz l)
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← rank_baseChange ℝ UZ, rank_eq_of_conjugate eR _ _ heR, ← Complex.finrank_real_complex,
    Module.finrank_mul_finrank]
  rfl

/-- This comparison only needs injectivity on arithmetic points and surjectivity on
torsion. No statement about dimension is assumed. -/
theorem rank_of_period_action {V M : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [AddCommGroup M] (L : Submodule ℤ V)
    {n : ℕ} (b : Module.Basis (Fin n) ℤ L)
    (hli : LinearIndependent ℝ fun i => (b i : V))
    (hsp : Submodule.span ℝ (Set.range fun i => (b i : V)) = ⊤)
    (ι : M →+ V ⧸ L) (hi : Function.Injective ι)
    (ht : ∀ y, IsOfFinAddOrder y → y ∈ ι.range)
    (u : AddMonoid.End M) (U : Module.End ℂ V)
    (hL : ∀ z ∈ L, U z ∈ L)
    (h : ∀ x z, ι x = L.mkQ z → ι (u x) = L.mkQ (U z))
    (p : ℕ) [Fact p.Prime] :
    Module.finrank ℤ_[p] (LinearMap.range (TateModule.rep p M (AddMonoid.End M) u)) =
      2 * Module.finrank ℂ (LinearMap.range U) := by
  let : Module.Free ℤ L := Module.Free.of_basis b
  let : Module.Finite ℤ L := Module.Finite.of_basis b
  let UZ := LinearMap.codRestrict L ((U.restrictScalars ℤ).comp L.subtype) (fun x => hL _ x.2)
  let e := (PeriodTate.tateEquivOfInjective (p := p) ι hi ht).trans (PeriodTate.phi2 ℂ p L b).symm
  have hι (x : M) : ι (u x) = PeriodTate.quotEnd ℂ L U hL (ι x) := by
    obtain ⟨z, hz⟩ := L.mkQ_surjective (ι x)
    rw [h x z hz.symm, ← hz]
    rfl
  have hT (x : TateModule p M) :
      e (TateModule.rep p M (AddMonoid.End M) u x) = UZ.baseChange ℤ_[p] (e x) :=
    PeriodTate.assemble ℂ p L b U hL UZ (fun _ => rfl) ι hi ht u hι x _ (fun _ => rfl)
  rw [rank_eq_of_conjugate e _ _ hT, rank_baseChange]
  exact rank_real_lattice L b hli hsp U UZ (fun _ => rfl)

section Modular
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

abbrev PeriodSpace := Module.Dual ℂ (CuspForm (CohCarrier.GammaH N Δ) 2)
abbrev periods : Submodule ℤ (PeriodSpace Δ) := periodLatticeOf (CohCarrier.GammaH N Δ)
abbrev Torus := PeriodSpace Δ ⧸ periods Δ

/-- Linear action on the universal cover of the period torus. -/
def coverAction (Q : PolynomialAt N) : Module.End ℂ (PeriodSpace Δ) :=
  (cuspHeckeEval N Δ ∅ Q).dualMap

/-- A common embedding of arithmetic classes into periods for all good generators. -/
structure Marking (ι : JH N Δ →+ Torus Δ) : Prop where
  inj : Function.Injective ι
  torsion : ∀ y, IsOfFinAddOrder y → y ∈ ι.range
  action : ∀ j x z, ι x = (periods Δ).mkQ z →
    ι (generator Δ j x) = (periods Δ).mkQ ((cuspHeckeGenerator N Δ ∅ j).dualMap z)

open P2MW.S_ModularCurve_exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf.CHAJRed in
theorem exists_marking : ∃ ι, Marking Δ ι := by
  obtain ⟨ι, hi, ht, hT, _, hD⟩ :=
    exists_injective_heckeEquivariant_addMonoidHom_jH_quotient_periodLatticeOf N Δ
      (heckeDiamondInputsHAll N Δ)
      (fun _ hl hn => dualMap_heckeTLinH_mem N Δ hl hn)
      (fun _ hq hn => dualMap_heckeULinH_mem N Δ hq hn) (dualMap_diamondLinH_mem N Δ)
  refine ⟨ι, hi, ht, ?_⟩
  rintro (ℓ | d) x z hz
  · exact hT ℓ.val ℓ.property.1 ℓ.property.2.1 x z hz
  · exact hD d x z hz

variable {Δ}

/-- One and the same arithmetic polynomial preserves the full period lattice. -/
theorem Marking.apply {ι} (h : Marking Δ ι) {Q u} (hu : Evaluates Δ Q u)
    (x : JH N Δ) (z : PeriodSpace Δ) (hz : ι x = (periods Δ).mkQ z) :
    ι (u x) = (periods Δ).mkQ (coverAction Δ Q z) := by
  induction hu with
  | constant m =>
    have hC : (MvPolynomial.C m : PolynomialAt N) = m • 1 := by
      rw [← map_one (MvPolynomial.C : ℤ →+* PolynomialAt N), ← map_zsmul]
      simp
    have hc : coverAction Δ (MvPolynomial.C m) z = m • z := by
      unfold coverAction
      rw [hC, map_zsmul, map_one]
      ext f
      change z (m • f) = m • z f
      exact map_zsmul z m f
    change ι (m • x) = _
    rw [hc, map_zsmul, map_zsmul, hz]
  | @add A B v w _ _ ih₁ ih₂ =>
    have hc : coverAction Δ (A + B) z = coverAction Δ A z + coverAction Δ B z := by
      unfold coverAction
      rw [map_add]
      ext f
      exact map_add z _ _
    change ι (v x + w x) = _
    rw [map_add, ih₁, ih₂, hc, map_add]
  | @step A v j _ ih =>
    have hc : coverAction Δ (A * MvPolynomial.X j) z =
        (cuspHeckeGenerator N Δ ∅ j).dualMap (coverAction Δ A z) := by
      unfold coverAction
      rw [map_mul, cuspHeckeEval_X]
      rfl
    rw [hc]
    exact h.action j _ _ ih

theorem Marking.stable {ι} (h : Marking Δ ι) {Q u} (hu : Evaluates Δ Q u) :
    ∀ z ∈ periods Δ, coverAction Δ Q z ∈ periods Δ := by
  intro z hz
  have he : ι 0 = (periods Δ).mkQ z := (map_zero ι).trans ((Submodule.Quotient.mk_eq_zero _).mpr hz).symm
  have h0 := h.apply hu 0 z he
  rw [map_zero, map_zero] at h0
  exact (Submodule.Quotient.mk_eq_zero _).mp h0.symm

open P2MW.S_ModularCurve_exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf.CHAJRed in
theorem Evaluates.period_rank {Q u} (hu : Evaluates Δ Q u) (p : ℕ) [Fact p.Prime] :
    Module.finrank ℤ_[p] (LinearMap.range (JH.tateEnd N Δ p u)) =
      2 * Module.finrank ℂ (LinearMap.range (coverAction Δ Q)) := by
  obtain ⟨n, b, hi, hs⟩ :=
    exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH N Δ) (isCongruenceSubgroup_gammaH N Δ)
  obtain ⟨ι, hι⟩ := exists_marking Δ
  exact rank_of_period_action (periods Δ) b hi hs ι hι.inj hι.torsion
    u (coverAction Δ Q) (hι.stable hu) (hι.apply hu) p

end Modular

section Consequences
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {Q : PolynomialAt N} {u : AddMonoid.End (JH N Δ)} {m : ℤ} {p : ℕ} [Fact p.Prime]

theorem SelectsCM.cover_rank (hs : SelectsCM Δ p m Q) (hp : ¬ p ∣ N)
    (hu : Evaluates Δ Q u) :
    Module.finrank ℂ (LinearMap.range (coverAction Δ Q)) =
      Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) := by
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((hu.period_rank p).symm.trans (hs.integral_rank hp hu).2)

open P2MW.S_ModularCurve_exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf.CHAJRed in
/-- The scaled projector identity holds on the period vector space and on arithmetic
divisor classes. This uses torsion comparison, without assuming Tate faithfulness for
arbitrary abstract endomorphisms of a divisible group. -/
theorem SelectsCM.identities (hs : SelectsCM Δ p m Q) (hp : ¬ p ∣ N)
    (hu : Evaluates Δ Q u) :
    coverAction Δ Q * coverAction Δ Q = m • coverAction Δ Q ∧ u * u = m • u := by
  let U := coverAction Δ Q
  let A := u * u - m • u
  let B := U * U - m • U
  let L := periods Δ
  obtain ⟨ι, hi⟩ := exists_marking Δ
  obtain ⟨n, b, hlin, hspan⟩ :=
    exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH N Δ) (isCongruenceSubgroup_gammaH N Δ)
  have he (x : JH N Δ) (z : PeriodSpace Δ) (hz : ι x = L.mkQ z) :
      ι (A x) = L.mkQ (B z) := by
    change ι (u (u x) - m • u x) = L.mkQ (U (U z) - m • U z)
    have h1 := hi.apply hu x z hz
    have h2 := hi.apply hu _ _ h1
    rw [map_sub, map_zsmul, h2, h1, map_sub, map_zsmul]
  have hb : ∀ z ∈ L, B z ∈ L := by
    intro z hz
    have eq := he 0 z ((map_zero ι).trans ((Submodule.Quotient.mk_eq_zero _).mpr hz).symm)
    rw [map_zero, map_zero] at eq
    exact (Submodule.Quotient.mk_eq_zero _).mp eq.symm
  have hc := rank_of_period_action L b hlin hspan ι hi.inj hi.torsion A B hb he p
  have hzero : tateAction Δ p A = 0 := by
    unfold A
    rw [map_sub, map_mul, map_zsmul, sub_eq_zero]
    exact (hs.integral_rank hp hu).1
  change Module.finrank ℤ_[p] (LinearMap.range (tateAction Δ p A)) = _ at hc
  rw [hzero, LinearMap.range_zero, finrank_bot] at hc
  have hfd := finiteDimensional_intermediateCuspForms N Δ
  have hB : B = 0 := by
    apply LinearMap.range_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    omega
  refine ⟨sub_eq_zero.mp hB, sub_eq_zero.mp ?_⟩
  change A = 0
  apply AddMonoidHom.ext
  intro x
  apply hi.inj
  obtain ⟨z, hz⟩ := L.mkQ_surjective (ι x)
  change ι (A x) = ι 0
  rw [he x z hz.symm, hB, LinearMap.zero_apply, map_zero, map_zero]

#print axioms Evaluates.period_rank
#print axioms SelectsCM.cover_rank
#print axioms SelectsCM.identities
end Consequences

end
end Paper60.CMComparison
