import CheckRibetUnitTateAdic
import CheckRibetUnitPrime

/-! # The Γ₁ ordinary-line theorem implies the Tate inertia condition

The pinned FLT theorem applies to primitive forms with arbitrary
nebentypus. Its coefficient ring, complete DVR, unit root and further
finite extension are made explicit. The resulting inertia conclusion
holds for every good prime at which the coefficient is a unit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort.Ribet

open IsLocalRing Polynomial
noncomputable section

/-- Statement of the FLT theorem
`CuspForm.IsPrimitiveForm.exists_galoisRepAdic_ordinaryLine_frobenius_sub_unitRoot_smul_mem_of_not_dvd`
at revision `6e837e753555`. Its proof is supplied in
`CheckRibetComplete` on the Paper 60 pins. -/
def GammaOneOrdinaryLine : Prop :=
  ∀ {M : ℕ} [NeZero M] {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (_hg : CuspForm.IsPrimitiveForm ε g)
    (p : ℕ) [Fact p.Prime] (S : Finset ℕ) (_hpS : p ∈ S)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (IsLocalRing.maximalIdeal O') O'] [Finite (IsLocalRing.ResidueField O')]
    [CharZero O'] (_hpO' : (p : O') ∈ IsLocalRing.maximalIdeal O')
    (R : Type) [CommRing R] (toC : R →+* ℂ) (_htoC : Function.Injective toC) (φ : R →+* O')
    (b e : ℕ → R) (bp ep : R)
    (_hb : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S → toC (b ℓ) = ModularFormClass.qCoeff g ℓ)
    (_he : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S → toC (e ℓ) = ε (ℓ : ZMod M))
    (_hbp : toC bp = ModularFormClass.qCoeff g p) (_hep : toC ep = ε (p : ZMod M))
    (_hpM : ¬ p ∣ M)
    (α : O') (_hαu : IsUnit α) (_hα : α * α - φ bp * α + φ ep * (p : O') = 0),
    ∃ (O'' : Type) (_ : CommRing O'') (_ : IsDomain O'') (_ : IsDiscreteValuationRing O'')
        (_ : IsAdicComplete (IsLocalRing.maximalIdeal O'') O'')
        (_ : Finite (IsLocalRing.ResidueField O'')) (_ : CharZero O'')
        (_ : Algebra O' O'') (_ : Module.Finite O' O'') (_ : IsLocalHom (algebraMap O' O'')),
      Function.Injective (algebraMap O' O'') ∧
      ∃ ρ : GaloisRepAdic O'',
        (∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S →
          ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ →
              LinearMap.charpoly (ρ.ρ σ) =
                X ^ 2 - C (algebraMap O' O'' (φ (b ℓ))) * X
                  + C (algebraMap O' O'' (φ (e ℓ) * (ℓ : O')))) ∧
        ∀ P : ValuationSubring (AlgebraicClosure ℚ), P.LiesOverPrime p →
          ∃ L : Submodule O'' ρ.V,
            (∃ bs : Module.Basis (Fin 2) O'' ρ.V, L = O'' ∙ bs 0) ∧
            (∀ σ ∈ P.decompositionSubgroup ℚ, ∀ v ∈ L, ρ.ρ σ v ∈ L) ∧
            (∀ τ ∈ P.inertiaSubgroupIn ℚ, ∀ v : ρ.V, ρ.ρ τ v - v ∈ L) ∧
            (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, P.IsFrobeniusAt σ p →
              ∀ v : ρ.V, ρ.ρ σ v - algebraMap O' O'' α • v ∈ L)

open HeckeRing.GL2 ModularFormClass ModularCurve Paper60.OggHecke
open scoped ModularForm

variable {N p : ℕ} [NeZero N] [Fact p.Prime] {g : Newform N 2}

local notation "k" => PadicAlgCl p

/-- All good coefficients and diamond eigenvalues lie in one order. -/
theorem exists_good_coefficient_order (g : Newform N 2) :
    ∃ (R : Type) (_ : CommRing R) (_ : Module.Finite ℤ R) (toC : R →+* ℂ),
      Function.Injective toC ∧ ∃ b e : ℕ → R,
      ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N →
        toC (b ℓ) = qCoeff g.toCuspForm ℓ ∧ toC (e ℓ) = g.dirichletLift (ℓ : ZMod N) := by
  let hg := flt_isPrimitiveForm_of_tauceti_newform g
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    (primitivePacket N ∅ (dvd_refl N) g.dirichletLift g.toCuspForm)
  let b := fun ℓ : ℕ => if h : ℓ.Prime ∧ ¬ ℓ ∣ N then
    ev.rangeRestrict (MvPolynomial.X (.inl ⟨ℓ,h.1,h.2,Set.notMem_empty _⟩)) else 0
  let e := fun ℓ : ℕ => if h : ℓ.Prime ∧ ¬ ℓ ∣ N then
    ev.rangeRestrict (MvPolynomial.X (.inr (ZMod.unitOfCoprime ℓ
      (h.1.coprime_iff_not_dvd.mpr h.2)))) else 0
  refine ⟨ev.range, inferInstance, moduleFinite_primitivePacketRange N ∅ (dvd_refl N) hg,
    ev.range.subtype, Subtype.val_injective, b, e, ?_⟩
  intro ℓ hℓ hN
  have h : ℓ.Prime ∧ ¬ ℓ ∣ N := ⟨hℓ,hN⟩
  simp only [b,e,dite_eq_left h,Subring.subtype_apply,RingHom.coe_rangeRestrict,ev,
    MvPolynomial.eval₂Hom_X',primitivePacket, true_and]
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.cast_id, ZMod.coe_unitOfCoprime]

set_option synthInstance.maxHeartbeats 800000 in
/-- Every primitive weight-two form with a p-adic unit coefficient at
a prime of good reduction satisfies the inertia test, assuming the
pinned Γ₁ ordinary-line theorem. -/
theorem GammaOneOrdinaryLine.ordinaryTate (h : GammaOneOrdinaryLine)
    {ι : ℂ →+* k} (hpN : ¬ p ∣ N) (hu : ‖ι (qCoeff g.toCuspForm p)‖ = 1) :
    OrdinaryTate g p ι := by
  obtain ⟨R,hR,hfin,toC,hinj,b,e,hbe⟩ := exists_good_coefficient_order g
  obtain ⟨K,hK,φ,hφ⟩ := exists_padicCoefficientOrder p (ι.comp toC)
  obtain ⟨hdvr,hcomplete,hres,hp⟩ := padicCoefficientOrder_dvr p K
  let O := integralClosure ℤ_[p] K
  let j : O →+* k := K.val.toRingHom.comp O.val.toRingHom
  have hj : ∀ a : ℤ_[p], j (algebraMap ℤ_[p] O a) = algebraMap ℤ_[p] k a := fun _ => rfl
  have hjφ (x : R) : j (φ x) = ι (toC x) := hφ x
  have hjinj : Function.Injective j := K.val.injective.comp (Subtype.val_injective)
  let : Module.Finite ℤ_[p] O :=
    (integralClosure.finite_and_isDiscreteValuationRing_and_isAdicComplete_maximalIdeal
      ℤ_[p] ℚ_[p] K).1
  obtain ⟨hbp,hep⟩ := hbe p Fact.out hpN
  have hu' : IsUnit (φ (b p)) := isUnit_of_padic_norm_eq_one j
    (norm_le_one_of_finite_padicInt j hj) (by rwa [hjφ, hbp])
  obtain ⟨α,hαu,hα⟩ := exists_unit_root hp hu' (φ (e p))
  obtain ⟨S,hS,hdom,hDvr,hc,hr,h0,halg,hf,hl,hsi,π,hfrob,hord⟩ :=
    h (flt_isPrimitiveForm_of_tauceti_newform g) p {p} (by simp) O hp R toC hinj φ b e (b p) (e p)
      (fun ℓ hℓ hN _ => (hbe ℓ hℓ hN).1) (fun ℓ hℓ hN _ => (hbe ℓ hℓ hN).2)
      hbp hep hpN α hαu hα
  obtain ⟨i,hi,hbound⟩ := exists_bounded_extension j hjinj hj S hsi
  apply ordinaryTate_of_adic π i hbound
  · intro ℓ hℓ hN hne A hA s hs
    obtain ⟨hb,he⟩ := hbe ℓ hℓ hN
    rw [hfrob ℓ hℓ hN (by simpa) A hA s hs]
    simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_mul,Polynomial.map_C]
    rw [hi,hi,map_mul,map_natCast,hjφ,hjφ,hb,he,mul_comm (ι (g.dirichletLift _))]
  · intro A hA
    obtain ⟨L,hb,_,hL,_⟩ := hord A hA
    exact ⟨L,hb,hL⟩

theorem GammaOneOrdinaryLine.unitInertia (h : GammaOneOrdinaryLine) : UnitInertia := by
  intro D _ M f _ ℓ hℓ ι _ hc _ hu
  exact h.ordinaryTate (g := f) (ι := ι.toRingHom)
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hc).1) hu

theorem GammaOneOrdinaryLine.ordinary (h : GammaOneOrdinaryLine) : OrdinaryInput :=
  h.unitInertia.ordinary

#print axioms exists_good_coefficient_order
#print axioms GammaOneOrdinaryLine.ordinaryTate
#print axioms GammaOneOrdinaryLine.unitInertia
#print axioms GammaOneOrdinaryLine.ordinary

end
end Paper60.OggPort.Ribet
