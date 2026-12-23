import CheckGeneralSelfTwist
import CheckPrimitiveNewformRepresentationConjugate
import CheckPrimitiveNewformRepresentationTauCetiTwist
import Paper60.CMBridgeWork.ThetaForwardNew

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open CongruenceSubgroup HeckeRing.GL2 ModularFormClass ModularCurve Paper60.OggHecke Representation
open Paper60.CMBridgeWork TauCeti
open scoped TensorProduct ModularForm

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

/-- Strong multiplicity one recovers the exact form and its level from a
classical self-twist identity at cofinally many good primes. -/
theorem hasQuadraticDirichletSelfTwist_iff_primitiveTwist_eq
    {N : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) 2}
    (hg : CuspForm.IsPrimitiveForm ε g) :
    HasQuadraticDirichletSelfTwist g ↔
      ∃ (m : ℕ) (hm : 1 < m) (ψ : DirichletCharacter ℂ m),
        letI : NeZero m := ⟨by omega⟩
        ∃ F : Newform N 2, ψ.IsPrimitive ∧ ψ ^ 2 = 1 ∧ F.toCuspForm = g ∧ F.dirichletLift = ε ∧
        N = F.primitiveTwistLevel ψ ∧
        (⇑g : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm := by
  constructor
  · rintro ⟨m, hm, ψ, B, hψ, hψ₂, hfix⟩
    let : NeZero m := ⟨by omega⟩
    let L := N * m
    let : NeZero L := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne m)⟩
    let hN : N ∣ L := dvd_mul_right _ _
    let hmL : m ∣ L := dvd_mul_left _ _
    have hχ : DirichletCharacter.changeLevel hN ε = DirichletCharacter.changeLevel hN ε *
        (DirichletCharacter.changeLevel hmL ψ) ^ 2 := by
      rw [← map_pow, hψ₂, map_one, mul_one]
    obtain ⟨F, hF, hFε, hlevel, hform⟩ := tauceti_primitiveTwist_level_eq_of_flt_primitivePackets
      hg hg ψ hN hmL hN hχ B
      (fun q hq hqL hqB => (hfix q hq (hqL.coprime_dvd_right hN) (hqL.coprime_dvd_right hmL) hqB).symm)
    exact ⟨m, hm, ψ, F, hψ, hψ₂, hF, hFε, hlevel, hform⟩
  · rintro ⟨m, hm, ψ, F, hψ, hψ₂, hF, _, _, hform⟩
    let : NeZero m := ⟨by omega⟩
    refine ⟨m, hm, ψ, ∅, hψ, hψ₂, fun q hq hqN hqm _ => ?_⟩
    rw [← hF]
    change ψ (q : ZMod m) * (UpperHalfPlane.qExpansion 1 F.toCuspForm).coeff q =
      (UpperHalfPlane.qExpansion 1 F.toCuspForm).coeff q
    rw [← F.qExpansion_coeff_primitiveTwist ψ hq hqN hqm]
    exact congrArg (fun z : UpperHalfPlane → ℂ => (UpperHalfPlane.qExpansion 1 z).coeff q)
      (by rw [← hform, hF])

/-- Cofinite vanishing at inert primes for a negative fundamental
discriminant implies the project's CM predicate on the associated newform. -/
theorem exists_hasCMBy_of_inert_vanishing
    {N : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) 2}
    (hg : CuspForm.IsPrimitiveForm ε g)
    {d : ℤ} (hd : Int.IsFundamentalDiscr d) (hd₀ : d < 0) (B : Finset ℕ)
    (hvan : ∀ q : ℕ, q.Prime → q.Coprime N → q ∉ B →
      kroneckerSym d (q : ℤ) = -1 → qCoeff g q = 0) :
    ∃ F : Newform N 2, F.toCuspForm = g ∧ F.dirichletLift = ε ∧
      CMThetaForms.HasCMBy F d.natAbs := by
  obtain ⟨F, hF, hFε⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm hg
  have he : -(d.natAbs : ℤ) = d := by omega
  have hd' : Int.IsFundamentalDiscr (-(d.natAbs : ℤ)) := he.symm ▸ hd
  refine ⟨F, hF, hFε, IdealCharacters.hasCMBy_of_inert_away hd' F B ?_⟩
  intro q hq hqN hqB hqsign
  change qCoeff F.toCuspForm q = 0
  rw [hF]
  rw [he] at hqsign
  exact hvan q hq hqN hqB hqsign

/-- Complex conjugation of the Fourier coefficients preserves the existence
of a quadratic Dirichlet self-twist. -/
theorem hasQuadraticDirichletSelfTwist_iff_of_conj_coefficients
    {N : ℕ} {g g' : CuspForm (Gamma1 N) 2}
    (hq : ∀ n : ℕ, qCoeff g' n = starRingEnd ℂ (qCoeff g n)) :
    HasQuadraticDirichletSelfTwist g' ↔ HasQuadraticDirichletSelfTwist g := by
  have h {f f' : CuspForm (Gamma1 N) 2}
      (hc : ∀ n : ℕ, qCoeff f' n = starRingEnd ℂ (qCoeff f n)) :
      HasQuadraticDirichletSelfTwist f → HasQuadraticDirichletSelfTwist f' := by
    rintro ⟨m, hm, ψ, B, hψ, hψ₂, hfix⟩
    refine ⟨m, hm, ψ, B, hψ, hψ₂, fun q hq hqN hqm hqB => ?_⟩
    let u := ZMod.unitOfCoprime q hqm
    have hu := DFunLike.congr_fun hψ₂ (u : ZMod m)
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hu
    change ψ ((ZMod.unitOfCoprime q hqm : (ZMod m)ˣ) : ZMod m) ^ 2 = 1 at hu
    rw [ZMod.coe_unitOfCoprime] at hu
    have hreal : starRingEnd ℂ (ψ (q : ZMod m)) = ψ (q : ZMod m) := by
      rcases sq_eq_one_iff.mp hu with hs | hs
      · rw [hs, map_one]
      · rw [hs, map_neg, map_one]
    simpa only [map_mul, hreal, ← hc] using congrArg (starRingEnd ℂ) (hfix q hq hqN hqm hqB)
  refine ⟨h (fun n => ?_), h hq⟩
  rw [hq]
  exact (star_star _).symm

section ClassicallyNormalized

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
variable {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) 2}

local notation "I" => IntermediateTateEigencharacters N H S p k
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val
local notation "ρ" => intermediateTateEigenrepresentation N H S p k

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance (a : I) : AddCommGroup (heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val) :=
  Submodule.addCommGroup _

omit [IsTopologicalRing k] in
/-- A Galois self-twist of the classically normalized primitive block
forces vanishing of the original form's good inert coefficients. -/
theorem exists_inert_vanishing_of_classicallyNormalizedTate_quadraticSelfTwist
    (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
    (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)
    (f : (ev).range →+* k) (a : I)
    (ha : ∀ j, a.val j = f ((ev).rangeRestrict (conjugatePrimitivePacketPolynomial N S j)))
    (χ : Gal →* kˣ) (hc : Continuous (fun s : Gal => (χ s : k)))
    (hχ : χ ≠ 1) (hχ₂ : ∀ s, χ s ^ 2 = 1) (e : (ρ a).Equiv (scalarTwist (ρ a) χ)) :
    ∃ (d : ℤ) (_ : Int.IsFundamentalDiscr d) (B : Finset ℕ), 1 < d.natAbs ∧
      ∀ q : ℕ, q.Prime → q.Coprime N → q ∉ B → kroneckerSym d (q : ℤ) = -1 → qCoeff g q = 0 := by
  classical
  obtain ⟨b, _, hdim, _, hb, _, hF, _, _⟩ :=
    exists_classicallyNormalized_primitiveTateQuotient N S H p k hg hS htriv f
  have he : b = a := Subtype.ext (funext fun j => (hb j).trans (ha j).symm)
  subst b
  let B := insert p hS.toFinset
  have htrace (q : ℕ) (hq : q.Prime) (hqN : q.Coprime N) (hqB : q ∉ B)
      (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
      (s : Gal) (hs : A.IsFrobeniusAt s q) (ht : LinearMap.trace k (E a) (ρ a s) = 0) : qCoeff g q = 0 := by
    have hqS : q ∉ S := fun h => hqB (Finset.mem_insert_of_mem (hS.mem_toFinset.mpr h))
    have hqp : q ≠ p := fun h => hqB (h ▸ Finset.mem_insert_self _ _)
    have hqN' := hq.coprime_iff_not_dvd.mp hqN
    let j : GoodHeckeGen N S := .inl ⟨q, hq, hqN', hqS⟩
    let u := ZMod.unitOfCoprime q hqN
    let t := f ((ev).rangeRestrict (MvPolynomial.X j))
    let δ := f ((ev).rangeRestrict (MvPolynomial.X (.inr u)))
    have hpoly := hF q hq hqS hqN' hqp A hA s hs
    have ht' : LinearMap.trace k (E a) (ρ a s) = t :=
      (trace_det_of_rankTwo_charpoly (ρ a s) t ((q : k) * δ) hdim hpoly).1
    rw [ht] at ht'
    have hz := (primitivePacket_specialization_injective N H S p k (dvd_refl N) hg htriv f)
      (ht'.symm.trans (map_zero f).symm)
    have hcoeff := congrArg Subtype.val hz
    change (ev) (MvPolynomial.X j) = 0 at hcoeff
    rw [MvPolynomial.eval₂Hom_X'] at hcoeff
    exact hcoeff
  obtain ⟨d, hd, hdm, hz⟩ :=
    exists_inert_vanishing_of_quadraticTateSelfTwist (ρ a) B htrace χ hc hχ hχ₂ e
  exact ⟨d, hd, B, hdm, hz⟩

omit [IsTopologicalRing k] in
/-- The arithmetic primitive block in classical normalization has no
continuous quadratic self-twist when the form has no classical one. -/
theorem classicallyNormalizedTate_no_quadraticSelfTwist
    (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
    (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)
    (f : (ev).range →+* k) (a : I)
    (ha : ∀ j, a.val j = f ((ev).rangeRestrict (conjugatePrimitivePacketPolynomial N S j)))
    (hno : ¬ HasQuadraticDirichletSelfTwist g)
    (χ : Gal →* kˣ) (hc : Continuous (fun s : Gal => (χ s : k)))
    (hχ : χ ≠ 1) (hχ₂ : ∀ s, χ s ^ 2 = 1) :
    IsEmpty ((ρ a).Equiv (scalarTwist (ρ a) χ)) := by
  refine ⟨fun e => hno ?_⟩
  obtain ⟨d, hd, B, hdm, hz⟩ := exists_inert_vanishing_of_classicallyNormalizedTate_quadraticSelfTwist
    N H S p k hg hS htriv f a ha χ hc hχ hχ₂ e
  exact hasQuadraticDirichletSelfTwist_of_inert_vanishing hd hdm B hz

/-- The arithmetic primitive block in the classical normalization of its
Frobenius polynomial is irreducible on every open subgroup when it is
ordinarily irreducible and the form has no quadratic Dirichlet self-twist. -/
theorem irreducible_on_open_subgroup_of_classicallyNormalized_no_quadraticDirichletSelfTwist
    (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
    (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)
    (f : (ev).range →+* k) (a : I)
    (ha : ∀ j, a.val j = f ((ev).rangeRestrict (conjugatePrimitivePacketPolynomial N S j)))
    (hc : Continuous (algebraMap ℤ_[p] k)) (hirr : Representation.IsIrreducible (ρ a))
    (hno : ¬ HasQuadraticDirichletSelfTwist g) (D : Subgroup Gal) (hD : IsOpen (D : Set Gal)) :
    Representation.IsIrreducible ((ρ a).comp D.subtype) := by
  obtain ⟨g', _, hq⟩ := CuspForm.exists_gamma1_apply_eq_conj_and_qCoeff_eq_conj N 2 g
  have hg' := CuspForm.isPrimitiveForm_inv_of_qCoeff_eq_conj N 2 ε g hg g' hq
  have htriv' (u : (ZMod N)ˣ) (hu : u ∈ H) :
      DirichletCharacter.changeLevel (dvd_refl N) ε⁻¹ (u : ZMod N) = 1 := by
    have h := htriv u hu
    rw [DirichletCharacter.changeLevel_self] at h ⊢
    rw [MulChar.inv_apply_eq_inv', h, inv_one]
  let ev' := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε⁻¹ g')
  let f' := f.comp (Subring.inclusion (conjugatePrimitivePacket_range_le N S hg hq) : ev'.range →+* (ev).range)
  let a' := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg' htriv' f'
  have he : a' = a := by
    apply Subtype.ext
    funext j
    rw [ha]
    change f _ = f _
    apply congrArg f
    apply Subtype.ext
    exact (eval_conjugatePrimitivePacketPolynomial N S hg hq j).symm
  have hirr' : Representation.IsIrreducible (ρ a') := he.symm ▸ hirr
  have hno' : ¬ HasQuadraticDirichletSelfTwist g' := fun h =>
    hno ((hasQuadraticDirichletSelfTwist_iff_of_conj_coefficients hq).mp h)
  exact he ▸ irreducible_on_open_subgroup_of_no_quadraticDirichletSelfTwist N H S p k
    hg' hS htriv' f' hc hirr' hno' D hD

end ClassicallyNormalized

#print axioms hasQuadraticDirichletSelfTwist_iff_primitiveTwist_eq
#print axioms exists_hasCMBy_of_inert_vanishing
#print axioms hasQuadraticDirichletSelfTwist_iff_of_conj_coefficients
#print axioms exists_inert_vanishing_of_classicallyNormalizedTate_quadraticSelfTwist
#print axioms classicallyNormalizedTate_no_quadraticSelfTwist
#print axioms irreducible_on_open_subgroup_of_classicallyNormalized_no_quadraticDirichletSelfTwist

end
end Paper60.OggPort
