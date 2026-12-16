import CheckGaloisCharacterCyclotomicConductor
import CheckPrimitiveIrreducibilityProjectiveTrace
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.PrimitiveDiscriminant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open ModularCurve ModularFormClass Paper60.OggHecke Polynomial Representation
open TauCeti TauCeti.Multiquadratic
open scoped TensorProduct

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

/-- A classical quadratic self-twist detected by the Fourier coefficients at
all but finitely many primes away from the level and the conductor. -/
def HasQuadraticDirichletSelfTwist {N : ℕ} (g : CuspForm (CongruenceSubgroup.Gamma1 N) 2) : Prop :=
  ∃ (m : ℕ) (_ : 1 < m) (ψ : DirichletCharacter ℂ m) (B : Finset ℕ),
    ψ.IsPrimitive ∧ ψ ^ 2 = 1 ∧
    ∀ q : ℕ, q.Prime → q.Coprime N → q.Coprime m → q ∉ B →
      ψ (q : ZMod m) * qCoeff g q = qCoeff g q

/-- A nontrivial continuous quadratic Galois character has a nontrivial
fundamental discriminant and the corresponding Kronecker signs on Frobenius. -/
theorem exists_fundamentalDiscr_of_quadraticGaloisCharacter
    {k : Type} [Field k] [CharZero k] [TopologicalSpace k] [T1Space k]
    (χ : Gal →* kˣ) (hc : Continuous (fun s : Gal => (χ s : k)))
    (hχ : χ ≠ 1) (hχ₂ : ∀ s, χ s ^ 2 = 1) :
    ∃ (d : ℤ) (_ : Int.IsFundamentalDiscr d), 1 < d.natAbs ∧
      ∀ q : ℕ, q.Prime → q.Coprime d.natAbs →
        ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime q →
          ∀ s : Gal, A.IsFrobeniusAt s q → (χ s : k) = (kroneckerSym d (q : ℤ) : k) := by
  obtain ⟨m, hm, κ, ε, hε, hε₂, hfactor⟩ :=
    exists_primitiveQuadraticDirichletCharacter χ hc hχ₂
  let : NeZero m := ⟨hm.ne'⟩
  have hm₁ : 1 < m := by
    by_contra! h
    have hc : ε.conductor = 1 := hε.trans (by omega)
    have hε₁ := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc
    exact hχ ((dirichletCharacter_eq_one_iff_galoisCharacter_eq_one χ κ ε hfactor).mp hε₁)
  have hequad : ε.IsQuadratic := by
    intro x
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      have hh := DFunLike.congr_fun hε₂ (u : ZMod m)
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hh
      exact Or.inr (sq_eq_one_iff.mp hh)
    · exact Or.inl (ε.map_nonunit hx)
  obtain ⟨d, ⟨hd, hdm, hval⟩, _⟩ := hequad.existsUnique_isFundamentalDiscr_apply_eq
  have hdm' := hdm.trans hε
  subst m
  refine ⟨d, hd, hm₁, fun q hq hqd A hA s hs => ?_⟩
  let : Fact q.Prime := ⟨hq⟩
  rw [galoisCharacter_of_isFrobeniusAt_of_primitiveDirichletCharacter χ κ ε hfactor
    (hq.coprime_iff_not_dvd.mp hqd) A hA s hs]
  have hv := hval (q : ℤ) (Nat.isCoprime_iff_coprime.mpr hqd)
  rw [fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast] at hv
  simpa only [Int.cast_natCast] using hv

/-- Trace comparison with a quadratic self-twist forces cofinite vanishing
at the inert primes of its fundamental discriminant. -/
theorem exists_inert_vanishing_of_quadraticTateSelfTwist
    {N : ℕ} {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
    {k V : Type} [Field k] [CharZero k] [TopologicalSpace k] [T1Space k]
    [AddCommGroup V] [Module k V] (ρ : Representation k Gal V) (B : Finset ℕ)
    (htrace : ∀ q : ℕ, q.Prime → q.Coprime N → q ∉ B →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime q →
        ∀ s : Gal, A.IsFrobeniusAt s q → LinearMap.trace k V (ρ s) = 0 → qCoeff g q = 0)
    (χ : Gal →* kˣ) (hc : Continuous (fun s : Gal => (χ s : k)))
    (hχ : χ ≠ 1) (hχ₂ : ∀ s, χ s ^ 2 = 1)
    (e : (ρ).Equiv (scalarTwist ρ χ)) :
    ∃ (d : ℤ) (_ : Int.IsFundamentalDiscr d), 1 < d.natAbs ∧
      ∀ q : ℕ, q.Prime → q.Coprime N → q ∉ B → kroneckerSym d (q : ℤ) = -1 → qCoeff g q = 0 := by
  obtain ⟨d, hd, hdm, hχF⟩ :=
    exists_fundamentalDiscr_of_quadraticGaloisCharacter χ hc hχ hχ₂
  refine ⟨d, hd, hdm, fun q hq hqN hqB hqsign => ?_⟩
  have hqd : q.Coprime d.natAbs := by
    have h : d.gcd q = 1 := by
      by_contra he
      have hz := kroneckerSym_eq_zero_iff.mpr he
      rw [hqsign] at hz
      contradiction
    rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] at h
    exact Nat.coprime_iff_gcd_eq_one.mpr h
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨A, s, hA, hs⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨q, hq⟩
  have hz : (χ s : k) = -1 := by rw [hχF q hq hqd A hA s hs, hqsign]; norm_num
  have he := Representation.Equiv.conj_apply_self s e
  change e.toLinearEquiv.conj (ρ s) = scalarTwist ρ χ s at he
  have ht := LinearMap.trace_conj' (ρ s) e.toLinearEquiv
  rw [he, scalarTwist_apply, map_smul, smul_eq_mul, hz, neg_one_mul] at ht
  exact htrace q hq hqN hqB A hA s hs (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp ht.symm))

/-- The nontrivial Kronecker character of a fundamental discriminant gives
a classical self-twist whenever its inert good coefficients vanish cofinitely. -/
theorem hasQuadraticDirichletSelfTwist_of_inert_vanishing
    {N : ℕ} {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2} {d : ℤ}
    (hd : Int.IsFundamentalDiscr d) (hd₁ : 1 < d.natAbs) (B : Finset ℕ)
    (hvan : ∀ q : ℕ, q.Prime → q.Coprime N → q ∉ B →
      kroneckerSym d (q : ℤ) = -1 → qCoeff g q = 0) :
    HasQuadraticDirichletSelfTwist g := by
  let ψ := fundamentalDiscriminantCharCast ℂ d hd
  refine ⟨d.natAbs, hd₁, ψ, B, isPrimitive_fundamentalDiscriminantCharCast hd,
    (fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) hd).sq_eq_one, ?_⟩
  intro q hq hqN hqd hqB
  have hψ : ψ (q : ZMod d.natAbs) = (kroneckerSym d (q : ℤ) : ℂ) := by
    change ((fundamentalDiscriminantChar d hd (q : ZMod d.natAbs) : ℤ) : ℂ) = _
    simpa only [Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ℂ)) (fundamentalDiscriminantChar_intCast hd (q : ℤ))
  rcases kroneckerSym_trichotomy d (q : ℤ) with hz | ho | hn
  · have hunit := ((ZMod.unitOfCoprime q hqd).isUnit.map ψ).ne_zero
    rw [ZMod.coe_unitOfCoprime, hψ, hz, Int.cast_zero] at hunit
    exact (hunit rfl).elim
  · rw [hψ, ho, Int.cast_one, one_mul]
  · rw [hvan q hq hqN hqB hn, mul_zero]

section Primitive

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k]
variable {ε : DirichletCharacter ℂ N} {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
  (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
  (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)

local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
variable (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)).range →+* k)
local notation "a" => intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv f
local notation "E" => heckeEigenspace (intermediateGoodTateOperator N H S p k) (Subtype.val a)
local notation "ρ" => intermediateTateEigenrepresentation N H S p k a

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance : AddCommGroup E := Submodule.addCommGroup _
local instance : Module.Free k E := Module.Free.of_divisionRing _ _

include H hg hS htriv f

omit [TopologicalSpace k] [T2Space k] in
/-- For the native primitive Tate block the trace includes an inverse
diamond factor. A zero trace still forces the original Fourier coefficient to vanish. -/
theorem qCoeff_eq_zero_of_primitiveTate_trace_eq_zero
    {q : ℕ} (hq : q.Prime) (hqN : q.Coprime N) (hqS : q ∉ S) (hqp : q ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
    (s : Gal) (hs : A.IsFrobeniusAt s q) (ht : LinearMap.trace k E (ρ s) = 0) :
    qCoeff g q = 0 := by
  let j : GoodHeckeGen N S := .inl ⟨q, hq, hq.coprime_iff_not_dvd.mp hqN, hqS⟩
  let u := ZMod.unitOfCoprime q hqN
  let ψ := primitivePacketDiamondCharacter N S k (dvd_refl N) f
  let t := f ((ev).rangeRestrict (MvPolynomial.X j))
  have hd : (Subtype.val a) (.inr u) ≠ 0 := (Group.isUnit u |>.map ψ).ne_zero
  have hdiv : (N / N).divisors.card = 1 := by simp [Nat.div_self (NeZero.pos N)]
  have hdim := finrank_intermediateTateEigenspace_of_primitivePacket N H S p k hS
    (dvd_refl N) hg htriv f
  rw [hdiv, mul_one] at hdim
  have hpoly := intermediateTateEigenrepresentation_charpoly_frobenius_of_primitivePacket
    N H S p k (dvd_refl N) hg hS htriv f hq hqS (hq.coprime_iff_not_dvd.mp hqN) hqp A hA s hs
  change LinearMap.charpoly (ρ s) =
    (X ^ 2 - C (t / (Subtype.val a) (.inr u)) * X +
      C ((q : k) / (Subtype.val a) (.inr u))) ^ (N / N).divisors.card at hpoly
  rw [hdiv, pow_one] at hpoly
  have ht' := (trace_det_of_rankTwo_charpoly (ρ s) _ _ hdim hpoly).1
  rw [ht, eq_comm, div_eq_zero_iff, or_iff_left hd] at ht'
  have hz := (primitivePacket_specialization_injective N H S p k (dvd_refl N) hg htriv f)
    (ht'.trans (map_zero f).symm)
  have hcoeff := congrArg Subtype.val hz
  change (ev) (MvPolynomial.X j) = 0 at hcoeff
  rw [MvPolynomial.eval₂Hom_X'] at hcoeff
  exact hcoeff

/-- At every level and nebentypus, a self-twist of the native primitive Tate
block gives cofinite inert vanishing for the same form's Fourier coefficients. -/
theorem exists_inert_vanishing_of_primitiveTate_quadraticSelfTwist
    (χ : Gal →* kˣ) (hc : Continuous (fun s : Gal => (χ s : k)))
    (hχ : χ ≠ 1) (hχ₂ : ∀ s, χ s ^ 2 = 1)
    (e : (ρ).Equiv (scalarTwist ρ χ)) :
    ∃ (d : ℤ) (_ : Int.IsFundamentalDiscr d), 1 < d.natAbs ∧
      ∀ q : ℕ, q.Prime → q.Coprime N → q ∉ S → q ≠ p →
        kroneckerSym d (q : ℤ) = -1 → qCoeff g q = 0 := by
  classical
  let B := insert p hS.toFinset
  have htrace (q : ℕ) (hq : q.Prime) (hqN : q.Coprime N) (hqB : q ∉ B)
      (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
      (s : Gal) (hs : A.IsFrobeniusAt s q) (ht : LinearMap.trace k E (ρ s) = 0) : qCoeff g q = 0 :=
    qCoeff_eq_zero_of_primitiveTate_trace_eq_zero N H S p k hg hS htriv f hq hqN
      (fun h => hqB (Finset.mem_insert_of_mem (hS.mem_toFinset.mpr h)))
      (fun h => hqB (h ▸ Finset.mem_insert_self _ _)) A hA s hs ht
  obtain ⟨d, hd, hdm, hz⟩ := exists_inert_vanishing_of_quadraticTateSelfTwist ρ B htrace χ hc hχ hχ₂ e
  exact ⟨d, hd, hdm, fun q hq hqN hqS hqp =>
    hz q hq hqN (by simpa only [B, Finset.mem_insert, hS.mem_toFinset, not_or] using And.intro hqp hqS)⟩

/-- A primitive Tate block whose form has no classical quadratic self-twist
has no nontrivial continuous quadratic Galois self-twist. -/
theorem primitiveTate_no_quadraticSelfTwist
    (hno : ¬ HasQuadraticDirichletSelfTwist g)
    (χ : Gal →* kˣ) (hc : Continuous χ) (hχ : χ ≠ 1) (hχ₂ : ∀ s, χ s ^ 2 = 1) :
    IsEmpty ((ρ).Equiv (scalarTwist ρ χ)) := by
  classical
  refine ⟨fun e => hno ?_⟩
  obtain ⟨d, hd, hdm, hz⟩ :=
    exists_inert_vanishing_of_primitiveTate_quadraticSelfTwist N H S p k hg hS htriv f
      χ (Units.continuous_val.comp hc) hχ hχ₂ e
  apply hasQuadraticDirichletSelfTwist_of_inert_vanishing hd hdm (insert p hS.toFinset)
  intro q hq hqN hqB
  exact hz q hq hqN (fun h => hqB (Finset.mem_insert_of_mem (hS.mem_toFinset.mpr h)))
    (fun h => hqB (h ▸ Finset.mem_insert_self _ _))

/-- At every level and nebentypus, ordinary irreducibility and absence of
classical quadratic self-twists imply irreducibility on every open subgroup. -/
theorem irreducible_on_open_subgroup_of_no_quadraticDirichletSelfTwist
    [IsTopologicalRing k] (hc : Continuous (algebraMap ℤ_[p] k))
    (hirr : Representation.IsIrreducible ρ) (hno : ¬ HasQuadraticDirichletSelfTwist g)
    (D : Subgroup Gal) (hD : IsOpen (D : Set Gal)) :
    Representation.IsIrreducible ((ρ).comp D.subtype) :=
  irreducible_on_open_subgroup_of_primitivePacket N H S p k hc hS hg htriv f hirr
    (primitiveTate_no_quadraticSelfTwist N H S p k hg hS htriv f hno) D hD

end Primitive

#print axioms exists_fundamentalDiscr_of_quadraticGaloisCharacter
#print axioms exists_inert_vanishing_of_quadraticTateSelfTwist
#print axioms hasQuadraticDirichletSelfTwist_of_inert_vanishing
#print axioms qCoeff_eq_zero_of_primitiveTate_trace_eq_zero
#print axioms exists_inert_vanishing_of_primitiveTate_quadraticSelfTwist
#print axioms primitiveTate_no_quadraticSelfTwist
#print axioms irreducible_on_open_subgroup_of_no_quadraticDirichletSelfTwist

end
end Paper60.OggPort
