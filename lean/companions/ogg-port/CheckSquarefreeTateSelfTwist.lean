import CheckPrimitiveNewformRepresentationTauCeti
import CheckPrimitiveNewformRepresentation
import CheckRankTwoRestriction
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Paper60.CharacterHeckeWork.CMNext.SquarefreeTwist
import TauCeti.NumberTheory.ModularForms.Newforms.Twist

/-! Strong multiplicity one removes the finite set of exceptional good
primes from the squarefree-level quadratic self-twist obstruction. -/

set_option autoImplicit false

namespace Paper60.OggPort

open HeckeRing.GL2 ModularFormClass UpperHalfPlane AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.CharacterHeckeWork.CMNext

open scoped TensorProduct

noncomputable section

/-- A cofinite quadratic self-twist of a trivial-character squarefree newform
would be its primitive twist at every good prime, contradicting the Fricke
calculation. -/
theorem false_of_tauceti_squarefree_quadraticSelfTwist
    {N m : ℕ} [NeZero N] [NeZero m] (f : Newform N 2)
    (hχ : f.χ = 1) (hN : Squarefree N) (hm : 1 < m)
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hψsq : ψ ^ 2 = 1)
    (B : Finset ℕ)
    (hfix : ∀ q : ℕ, q.Prime → q.Coprime N → q.Coprime m → q ∉ B →
      ψ (q : ZMod m) * qCoeff f.toCuspForm q = qCoeff f.toCuspForm q) : False := by
  let L := N * m
  let hNL : N ∣ L := dvd_mul_right _ _
  let hmL : m ∣ L := dvd_mul_left _ _
  let : NeZero L := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne m)⟩
  have he : (ψ.toUnitHom.comp (ZMod.unitsMap hmL)) ^ 2 = 1 := by
    ext d
    let u := ZMod.unitsMap hmL d
    have hh := DFunLike.congr_fun hψsq (u : ZMod m)
    rw [MulChar.pow_apply_coe, MulChar.one_apply u.isUnit] at hh
    simpa only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
      Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom, u] using hh
  obtain ⟨_, hform⟩ := f.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist
    ψ f hNL hNL hmL (by rw [he]; ext u; simp) (S := B)
    (fun q hq hqL hqB => (hfix q hq (hqL.coprime_dvd_right hNL)
      (hqL.coprime_dvd_right hmL) hqB).symm)
  refine not_forall_good_prime_eq_quadratic_twist f hχ hN hm ψ hψ hψsq (fun q hq hqN hqm => ?_)
  rw [← f.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqN]
  change ψ (q : ZMod m) * (qExpansion 1 f.toCuspForm).coeff q = _
  rw [← f.qExpansion_coeff_primitiveTwist ψ hq hqN hqm]
  exact congrArg (fun z : UpperHalfPlane → ℂ => (qExpansion 1 z).coeff q) hform.symm

/-- The same cofinite obstruction for the exact FLT primitive form underlying
the arithmetic Tate block. -/
theorem false_of_flt_squarefree_quadraticSelfTwist
    {N m : ℕ} [NeZero N] [NeZero m] {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
    (hg : CuspForm.IsPrimitiveForm 1 g) (hN : Squarefree N) (hm : 1 < m)
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hψsq : ψ ^ 2 = 1)
    (B : Finset ℕ)
    (hfix : ∀ q : ℕ, q.Prime → q.Coprime N → q.Coprime m → q ∉ B →
      ψ (q : ZMod m) * qCoeff g q = qCoeff g q) : False := by
  obtain ⟨f, hf, hχ⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm hg
  have hfχ : f.χ = 1 := by
    rw [← f.dirichletLift_toUnitHom, hχ]
    ext u
    exact MulChar.one_apply u.isUnit
  exact false_of_tauceti_squarefree_quadraticSelfTwist f hfχ hN hm ψ hψ hψsq B
    (by simpa only [hf] using hfix)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- At trivial nebentypus, the actual primitive block has Frobenius trace
equal to the specialized good Hecke coefficient. -/
theorem primitiveTate_trace_frobenius_of_trivialNebentypus
    (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
    {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
    (hg : CuspForm.IsPrimitiveForm 1 g) (hS : S.Finite)
    (htriv : ∀ u ∈ H, DirichletCharacter.changeLevel (dvd_refl N)
      (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1)
    (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) 1 g)).range →+* k)
    {q : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N) (hqS : q ∉ S) (hqp : q ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
    (s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hs : A.IsFrobeniusAt s q) :
    let a := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv f
    LinearMap.trace k (heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val)
      (intermediateTateEigenrepresentation N H S p k a s) = a.val (.inl ⟨q, hq, hqN, hqS⟩) := by
  let a := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv f
  let W := heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val
  let : AddCommGroup W := Submodule.addCommGroup _
  let : Module.Free k W := Module.Free.of_divisionRing k W
  let : Module.Finite ℤ_[p] (TateModule p (JH N H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
  let : FiniteDimensional k W := inferInstance
  let F := intermediateTateEigenrepresentation N H S p k a s
  let t := a.val (.inl ⟨q, hq, hqN, hqS⟩)
  let d := ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqN)
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) 1 g)
  have hd : a.val (.inr d) = 1 := by
    change f (ev.rangeRestrict (MvPolynomial.X (.inr d))) = 1
    rw [← map_one f]
    congr 1
    apply Subtype.ext
    change ev (MvPolynomial.X (.inr d)) = 1
    rw [MvPolynomial.eval₂Hom_X']
    change DirichletCharacter.changeLevel (dvd_refl N) (1 : DirichletCharacter ℂ N) (d : ZMod N) = 1
    rw [DirichletCharacter.changeLevel_self, MulChar.one_apply d.isUnit]
  have hdiv : (N / N).divisors.card = 1 := by simp [Nat.div_self (NeZero.pos N)]
  have hdim : Module.finrank k W = 2 := by
    have hh := finrank_intermediateTateEigenspace_of_primitivePacket N H S p k hS
      (dvd_refl N) hg htriv f
    change Module.finrank k W = 2 * (N / N).divisors.card at hh
    simpa only [hdiv, mul_one] using hh
  have hc := intermediateTateEigenrepresentation_charpoly_frobenius_of_primitivePacket
    N H S p k (dvd_refl N) hg hS htriv f hq hqS hqN hqp A hA s hs
  change LinearMap.charpoly (R := k) (M := W) F =
    (Polynomial.X ^ 2 - Polynomial.C (t / a.val (.inr d)) * Polynomial.X +
      Polynomial.C ((q : k) / a.val (.inr d))) ^ (N / N).divisors.card at hc
  rw [hdiv, pow_one, hd, div_one, div_one] at hc
  exact (trace_det_of_rankTwo_charpoly (V := W) F t (q : k) hdim hc).1

private theorem trace_eq_twist_signed {G k E : Type*} [Group G] [Field k]
    [AddCommGroup E] [Module k E] (ρ : Representation k G E) (χ : G →* kˣ)
    (e : (scalarTwist ρ χ).Equiv ρ) (s : G) (hs : (χ s : k) = -1) :
    LinearMap.trace k E (ρ s) = -LinearMap.trace k E (ρ s) := by
  have ht := LinearMap.trace_conj' (scalarTwist ρ χ s) e.toLinearEquiv
  have he := Representation.Equiv.conj_apply_self s e
  change e.toLinearEquiv.conj (scalarTwist ρ χ s) = ρ s at he
  rw [he, scalarTwist_apply, map_smul, smul_eq_mul, hs, neg_one_mul] at ht
  exact ht

section SquarefreeTate

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
variable {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
variable (hg : CuspForm.IsPrimitiveForm 1 g) (hS : S.Finite)
variable (htriv : ∀ u ∈ H, DirichletCharacter.changeLevel (dvd_refl N)
  (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1)

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) 1 g)
variable (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket N S (dvd_refl N) 1 g)).range →+* k)
variable {W : Type} [AddCommGroup W] [Module k W]
variable (ρ : Representation k Gal W)

omit [IsAlgClosed k] [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
include H hg hS htriv in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- A nontrivial primitive Dirichlet quadratic character with the specified
Frobenius signs cannot give a self-twist of this squarefree primitive block. -/
theorem not_primitiveTate_quadraticSelfTwist_of_squarefree
    (htrace : ∀ (q : ℕ) (hq : q.Prime) (hqN : ¬ q ∣ N) (hqS : q ∉ S), q ≠ p →
      ∀ (A : ValuationSubring (AlgebraicClosure ℚ)), A.LiesOverPrime q →
      ∀ (s : Gal), A.IsFrobeniusAt s q →
        LinearMap.trace k W (ρ s) = f ((ev).rangeRestrict (MvPolynomial.X (.inl ⟨q, hq, hqN, hqS⟩))))
    (hN : Squarefree N) (χ : Gal →* kˣ)
    {m : ℕ} [NeZero m] (hm : 1 < m) (ψ : DirichletCharacter ℂ m)
    (hψ : ψ.IsPrimitive) (hψsq : ψ ^ 2 = 1)
    (hFrob : ∀ (q : ℕ), q.Prime → q.Coprime m →
      ∀ (A : ValuationSubring (AlgebraicClosure ℚ)), A.LiesOverPrime q →
      ∀ (s : Gal), A.IsFrobeniusAt s q → ψ (q : ZMod m) = -1 → (χ s : k) = -1) :
    ¬ Nonempty ((scalarTwist ρ χ).Equiv ρ) := by
  classical
  rintro ⟨e⟩
  let B := insert p hS.toFinset
  apply false_of_flt_squarefree_quadraticSelfTwist hg hN hm ψ hψ hψsq B
  intro q hq hqN hqm hqB
  have hqp : q ≠ p := fun h => hqB (h ▸ Finset.mem_insert_self _ _)
  have hqS : q ∉ S := fun h => hqB (Finset.mem_insert_of_mem (hS.mem_toFinset.mpr h))
  have hsquare : ψ (q : ZMod m) ^ 2 = 1 := by
    let u := ZMod.unitOfCoprime q hqm
    have hh := DFunLike.congr_fun hψsq (u : ZMod m)
    rw [MulChar.pow_apply_coe, MulChar.one_apply u.isUnit] at hh
    simpa only [u, ZMod.coe_unitOfCoprime] using hh
  rcases sq_eq_one_iff.mp hsquare with hplus | hminus
  · rw [hplus, one_mul]
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨A, s, hA, hs⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨q, hq⟩
  have hsign := hFrob q hq hqm A hA s hs hminus
  let j : GoodHeckeGen N S := .inl ⟨q, hq, hq.coprime_iff_not_dvd.mp hqN, hqS⟩
  have ht := trace_eq_twist_signed ρ χ e s hsign
  have hqtrace : LinearMap.trace k W (ρ s) = f ((ev).rangeRestrict (MvPolynomial.X j)) :=
    htrace q hq (hq.coprime_iff_not_dvd.mp hqN) hqS hqp A hA s hs
  rw [hqtrace] at ht
  have hz : f ((ev).rangeRestrict (MvPolynomial.X j)) = 0 :=
    add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp ht)
  have hz' : (ev).rangeRestrict (MvPolynomial.X j) = 0 :=
    (primitivePacket_specialization_injective N H S p k (dvd_refl N) hg htriv f)
      (hz.trans (map_zero f).symm)
  have hcoeff : qCoeff g q = 0 := by
    have he := congrArg Subtype.val hz'
    change ev (MvPolynomial.X j) = 0 at he
    rw [MvPolynomial.eval₂Hom_X'] at he
    exact he
  rw [hcoeff, mul_zero]

end SquarefreeTate

#print axioms trace_eq_twist_signed
#print axioms primitiveTate_trace_frobenius_of_trivialNebentypus
#print axioms not_primitiveTate_quadraticSelfTwist_of_squarefree

#print axioms false_of_tauceti_squarefree_quadraticSelfTwist
#print axioms false_of_flt_squarefree_quadraticSelfTwist

end
end Paper60.OggPort
