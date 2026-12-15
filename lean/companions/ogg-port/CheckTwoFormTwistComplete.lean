import CheckTwoFormTwist
import CheckTwoFormTwistSpecialization
import CheckSquarefreeQuadraticConductor
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.Padics.Cardinality

/-! No primitive quadratic twists between constituents of squarefree X₀.
The comparison uses the given Dirichlet character at every good Frobenius
and one common coefficient embedding for the two Hecke eigensystems. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Polynomial Representation
open Paper60.CharacterHeckeWork.CMNext ModularFormClass
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section General

variable {M : ℕ} [NeZero M] {S : Set ℕ} {p : ℕ} [Fact p.Prime] {hS : S.Finite}
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I" => IntermediateTateEigencharacters M H₀ S p k
local notation "Packet" => IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S)
  (p := p) (k := k) hS

/-- Frobenius on the primitive constituent has the good Hecke trace of
the corresponding ambient character. The native diamond is trivial on X₀. -/
theorem topPrimitivePacket_trace_frobenius {a : I} (P : Packet a)
    {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) (hqM : ¬ q ∣ M) (hqp : q ≠ p)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime q) (s : Gal)
    (hs : A.IsFrobeniusAt s q) :
    LinearMap.trace k P.Space (P.rep s) = a.val (.inl ⟨q, hq, hqM, hqS⟩) := by
  let _ : AddCommGroup P.Space := Submodule.addCommGroup _
  let _ : FiniteDimensional k P.Space := Module.finite_of_finrank_pos
    (by rw [P.finrank_space]; decide)
  have hqL : ¬ q ∣ P.level := fun hd => hqM (hd.trans P.level_dvd)
  have hqS₀ : q ∉ oldformLowerOmissions M S := fun h =>
    h.elim hqS (fun h => hqM (Nat.dvd_of_mem_primeFactors h))
  let t := P.lowerEigencharacter.val (.inl ⟨q, hq, hqL, hqS₀⟩)
  let d := P.lowerEigencharacter.val (.inr (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqL)))
  have ht : t = a.val (.inl ⟨q, hq, hqM, hqS⟩) := by
    have hh := oldformLowerEigencharacter_apply H₀ S p k P.level_dvd P.isPrimitive
      hS P.trivialOnSubgroup P.specialization (.inl ⟨q, hq, hqM, hqS⟩)
    rwa [P.eigencharacter_eq] at hh
  have hd : d = 1 := by
    let u := ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)
    have hh := oldformLowerEigencharacter_apply H₀ S p k P.level_dvd P.isPrimitive
      hS P.trivialOnSubgroup P.specialization (.inr u)
    dsimp only [u] at hh
    rw [oldformLowerGenerator_primeDiamond] at hh
    refine hh.trans ?_
    let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
      (primitivePacket M S P.level_dvd P.nebentypus P.form)
    have hone : ev.rangeRestrict (MvPolynomial.X (.inr u)) = 1 := by
      apply Subtype.ext
      change ev (MvPolynomial.X (.inr u)) = 1
      rw [MvPolynomial.eval₂Hom_X']
      exact P.trivialOnSubgroup u (Subgroup.mem_top u)
    change P.specialization (ev.rangeRestrict (MvPolynomial.X (.inr u))) = 1
    rw [hone, map_one]
  have hc := intermediateTateEigenrepresentation_charpoly_frobenius P.level
    ((H₀).map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p k P.lowerEigencharacter
    1 (by simpa only [mul_one] using P.finrank_space) hq hqS₀ hqL hqp A hA s hs
  change LinearMap.charpoly (R := k) (M := P.Space) (P.rep s) =
      (X ^ 2 - C (t / d) * X + C ((q : k) / d)) ^ 1 at hc
  rw [pow_one, hd, div_one, div_one] at hc
  exact (trace_det_of_rankTwo_charpoly (V := P.Space) (P.rep s) t (q : k) P.finrank_space hc).1.trans ht

/-- A nontrivial primitive quadratic twist cannot identify any two
primitive X₀ constituents at squarefree ambient level. -/
theorem not_squarefreeTop_quadraticTwist_of_embedding
    (ι : k →+* ℂ) (hM : Squarefree M) {a b : I} (P : Packet a) (Q : Packet b)
    {m : ℕ} [NeZero m] (hm : 1 < m) (κm : CyclotomicField m ℚ →ₐ[ℚ] ℚbar)
    (ε : DirichletCharacter k m) (hε : ε.IsPrimitive) (hε₂ : ε ^ 2 = 1) :
    ¬ Nonempty (Representation.Equiv (V := P.Space) (W := Q.Space)
        (scalarTwist (V := P.Space) P.rep
          (ε.toUnitHom.comp (levelCyclotomicCharacter m κm))) Q.rep) := by
  classical
  rintro ⟨e⟩
  let _ : AddCommGroup P.Space := Submodule.addCommGroup _
  let _ : AddCommGroup Q.Space := Submodule.addCommGroup _
  let _ : FiniteDimensional k P.Space := Module.finite_of_finrank_pos
    (by rw [P.finrank_space]; decide)
  let _ : FiniteDimensional k Q.Space := Module.finite_of_finrank_pos
    (by rw [Q.finrank_space]; decide)
  obtain ⟨D, hD, hD₀, f, hf, haf⟩ := exists_top_newform_of_fixed_embedding ι a
  obtain ⟨N, hN, hN₀, g, hg, hbg⟩ := exists_top_newform_of_fixed_embedding ι b
  let ψ : DirichletCharacter ℂ m := ε.ringHomComp ι
  have hψ : ψ.IsPrimitive := (DirichletCharacter.isPrimitive_ringHomComp_iff ε ι ι.injective).mpr hε
  have hψ₂ : ψ ^ 2 = 1 := by
    rw [show ψ = ε.ringHomComp ι from rfl, MulChar.ringHomComp_pow, hε₂, MulChar.ringHomComp_one]
  let B := insert p (hS.toFinset ∪ M.primeFactors)
  apply not_cofinite_quadratic_twist_of_squarefree f g hf hg
    (hM.squarefree_of_dvd hD) (hM.squarefree_of_dvd hN) hm ψ hψ hψ₂ B
  intro q hq _ _ hqm hqB
  have hqp : q ≠ p := fun h => hqB (h ▸ Finset.mem_insert_self _ _)
  have hqS : q ∉ S := fun h => hqB (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (hS.mem_toFinset.mpr h)))
  have hqM : ¬ q ∣ M := fun h => hqB (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq, h, NeZero.ne M⟩)))
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨A, s, hA, hs⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨q, hq⟩
  let χ := ε.toUnitHom.comp (levelCyclotomicCharacter m κm)
  have hχ := galoisCharacter_of_isFrobeniusAt_of_primitiveDirichletCharacter χ κm ε rfl
    (hq.coprime_iff_not_dvd.mp hqm) A hA s hs
  have ht := LinearMap.trace_conj' (scalarTwist (V := P.Space) P.rep χ s) e.toLinearEquiv
  have he := Representation.Equiv.conj_apply_self s e
  change e.toLinearEquiv.conj (scalarTwist (V := P.Space) P.rep χ s) = Q.rep s at he
  rw [he, scalarTwist_apply, map_smul, smul_eq_mul, hχ,
    topPrimitivePacket_trace_frobenius P hq hqS hqM hqp A hA s hs,
    topPrimitivePacket_trace_frobenius Q hq hqS hqM hqp A hA s hs] at ht
  change qCoeff g.toCuspForm q = ι (ε (q : ZMod m)) * qCoeff f.toCuspForm q
  rw [hbg q hq hqM hqS, haf q hq hqM hqS, ht, map_mul]

#print axioms topPrimitivePacket_trace_frobenius
#print axioms not_squarefreeTop_quadraticTwist_of_embedding

end General

variable {M : ℕ} [NeZero M] {S : Set ℕ} {p : ℕ} [Fact p.Prime] {hS : S.Finite}
local notation "Kₚ" => PadicAlgCl p
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I" => IntermediateTateEigencharacters M H₀ S p Kₚ
local notation "Packet" => IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S)
  (p := p) (k := Kₚ) hS

/-- The conductor bound for all choices of arithmetic primitive packets. -/
theorem squarefreeTop_quadraticConductorBound (hM : Squarefree M) (P : (a : I) → Packet a) :
    TopQuadraticConductorBound P := by
  obtain ⟨ι⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p Kₚ
  intro a b _ m _ hm κm ε hε hε₂ e
  exact (not_squarefreeTop_quadraticTwist_of_embedding ι.toRingHom hM (P a) (P b)
    hm κm ε hε hε₂ e).elim

/-- The squarefree X₀ primitive decomposition and non-CM realization,
with the conductor and irreducibility inputs discharged. -/
theorem exists_squarefreeTop_nonCMRealization (hpS : p ∈ S) (hM : Squarefree M) (hpM : ¬ p ∣ M)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) :
    ∃ P : (a : I) → Packet a, HasTopPrimitiveCoordinates P ∧ HasTopNonCMRealization κ P := by
  obtain ⟨P, hc, hr⟩ :=
    exists_squarefreeTop_nonCMRealization_of_quadratic_conductor M S p hS hpS hM hpM κ
  exact ⟨P, hc, hr (squarefreeTop_quadraticConductorBound hM P)⟩

#print axioms squarefreeTop_quadraticConductorBound
#print axioms exists_squarefreeTop_nonCMRealization

end
end Paper60.OggPort
