import S3Conductor

/-! The coefficient definition of a twist used in the paper. Recover the
nebentypus from Frobenius before applying strong multiplicity one. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Paper60.Twist
noncomputable section

open Paper60.OggPort HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti Paper60.CMBridgeWork.DimensionBridge ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
variable {N R m : ℕ} [NeZero N] [NeZero R] [NeZero m] (F : Newform N 2) (G : Newform R 2)
  (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)


theorem eq_of_prime_coeff (B : Finset ℕ) (h : ∀ q : ℕ, q.Prime → q ∉ B →
    qCoeff F.toCuspForm q = qCoeff G.toCuspForm q) :
    N = R ∧ (⇑F.toCuspForm : UpperHalfPlane → ℂ) = ⇑G.toCuspForm := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := TauCeti.Padic.nonempty_ringEquiv_complex 2 (PadicAlgCl 2)
  let A := realization F 2 e.symm
  let D := realization G 2 e.symm
  have he : A.ρ.character = D.ρ.character := by
    have hc := character_of_split F G e.symm.toRingHom A.ρ D.ρ (⊤ : Subgroup (Qb ≃ₐ[ℚ] Qb))
      isOpen_univ A.attached.goodTrace D.attached.goodTrace A.attached.continuous_character
      D.attached.continuous_character ⟨B,fun q hq hB _ _ _ _ _ => h q hq hB⟩
    exact funext fun s => hc s trivial
  have : NeZero (Nat.lcm N R) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne R)⟩
  have hc : DirichletCharacter.changeLevel (Nat.dvd_lcm_left N R) F.dirichletLift =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right N R) G.dirichletLift := by
    apply DirichletCharacter.eq_iff_eventually_apply_prime_eq.mpr
    filter_upwards [B.eventually_cofinite_notMem, (Nat.lcm N R).primeFactors.eventually_cofinite_notMem,
      ({2} : Finset ℕ).eventually_cofinite_notMem] with q hB hL h₂ hq
    have hc := hq.coprime_iff_not_dvd.mpr fun h =>
      hL (Nat.mem_primeFactors.mpr ⟨hq,h,NeZero.ne _⟩)
    rw [DirichletCharacter.changeLevel_natCast_of_coprime _ _ hc,
      DirichletCharacter.changeLevel_natCast_of_coprime _ _ hc]
    obtain ⟨T, s, hT, hs⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨q,hq⟩
    have hp := charpoly_of_character_eq A.ρ D.ρ A.attached.rank D.attached.rank he s
    rw [A.attached.frobenius q hq (hq.coprime_iff_not_dvd.mp
      (hc.coprime_dvd_right (Nat.dvd_lcm_left N R))) h₂ T hT s hs,
      D.attached.frobenius q hq (hq.coprime_iff_not_dvd.mp
      (hc.coprime_dvd_right (Nat.dvd_lcm_right N R))) h₂ T hT s hs, h q hq hB] at hp
    exact e.symm.injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero)
      (Polynomial.C_injective (add_left_cancel hp)))
  have hχ := congrArg MulChar.toUnitHom hc
  rw [F.changeLevel_dirichletLift_toUnitHom,G.changeLevel_dirichletLift_toUnitHom] at hχ
  apply F.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq G hχ (S := B)
  intro q hq hN hR hB
  rw [← F.qExpansion_coeff_eq_eigenvalue ⟨q,hq.pos⟩ hN,
      ← G.qExpansion_coeff_eq_eigenvalue ⟨q,hq.pos⟩ hR]
  exact h q hq hB

theorem twistBy_iff_prime_coeff (ψ : DirichletCharacter ℂ m) :
    TwistBy F G ψ ↔ ∃ B : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ B →
      qCoeff G.toCuspForm q = ψ (q : ZMod m) * qCoeff F.toCuspForm q := by
  have hp (q : ℕ) (hq : q.Prime) (hb : q ∉ N.primeFactors ∪ m.primeFactors) :
      qCoeff (F.primitiveTwist ψ).toCuspForm q = ψ (q : ZMod m) * qCoeff F.toCuspForm q := by
    simp only [Finset.mem_union,not_or] at hb
    exact F.qExpansion_coeff_primitiveTwist ψ hq
      (hq.coprime_iff_not_dvd.mpr fun a => hb.1 (Nat.mem_primeFactors.mpr ⟨hq,a,NeZero.ne _⟩))
      (hq.coprime_iff_not_dvd.mpr fun a => hb.2 (Nat.mem_primeFactors.mpr ⟨hq,a,NeZero.ne _⟩))
  constructor
  · rintro ⟨rfl,he⟩
    have : G = F.primitiveTwist ψ := Newform.ext (DFunLike.coe_injective he)
    subst G
    exact ⟨_,hp⟩
  · rintro ⟨B,h⟩
    apply eq_of_prime_coeff G (F.primitiveTwist ψ) (B ∪ (N.primeFactors ∪ m.primeFactors))
    intro q hq hB
    rw [Finset.mem_union,not_or] at hB
    exact (h q hq hB.1).trans (hp q hq hB.2).symm

#print axioms twistBy_iff_prime_coeff
end
end Paper60.Twist
