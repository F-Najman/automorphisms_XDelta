import CheckGeneralTateCoordinates
open P2MW.S_RibetIrr_line_fixed_or_quotient_fixed_by_inertia_of_isFlatAt
open P2MW.S_RibetIrr_exists_dickson_eval_eq_of_span_ne_top
open P2MW.S_GaloisRepAdic_detIsCyclotomic_of_forall_frobenius_det_eq
open RT2Density RT2DenAux4
open IsLocalRing Polynomial
open scoped TensorProduct

/-! # Cyclotomic determinant on inertia for arbitrary nebentypus

Only the Frobenius polynomials at primes congruent to one are needed.
The local finite-flat argument below adapts FLT's
`S_RibetIrr_line_fixed_or_quotient_fixed_by_inertia_of_isFlatAt` (Apache 2.0,
see FLT-LICENSE), replacing its global determinant hypothesis by the local one. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Nebentypus
noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

theorem fixes_root_of_inertia {p N : ℕ} [Fact p.Prime] [NeZero N] (hpN : ¬ p ∣ N)
    (P : ValuationSubring ℚbar) (hP : P.LiesOverPrime p)
    {s : Gal} (hs : s ∈ P.inertiaSubgroupIn ℚ) {z : ℚbar} (hz : z ^ N = 1) :
    s z = z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hz
    exact zero_ne_one hz
  have hsub : s z - z ∈ P.nonunits := by
    obtain ⟨d, hd, rfl⟩ := hs
    let a : P := ⟨z, vs_mem_of_pow_eq_one (NeZero.ne N) hz⟩
    have hr : d • residue P a = residue P a :=
      DFunLike.congr_fun (MonoidHom.mem_ker.mp hd) _
    rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff] at hr
    exact hr
  rw [← mul_inv_eq_one₀ hz0]
  apply vs_eq_one_of_pow_eq_one_of_sub_one_mem_nonunits
    (vs_natCast_residueField_ne_zero_of_not_dvd Fact.out hP hpN)
  · rw [mul_pow, inv_pow, ← map_pow, hz, map_one, inv_one, mul_one]
  · have hinv := vs_mul_mem_nonunits (vs_mem_of_pow_eq_one (NeZero.ne N)
      (show (z⁻¹) ^ N = 1 by rw [inv_pow, hz, inv_one])) hsub
    rwa [mul_sub, inv_mul_cancel₀ hz0, mul_comm] at hinv

/-- Frobenius approximation in a prescribed open subgroup with the
additional requirement that the prime split in the level cyclotomic field. -/
theorem split_frobenius {N : ℕ} [NeZero N] (S : Finset ℕ) (s : Gal)
    (hs : ∀ z : ℚbar, z ^ N = 1 → s z = z)
    (H : Subgroup Gal) (hH : IsOpen (H : Set Gal)) :
    ∃ (q : ℕ) (B : ValuationSubring ℚbar) (t g : Gal), q.Prime ∧ q ∉ S ∧
      ¬ q ∣ N ∧ (q : ZMod N) = 1 ∧ B.LiesOverPrime q ∧ B.IsFrobeniusAt t q ∧
      s⁻¹ * (g * t * g⁻¹) ∈ H := by
  have : NeZero (N : ℚbar) := ⟨by exact_mod_cast NeZero.ne N⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℚbar N
  let L : IntermediateField ℚ ℚbar := ⊥ ⊔ IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ L := finiteDimensional_sup_adjoin ⊥ z
  have ho : IsOpen {t : Gal | s⁻¹ * t ∈ H ∧ s⁻¹ * t ∈ L.fixingSubgroup} :=
    (hH.inter L.fixingSubgroup_isOpen).preimage (continuous_const.mul continuous_id)
  obtain ⟨_, ⟨q, B, t, g, hq, hqS, hB, ht, rfl⟩, hmem, hfix⟩ :=
    (dense_goodFrobeniusConjugates (S ∪ N.primeFactors)).exists_mem_open ho
      ⟨s, by simp⟩
  simp only [Finset.mem_union, not_or] at hqS
  have hqN : ¬ q ∣ N := fun h => hqS.2 (Nat.mem_primeFactors.mpr ⟨hq, h, NeZero.ne N⟩)
  refine ⟨q, B, t, g, hq, hqS.1, hqN, ?_, hB, ht, hmem⟩
  have h₁ : (s⁻¹ * (g * t * g⁻¹)) z = z := hfix ⟨z, mem_sup_adjoin_self ⊥ z⟩
  have h₂ : (g * t * g⁻¹) z = s z := by
    simpa only [← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul] using congrArg s h₁
  have hpow : z ^ q = z ^ 1 := by
    have hu : (g⁻¹ z) ^ N = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      frob_apply_eq_pow_of_pow_eq_one ht (vs_natCast_residueField_ne_zero_of_not_dvd hq hB hqN) hu,
      map_pow, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hs z hz.pow_eq_one] at h₂
    exact h₂.trans (pow_one z).symm
  rw [pow_eq_pow_mod q hz.pow_eq_one, pow_eq_pow_mod 1 hz.pow_eq_one] at hpow
  rw [← Nat.cast_one (R := ZMod N), ZMod.natCast_eq_natCast_iff]
  exact hz.pow_inj (Nat.mod_lt _ (NeZero.pos _)) (Nat.mod_lt _ (NeZero.pos _)) hpow

variable {p N : ℕ} [Fact p.Prime] [NeZero N]
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

theorem determinant_on_inertia (ρ : GaloisRepAdic A) (hp : (p : A) ∈ maximalIdeal A)
    (hpN : ¬ p ∣ N) (S : Finset ℕ)
    (hd : ∀ q : ℕ, q.Prime → q ∉ S → ¬ q ∣ N → (q : ZMod N) = 1 →
      ∀ B : ValuationSubring ℚbar, B.LiesOverPrime q →
        ∀ t : Gal, B.IsFrobeniusAt t q → LinearMap.det (ρ.ρ t) = (q : A))
    (P : ValuationSubring ℚbar) (hP : P.LiesOverPrime p)
    (s : Gal) (hs : s ∈ P.inertiaSubgroupIn ℚ) (k a : ℕ)
    (ha : ∀ z : ℚbar, z ^ p ^ k = 1 → s z = z ^ a) :
    LinearMap.det (ρ.ρ s) - (a : A) ∈ maximalIdeal A ^ k := by
  obtain ⟨L, hL, hρ⟩ := ρ.isAdicContinuous k
  obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_prime_pow (p := p) Fact.out k
  let E := L ⊔ IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ E := finiteDimensional_sup_adjoin L z
  obtain ⟨q, B, t, g, hq, hqS, hqN, hq1, hB, ht, hfix⟩ :=
    split_frobenius (insert p S) s (fun _ => fixes_root_of_inertia hpN P hP hs)
      E.fixingSubgroup E.fixingSubgroup_isOpen
  simp only [Finset.mem_insert, not_or] at hqS
  have hf (x : ℚbar) (hx : x ∈ E) : s x = (g * t ^ 1 * g⁻¹) x := by
    rw [pow_one]
    have hx' : (s⁻¹ * (g * t * g⁻¹)) x = x := hfix ⟨x, hx⟩
    simpa only [← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul] using (congrArg s hx').symm
  have he := det_map_quotient_eq_pow_of_fixes ρ (maximalIdeal A ^ k)
    (fun u hu => hρ u (fun x hx => hu x (mem_sup_adjoin_of_mem L z hx))) hf
  rw [hd q hq hqS.2 hqN hq1 B hB t ht, pow_one] at he
  have hc := pow_modEq_of_frobenius_conj Fact.out k hq hqS.1 hB ht g s 1 a hz
    (hf z (mem_sup_adjoin_self L z)) ha
  rw [pow_one] at hc
  have hm := natCast_sub_natCast_mem_span_of_modEq (R := A) hc
  have hle : Ideal.span {((p ^ k : ℕ) : A)} ≤ maximalIdeal A ^ k := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_pow]
    exact Ideal.pow_mem_pow hp k
  rw [← Ideal.Quotient.eq, he, Ideal.Quotient.eq]
  exact hle hm


open scoped Sol5bL in
theorem line_or_quotient_fixed (p : ℕ) [Fact p.Prime]
    (𝒪' : Type) [CommRing 𝒪'] [IsDomain 𝒪'] [IsDiscreteValuationRing 𝒪']
    (K : Type) [Field K] [Algebra 𝒪' K] [IsFractionRing 𝒪' K]
    (ρ : GaloisRepAdic 𝒪') (hflat : ρ.IsFlatAt p) (hp𝔪 : (p : 𝒪') ∈ maximalIdeal 𝒪')
    (hdet : ∀ P : ValuationSubring ℚbar, P.LiesOverPrime p →
      ∀ σ ∈ P.inertiaSubgroupIn ℚ, ∀ k a : ℕ, (∀ z : ℚbar, z ^ p ^ k = 1 → σ z = z ^ a) →
        LinearMap.det (ρ.ρ σ) - (a : 𝒪') ∈ maximalIdeal 𝒪' ^ k)
    (W : Submodule K (K ⊗[𝒪'] ρ.V)) (hW : Module.finrank K W = 1)
    (hWstab : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ∀ w ∈ W,
      (ρ.ρ σ).baseChange K w ∈ W) :
    (∀ P : ValuationSubring (AlgebraicClosure ℚ), P.LiesOverPrime p →
        ∀ σ ∈ P.inertiaSubgroupIn ℚ, ∀ w ∈ W, (ρ.ρ σ).baseChange K w = w) ∨
    (∀ P : ValuationSubring (AlgebraicClosure ℚ), P.LiesOverPrime p →
        ∀ σ ∈ P.inertiaSubgroupIn ℚ, ∀ v : K ⊗[𝒪'] ρ.V, (ρ.ρ σ).baseChange K v - v ∈ W) := by
  classical

  by_cases hex : ∃ P : ValuationSubring (AlgebraicClosure ℚ), P.LiesOverPrime p
  case neg =>
    left
    intro P hP
    exact absurd ⟨P, hP⟩ hex
  obtain ⟨P₀, hP₀⟩ := hex

  obtain ⟨b, hstab, hWeq⟩ := RibetIrr5b.lattice_package 𝒪' K ρ W hW hWstab
  set η : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* 𝒪'ˣ :=
    RibetIrr5b.eta ρ.ρ b hstab with hηdef
  set η' : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* 𝒪'ˣ :=
    RibetIrr5b.eta' ρ.ρ b hstab with hη'def
  have hη : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ρ.ρ σ (b 0) = ((η σ : 𝒪'ˣ) : 𝒪') • b 0 := fun σ => by
    rw [hηdef, RibetIrr5b.eta_coe]
    exact RibetIrr5b.rho_apply_b0 ρ.ρ b hstab σ
  have hη' : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      b.repr (ρ.ρ σ (b 1)) 1 = ((η' σ : 𝒪'ˣ) : 𝒪') := fun σ => by
    rw [hη'def, RibetIrr5b.eta'_coe]
    rfl

  have : CharP (IsLocalRing.ResidueField 𝒪') p :=
    RibetIrr5b.charP_residueField_of_mem_maximalIdeal p Fact.out hp𝔪

  have hdich : ∀ P : ValuationSubring (AlgebraicClosure ℚ), P.LiesOverPrime p →
      ∀ σ ∈ P.inertiaSubgroupIn ℚ, η σ = 1 ∨ η' σ = 1 := by
    intro P hP σ hσ
    choose A hA using fun k => RibetIrr5b.exists_pow_datum p k σ
    apply RibetIrr5b.eq_one_or_eq_one_of_levelwise (η σ) (η' σ) (η σ * η' σ)
      (Units.val_mul _ _).symm A
    ·
      intro k _
      obtain ⟨H, _, _, hHfin, hHflat, hHcocomm, e', he'_add, he'_act⟩ :=
        Sol5bL.exists_subModel p 𝒪' ρ b η hη hflat k
      exact W5bT.level_quadratic_of_basis p ρ b η hη hp𝔪 P hP k
        (Sol5bL.Nk 𝒪' ρ b η k) (Sol5bL.n₀ 𝒪' ρ b η k)
        (Sol5bL.hgen 𝒪' ρ b η k) (Sol5bL.hann 𝒪' ρ b η k) (Sol5bL.hact 𝒪' ρ b η k)
        H e' he'_add he'_act hσ (A k) (hA k)
    ·
      intro k _
      rw [hηdef, hη'def, Units.val_mul, RibetIrr5b.eta_coe, RibetIrr5b.eta'_coe,
        ← RibetIrr5b.det_eq_eta_mul_eta' ρ.ρ b hstab σ]
      exact hdet P hP σ hσ k (A k) (hA k)

  rcases RibetIrr5b.forall_eq_one_or_forall_eq_one (P₀.inertiaSubgroupIn ℚ) η η'
      (hdich P₀ hP₀) with h0 | h0
  · left
    have hall := RibetIrr5b.forall_inertia_eq_one_of_base Fact.out η P₀ hP₀ h0
    intro P hP σ hσ w hw
    exact W5bX.disjunct_one ρ b η hη W hWeq (hall P hP σ hσ) w hw
  · right
    have hall := RibetIrr5b.forall_inertia_eq_one_of_base Fact.out η' P₀ hP₀ h0
    intro P hP σ hσ v
    exact W5bX.disjunct_two ρ b η η' hη hη' W hWeq (hall P hP σ hσ) v

#print axioms split_frobenius
#print axioms determinant_on_inertia
#print axioms line_or_quotient_fixed

end
end Paper60.OggPort.Nebentypus
