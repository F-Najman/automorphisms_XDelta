import CheckPrimitiveIrreducibilityProjective
import CheckGoodFrobeniusDensity
import CheckRankTwoRestriction
import CheckPrimitiveIrreducibilityCoefficients
import CheckIntermediateTateContinuity
import CheckPrimitiveNewformRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open Representation ModularCurve Paper60.OggHecke Polynomial
open scoped TensorProduct Topology

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

/-- A continuous class function with nonzero value at the identity cannot
vanish at every Frobenius outside a finite set. -/
theorem exists_goodFrobenius_nonzero {k : Type*} [Zero k] [TopologicalSpace k] [T1Space k]
    (tr : Gal → k) (hc : Continuous tr) (h1 : tr 1 ≠ 0)
    (hconj : ∀ g s, tr (g * s * g⁻¹) = tr s) (M p : ℕ) [NeZero M] {S : Set ℕ} (hS : S.Finite) :
    ∃ (ℓ : ℕ) (A : ValuationSubring (AlgebraicClosure ℚ)) (s : Gal), ℓ.Prime ∧ ℓ ∉ S ∧
      ¬ ℓ ∣ M ∧ ℓ ≠ p ∧ A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt s ℓ ∧ tr s ≠ 0 := by
  by_contra! h
  have hz : oldformGoodFrobenius M p S ⊆ tr ⁻¹' ({0} : Set k) := by
    rintro _ ⟨ℓ, A, s, g, hℓ, hℓS, hℓM, hℓp, hA, hs, rfl⟩
    exact (hconj g s).trans (h ℓ A s hℓ hℓS hℓM hℓp hA hs)
  exact h1 (closure_minimal hz (isClosed_singleton.preimage hc) ((dense_oldformGoodFrobenius M p hS) 1))

/-- The projective trace has infinite range if its good Frobenius values
are given by the square of a number-field coefficient divided by a rational
prime and a finite-order factor, and its trace is nonzero at the identity. -/
theorem infinite_range_projectiveTrace_of_goodFrobenius
    {k : Type*} [Field k] [TopologicalSpace k] [T1Space k]
    {K : Type*} [Field K] [NumberField K] (ι : K →+* k)
    (tr det : Gal → k) (hc : Continuous tr) (h1 : tr 1 ≠ 0)
    (hconj : ∀ g s, tr (g * s * g⁻¹) = tr s)
    (N p : ℕ) [NeZero N] {S : Set ℕ} (hS : S.Finite)
    (a d : ℕ → K) (hD : (Set.range d).Finite)
    (hg : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ∉ S → ¬ ℓ ∣ N → ℓ ≠ p →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
        ∀ s : Gal, A.IsFrobeniusAt s ℓ → d ℓ ≠ 0 ∧
          tr s = ι (a ℓ) / ι (d ℓ) ∧ det s = ι (ℓ : K) / ι (d ℓ)) :
    (Set.range fun s => tr s ^ 2 / det s).Infinite := by
  classical
  intro hf
  let P := {ℓ : ℕ | ℓ.Prime ∧ ℓ ∉ S ∧ ¬ ℓ ∣ N ∧ ℓ ≠ p ∧
    ∃ (A : ValuationSubring (AlgebraicClosure ℚ)) (s : Gal), A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt s ℓ}
  let B := ι ⁻¹' (Set.range fun s => tr s ^ 2 / det s)
  have hB : B.Finite := hf.preimage ι.injective.injOn
  have hgood (ℓ : ℕ) (hℓ : ℓ ∈ P) : d ℓ ≠ 0 ∧ a ℓ ^ 2 / (d ℓ * (ℓ : K)) ∈ B := by
    obtain ⟨hq, hqS, hqN, hqp, A, s, hA, hs⟩ := hℓ
    obtain ⟨hd, ht, hdet⟩ := hg ℓ hq hqS hqN hqp A hA s hs
    refine ⟨hd, s, ?_⟩
    change tr s ^ 2 / det s = ι _
    rw [ht, hdet, map_div₀, map_pow, map_mul]
    have hl := ι.injective.ne (Nat.cast_ne_zero.mpr hq.ne_zero : (ℓ : K) ≠ 0)
    have hd' := ι.injective.ne hd
    rw [map_zero] at hl hd'
    field_simp [hd', hl]
  have hf' := finite_nonzero_prime_coefficients_of_finite_ratios K P a d (fun _ h => h.1)
    (fun ℓ hℓ => (hgood ℓ hℓ).1) (Set.range d) B hD hB
    (fun _ _ => Set.mem_range_self _) (fun ℓ hℓ => (hgood ℓ hℓ).2)
  obtain ⟨ℓ, A, s, hℓ, hℓS, hℓN, hℓp, hA, hs, hne⟩ :=
    exists_goodFrobenius_nonzero tr hc h1 hconj N p (hS.union hf')
  have hℓS' : ℓ ∉ S := fun h => hℓS (Or.inl h)
  have hℓP : ℓ ∈ P := ⟨hℓ, hℓS', hℓN, hℓp, A, s, hA, hs⟩
  apply hℓS (Or.inr ⟨hℓP, ?_⟩)
  intro ha
  apply hne
  rw [(hg ℓ hℓ hℓS' hℓN hℓp A hA s hs).2.1, ha, map_zero, zero_div]

/-- An infinite projective trace range forces a nonscalar element in every
subgroup of finite index in a rank-two representation. -/
theorem exists_nonscalar_of_infinite_projectiveTrace
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) (hdim : Module.finrank k V = 2)
    (hinf : (Set.range fun s => LinearMap.trace k V (ρ s) ^ 2 / LinearMap.det (ρ s)).Infinite)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ h : H, ∀ c : k, ρ h ≠ c • (1 : Module.End k V) := by
  classical
  by_contra! h
  let f (s : G) := LinearMap.trace k V (ρ s) ^ 2 / LinearMap.det (ρ s)
  have he (x y : G) (hr : QuotientGroup.leftRel H x y) : f x = f y := by
    let hxy : H := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hr⟩
    obtain ⟨c, hc⟩ := h hxy
    have hρ : ρ y = c • ρ x := by
      calc ρ y = ρ x * ρ (hxy : G) := by rw [← map_mul]; simp [hxy]
           _ = c • ρ x := by rw [hc, mul_smul_comm, mul_one]
    have hn : c ≠ 0 := by
      intro hz
      have hdet := (ρ.toHomUnits y).isUnit.map LinearMap.det
      change IsUnit (LinearMap.det (ρ y)) at hdet
      rw [hρ, LinearMap.det_smul, hdim, hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at hdet
      exact hdet.ne_zero rfl
    simp only [f, hρ, map_smul, smul_eq_mul, LinearMap.det_smul, hdim, mul_pow]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ hn)]
  let F : G ⧸ H → k := Quotient.lift f he
  apply hinf
  exact (Set.finite_range F).subset fun _ ⟨x, hx⟩ => ⟨QuotientGroup.mk x, hx⟩

/-- A rank-two representation with infinite projective trace range remains
irreducible on finite-index subgroups if it has no continuous nontrivial
quadratic self-twist. -/
theorem irreducible_restriction_of_infinite_projectiveTrace
    {k G V : Type*} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace k]
    [IsTopologicalRing k] (ρ : Representation k G V) [ρ.IsIrreducible]
    (hdim : Module.finrank k V = 2) (b : Module.Basis (Fin 2) k V)
    (hc : Continuous fun g => LinearMap.toMatrix b b (ρ g))
    (hinf : (Set.range fun s => LinearMap.trace k V (ρ s) ^ 2 / LinearMap.det (ρ s)).Infinite)
    (hno : ∀ χ : G →* kˣ, Continuous χ → χ ≠ 1 → (∀ s, χ s ^ 2 = 1) →
      IsEmpty (ρ.Equiv (scalarTwist ρ χ))) (D : Subgroup G) [D.FiniteIndex] :
    Representation.IsIrreducible (ρ.comp D.subtype) := by
  let C := D.normalCore
  have hns := exists_nonscalar_of_infinite_projectiveTrace ρ hdim hinf D.normalCore
  have hC : Representation.IsIrreducible (ρ.comp C.subtype) :=
    irreducible_restriction_of_no_quadraticSelfTwist ρ hdim D.normalCore hns
      (fun χ hχ hsq _ => ⟨fun e => (hno χ
        (continuous_scalarTwist_character_of_equiv ρ ρ χ e b b hc hc) hχ hsq).false e⟩)
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; decide)
  let : Nontrivial (Subrepresentation (ρ.comp D.subtype)) :=
    nontrivial_of_ne ⊥ ⊤ (fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h))
  refine ⟨fun W => ?_⟩
  let W' : Subrepresentation (ρ.comp C.subtype) :=
    ⟨W.toSubmodule, fun c => W.apply_mem_toSubmodule ⟨c.val, D.normalCore_le c.property⟩⟩
  rcases eq_bot_or_eq_top W' with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective (congrArg (Subrepresentation.toSubmodule (ρ := ρ.comp C.subtype)) h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective (congrArg (Subrepresentation.toSubmodule (ρ := ρ.comp C.subtype)) h))

/-- A specialization of a ring finite over the integers into a field of
characteristic zero has image in a number field in the target. -/
theorem exists_numberField_factor_of_moduleFinite
    {R k : Type*} [CommRing R] [Module.Finite ℤ R] [Field k] [CharZero k] (ι : R →+* k) :
    ∃ K : IntermediateField ℚ k, FiniteDimensional ℚ K ∧
      ∃ φ : R →+* K, ∀ x, (φ x : k) = ι x := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := R)
  let s := Set.range (fun i : Fin n => ι (v i))
  let K := IntermediateField.adjoin ℚ s
  have : Finite s := (Set.finite_range _).to_subtype
  have hK : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := ℤ) (v i)).map (RingHom.toIntAlgHom ι)).tower_top)
  let W := (K.toSubalgebra.toSubmodule.restrictScalars ℤ).comap ι.toAddMonoidHom.toIntLinearMap
  have hW : (⊤ : Submodule ℤ R) ≤ W := by
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ s (Set.mem_range_self i)
  exact ⟨K, hK, ι.codRestrict K (fun x => hW (Submodule.mem_top : x ∈ ⊤)), fun _ => rfl⟩

section Primitive

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] (hc : Continuous (algebraMap ℤ_[p] k))
variable (hS : S.Finite) {ε : DirichletCharacter ℂ N} {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
  (hg : CuspForm.IsPrimitiveForm ε g)
  (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)

local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
variable (ι : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)).range →+* k)
local notation "a" => intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv ι
local notation "U" => heckeEigenspace (intermediateGoodTateOperator N H S p k) (Subtype.val a)
local notation "ρ" => intermediateTateEigenrepresentation N H S p k a

include H hS hg htriv ι

local instance : AddCommGroup U := Submodule.addCommGroup _
local instance : Module.Free k U := Module.Free.of_divisionRing k U

omit [IsAlgClosed k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] in
private theorem primitivePacket_finrank : Module.finrank k U = 2 := by
  have hd := finrank_intermediateTateEigenspace_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv ι
  change Module.finrank k U = 2 * (N / N).divisors.card at hd
  simpa only [Nat.div_self (NeZero.pos N), Nat.divisors_one, Finset.card_singleton, Nat.mul_one] using hd

include hc

/-- The projective trace of the primitive rank-two Tate representation has infinite range. -/
theorem infinite_range_projectiveTrace_of_primitivePacket :
    (Set.range fun s : Gal => LinearMap.trace k U (ρ s) ^ 2 / LinearMap.det (A := k) (M := U) (ρ s)).Infinite := by
  classical
  let : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
  let : FiniteDimensional k U := inferInstance
  have hdim := primitivePacket_finrank N H S p k hS hg htriv ι
  let b := Module.finBasisOfFinrankEq k U hdim
  have hcm := continuous_intermediateTateEigenmatrix N H p k hc S a b
  have hct : Continuous fun s : Gal => LinearMap.trace k U (ρ s) := by
    exact hcm.matrix_trace.congr fun s => (LinearMap.trace_eq_matrix_trace k b (ρ s)).symm
  have ht1 : LinearMap.trace k U (ρ 1) ≠ 0 := by rw [map_one, LinearMap.trace_one, hdim]; norm_num
  have hconj (r s : Gal) : LinearMap.trace k U (ρ (r * s * r⁻¹)) = LinearMap.trace k U (ρ s) := by
    rw [(ρ).map_mul, (ρ).map_mul, LinearMap.trace_mul_comm k (ρ r * ρ s) (ρ r⁻¹), ← mul_assoc,
      ← (ρ).map_mul, inv_mul_cancel, (ρ).map_one, one_mul]
  let : Module.Finite ℤ (ev).range := moduleFinite_primitivePacketRange N S (dvd_refl N) hg
  obtain ⟨K, hK, φ, hφ⟩ := exists_numberField_factor_of_moduleFinite ι
  let : NumberField K := {}
  let τ (ℓ : ℕ) : K := if h : ℓ.Prime ∧ ¬ ℓ ∣ N ∧ ℓ ∉ S then
    φ ((ev).rangeRestrict (MvPolynomial.X (.inl ⟨ℓ, h.1, h.2.1, h.2.2⟩))) else 0
  let u (ℓ : ℕ) : (ZMod N)ˣ := if h : ℓ.Coprime N then ZMod.unitOfCoprime ℓ h else 1
  let χ := primitivePacketDiamondCharacter N S K (dvd_refl N) φ
  let d (ℓ : ℕ) := χ (u ℓ)
  have hD : (Set.range d).Finite := (Set.finite_range χ).subset (Set.range_comp_subset_range _ _)
  apply infinite_range_projectiveTrace_of_goodFrobenius K.val.toRingHom _ _ hct ht1 hconj N p hS τ d hD
  intro ℓ hℓ hℓS hℓN hℓp A hA s hs
  have hcop := hℓ.coprime_iff_not_dvd.mpr hℓN
  let v := ZMod.unitOfCoprime ℓ hcop
  have hd : d ℓ = χ v := by dsimp only [d, u]; rw [dite_eq_left hcop]
  have hdn : d ℓ ≠ 0 := (Group.isUnit (u ℓ) |>.map χ).ne_zero
  have hd' : K.val.toRingHom (d ℓ) = (Subtype.val a) (.inr v) := by
    rw [hd]
    exact hφ ((ev).rangeRestrict (MvPolynomial.X (.inr v)))
  have ht' : K.val.toRingHom (τ ℓ) = (Subtype.val a) (.inl ⟨ℓ, hℓ, hℓN, hℓS⟩) := by
    dsimp only [τ]
    rw [dite_eq_left ⟨hℓ, hℓN, hℓS⟩]
    exact hφ _
  have hchar := intermediateTateEigenrepresentation_charpoly_frobenius N H S p k a 1
    (by simpa only [mul_one] using hdim) hℓ hℓS hℓN hℓp A hA s hs
  change LinearMap.charpoly (R := k) (M := U) (ρ s) =
    (X ^ 2 - C ((Subtype.val a) (.inl ⟨ℓ, hℓ, hℓN, hℓS⟩) / (Subtype.val a) (.inr v)) * X +
     C ((ℓ : k) / (Subtype.val a) (.inr v))) ^ 1 at hchar
  rw [pow_one] at hchar
  refine ⟨hdn, ?_⟩
  rw [hd', ht', map_natCast]
  exact trace_det_of_rankTwo_charpoly (ρ s) _ _ hdim hchar

/-- Every open subgroup of the absolute Galois group contains a nonscalar
element of a primitive rank-two Tate representation. -/
theorem exists_nonscalar_of_primitivePacket_on_open_subgroup (D : Subgroup Gal) (hD : IsOpen (D : Set Gal)) :
    ∃ h : D, ∀ c : k, ρ h ≠ c • (1 : Module.End k U) := by
  let : Finite (Gal ⧸ D) := Subgroup.quotient_finite_of_isOpen D hD
  let : D.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
  have hdim := primitivePacket_finrank N H S p k hS hg htriv ι
  exact exists_nonscalar_of_infinite_projectiveTrace (ρ) hdim
    (infinite_range_projectiveTrace_of_primitivePacket N H S p k hc hS hg htriv ι) D

/-- For every primitive packet the only additional obstructions to irreducibility
on open subgroups are ordinary reducibility and continuous quadratic self-twists. -/
theorem irreducible_on_open_subgroup_of_primitivePacket
    (hirr : Representation.IsIrreducible (ρ))
    (hno : ∀ χ : Gal →* kˣ, Continuous χ → χ ≠ 1 → (∀ s, χ s ^ 2 = 1) →
      IsEmpty ((ρ).Equiv (scalarTwist (ρ) χ))) (D : Subgroup Gal) (hD : IsOpen (D : Set Gal)) :
    Representation.IsIrreducible ((ρ).comp D.subtype) := by
  let : Finite (Gal ⧸ D) := Subgroup.quotient_finite_of_isOpen D hD
  let : D.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
  let : FiniteDimensional k U := inferInstance
  have hdim := primitivePacket_finrank N H S p k hS hg htriv ι
  let b := Module.finBasisOfFinrankEq k U hdim
  exact irreducible_restriction_of_infinite_projectiveTrace (ρ) hdim b
    (continuous_intermediateTateEigenmatrix N H p k hc S a b)
    (infinite_range_projectiveTrace_of_primitivePacket N H S p k hc hS hg htriv ι) hno D

end Primitive

#print axioms exists_goodFrobenius_nonzero
#print axioms infinite_range_projectiveTrace_of_goodFrobenius
#print axioms exists_nonscalar_of_infinite_projectiveTrace
#print axioms irreducible_restriction_of_infinite_projectiveTrace
#print axioms exists_numberField_factor_of_moduleFinite
#print axioms infinite_range_projectiveTrace_of_primitivePacket
#print axioms exists_nonscalar_of_primitivePacket_on_open_subgroup
#print axioms irreducible_on_open_subgroup_of_primitivePacket

end
end Paper60.OggPort
