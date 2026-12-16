import CheckNebentypusAdic
import CheckPrimitiveNewformRepresentationConjugate

/-! # Irreducibility for every primitive intermediate Tate packet

The native diamond convention realizes the complex conjugate form. We
specialize its coefficients in the original packet ring and apply the
finite-flat Γ₁ argument to the resulting adic model. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

namespace Paper60.OggPort
noncomputable section

open ModularCurve Paper60.OggHecke Polynomial ModularFormClass
open scoped TensorProduct

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

private theorem charpoly_of_equivariant {O k : Type} [CommRing O] [IsLocalRing O]
    [Field k] [Algebra O k] {W : Type} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (π : GaloisRepAdic O) (R : Representation k Gal W)
    (e : k ⊗[O] π.V ≃ₗ[k] W) (he : ∀ s x, e ((π.ρ s).baseChange k x) = R s (e x)) (s : Gal) :
    (π.ρ s).charpoly.map (algebraMap O k) = (R s).charpoly := by
  have hc : e.conj ((π.ρ s).baseChange k) = R s := by
    ext x
    rw [LinearEquiv.conj_apply_apply, he, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.charpoly_baseChange, ← hc, e.charpoly_conj]

section Primitive

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (hS : S.Finite) {ε : DirichletCharacter ℂ N} {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
  (hg : CuspForm.IsPrimitiveForm ε g)
  (htriv : ∀ u : (ZMod N)ˣ, u ∈ H →
    DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
local notation "k" => PadicAlgCl p

/-- Ordinary irreducibility for primitive weight-two packets of arbitrary
nebentypus, with any specialization and any finite omission set. -/
theorem irreducible_of_primitivePacket
    (ι : (ev).range →+* k) (hpN : ¬ p ∣ N) :
    let a := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv ι
    let U := heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val
    letI : AddCommGroup ↥U := Submodule.addCommGroup _
    Representation.IsIrreducible (V := ↥U) (intermediateTateEigenrepresentation N H S p k a) := by
  classical
  let a := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv ι
  let U := heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val
  let σ := intermediateTateEigenrepresentation N H S p k a
  obtain ⟨K, hK, hdvr, hcomplete, hres, hp, φ, π, e, hφ, he⟩ :=
    exists_completeDvr_adicModel_of_primitivePacket N H S p hS hg htriv ι
  let O := integralClosure ℤ_[p] K
  let j : O →+* k := K.val.toRingHom.comp O.val.toRingHom
  let : Algebra O k := j.toAlgebra
  let ht : IsScalarTower O K k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFractionRing O K := integralClosure.isFractionRing_of_finite_extension (A := ℤ_[p]) ℚ_[p] K
  let : AddCommGroup ↥U := Submodule.addCommGroup _
  let : Nontrivial ↥U := Submodule.nontrivial_iff_ne_bot.mpr a.property
  refine @irreducible_of_adicModel_span O _ _ K k _ _ _ _ _ ht ↥U _ _ _ π σ e he ?_
  let : Module.Finite ℤ (ev).range := moduleFinite_primitivePacketRange N S (dvd_refl N) hg
  obtain ⟨g', _, hq⟩ := CuspForm.exists_gamma1_apply_eq_conj_and_qCoeff_eq_conj N 2 g
  have hg' := CuspForm.isPrimitiveForm_inv_of_qCoeff_eq_conj N 2 ε g hg g' hq
  let E := insert p hS.toFinset
  let val (i : GoodHeckeGen N S) := (ev).rangeRestrict (conjugatePrimitivePacketPolynomial N S i)
  let b (q : ℕ) := if h : q.Prime ∧ ¬ q ∣ N ∧ q ∉ S then val (.inl ⟨q, h⟩) else 0
  let d (q : ℕ) := if h : q.Coprime N then val (.inr (ZMod.unitOfCoprime q h)) else 0
  have out (q : ℕ) (h : q ∉ E) : q ≠ p ∧ q ∉ S := by
    simpa [E] using h
  refine Nebentypus.span_of_primitiveForm hg' p E (Finset.mem_insert_self _ _) O hp K
    (ev).range (ev).range.subtype Subtype.val_injective φ b d ?_ ?_ π ?_ hpN
  · intro q hq' hqN hqE
    let i : GoodHeckeGen N S := .inl ⟨q, hq', hqN, (out _ hqE).2⟩
    rw [show b q = val i from dite_eq_left ⟨hq', hqN, (out _ hqE).2⟩]
    change ev (conjugatePrimitivePacketPolynomial N S i) = _
    rw [eval_conjugatePrimitivePacketPolynomial N S hg hq, MvPolynomial.eval₂Hom_X']
    rfl
  · intro q hq' hqN _
    have hc := hq'.coprime_iff_not_dvd.mpr hqN
    let i : GoodHeckeGen N S := .inr (ZMod.unitOfCoprime q hc)
    rw [show d q = val i from dite_eq_left hc]
    change ev (conjugatePrimitivePacketPolynomial N S i) = _
    rw [eval_conjugatePrimitivePacketPolynomial N S hg hq, MvPolynomial.eval₂Hom_X']
    simp only [i, primitivePacket, DirichletCharacter.changeLevel_self, ZMod.coe_unitOfCoprime]
  · intro q hq' hqN hqE A hA s hs
    have hc := hq'.coprime_iff_not_dvd.mpr hqN
    let u := ZMod.unitOfCoprime q hc
    let i : GoodHeckeGen N S := .inl ⟨q, hq', hqN, (out _ hqE).2⟩
    have hb : ι (b q) = a.val i * a.val (.inr u⁻¹) := by
      rw [show b q = val i from dite_eq_left ⟨hq', hqN, (out _ hqE).2⟩]
      simp only [val, i, conjugatePrimitivePacketPolynomial, map_mul]
      rfl
    have hd : ι (d q) = a.val (.inr u⁻¹) := by
      rw [show d q = val (.inr u) from dite_eq_left hc]
      rfl
    let : Module.Finite ℤ_[p] (TateModule p (JH N H)) :=
      (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
    have hpoly := intermediateTateEigenrepresentation_charpoly_frobenius_inverseDiamond
      N H S p k (dvd_refl N) hg hS htriv ι hq' (out _ hqE).2 hqN (out _ hqE).1 A hA s hs
    change (σ s).charpoly = (X ^ 2 - C (a.val i * a.val (.inr u⁻¹)) * X +
      C ((q : k) * a.val (.inr u⁻¹))) ^ (N / N).divisors.card at hpoly
    simp only [Nat.div_self (NeZero.pos N), Nat.divisors_one, Finset.card_singleton, pow_one] at hpoly
    apply Polynomial.map_injective j (K.val.injective.comp Subtype.val_injective)
    have hmap : (π.ρ s).charpoly.map j = (σ s).charpoly :=
      charpoly_of_equivariant (O := O) («k» := k) (W := ↥U) π σ e he s
    change ∀ x, j (φ x) = ι x at hφ
    rw [hmap, hpoly]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, map_natCast, Polynomial.map_natCast, map_mul, hφ, hb, hd, mul_comm (q : k)]

end Primitive

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
local notation "k" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "Packet" =>
  IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) («k» := k)

theorem IntermediateTatePrimitivePacket.irreducible {hS : S.Finite} {a : I}
    (P : Packet hS a) (hpM : ¬ p ∣ M) :
    Representation.IsIrreducible (V := P.Space) P.rep :=
  irreducible_of_primitivePacket P.level (H.map (ZMod.unitsMap P.level_dvd))
    (oldformLowerOmissions M S) p (oldformLowerOmissions_finite M hS) P.isPrimitive P.lowerTrivial
    (primitivePacket_specializationAtLowerLevel S P.level_dvd P.nebentypus P.form P.specialization)
    (fun h => hpM (h.trans P.level_dvd))

/-- Simultaneous coordinates on the Tate module of every intermediate curve
at an auxiliary prime away from its level, including all old copies. -/
theorem exists_primitiveCoordinates_allLevels (hS : S.Finite) (hpM : ¬ p ∣ M) :
    ∃ (P : (a : I) → Packet hS a)
      (e : (k ⊗[ℤ_[p]] TateModule p (JH M H)) ≃ₗ[k]
        (∀ i : Σ a : I, Fin (P a).copies, (P i.1).Space)),
      (∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep) ∧
      (∀ (s : Gal) x i, e (intermediateTateRepresentation M H p k s x) i =
        (P i.1).rep s (e x i)) ∧ ∀ j x i, e (intermediateGoodTateOperator M H S p k j x) i =
          i.1.val j • e x i := by
  obtain ⟨P⟩ := exists_primitivePackets (M := M) (H := H) (p := p) («k» := k) hS
  have hi := fun a => (P a).irreducible hpM
  obtain ⟨e, he, ht⟩ := primitiveCoordinates_of_irreducible P
    (continuous_padicInt_algebraMap_padicAlgCl p) hi
  exact ⟨P, e, hi, he, ht⟩

#print axioms irreducible_of_primitivePacket
#print axioms IntermediateTatePrimitivePacket.irreducible
#print axioms exists_primitiveCoordinates_allLevels

end
end Paper60.OggPort
