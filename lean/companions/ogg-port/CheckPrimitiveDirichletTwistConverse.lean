import CheckGaloisCharacterCyclotomicConductor
import CheckPrimitiveNewformRepresentationTauCetiTwist
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open scoped ModularForm TensorProduct

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

/-- The classical good Frobenius polynomial of a weight-two eigenform, with
a specified common specialization of its complex coefficients. -/
def ClassicalPrimitiveFrobenius {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {N : ℕ} (ε : DirichletCharacter ℂ N) (g : CuspForm (Gamma1 N) 2)
    (ρ : Representation k Gal V) (ι : ℂ →+* k) (B : Finset ℕ) : Prop :=
  ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ∉ B →
    ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
      ∀ s : Gal, A.IsFrobeniusAt s ℓ →
        (ρ s).charpoly = X ^ 2 - C (ι (qCoeff g ℓ)) * X + C ((ℓ : k) * ι (ε (ℓ : ZMod N)))

private theorem lifted_character_prime {N L : ℕ} (χ : DirichletCharacter ℂ N)
    (hN : N ∣ L) {ℓ : ℕ} (hℓ : ℓ.Coprime L) :
    DirichletCharacter.changeLevel hN χ (ℓ : ZMod L) = χ (ℓ : ZMod N) := by
  rw [← ZMod.coe_unitOfCoprime ℓ hℓ, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    ZMod.coe_unitOfCoprime, ZMod.cast_natCast hN]

private theorem trace_det_scalarTwist_equiv {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] (ρ : Representation k Gal V)
    (σ : Representation k Gal W) (hV : Module.finrank k V = 2)
    (χ : Gal →* kˣ) (e : (scalarTwist ρ χ).Equiv σ) (s : Gal) :
    LinearMap.trace k W (σ s) = (χ s : k) * LinearMap.trace k V (ρ s) ∧
    LinearMap.det (σ s) = (χ s : k) ^ 2 * LinearMap.det (ρ s) := by
  have he : e.toLinearEquiv.conj (scalarTwist ρ χ s) = σ s := by
    ext w
    have hw := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap s (e.symm w)
    change e ((scalarTwist ρ χ s) (e.symm w)) = σ s (e (e.symm w)) at hw
    change e ((scalarTwist ρ χ s) (e.symm w)) = σ s w
    simpa only [e.apply_symm_apply] using hw
  change _ ∧ LinearMap.det (σ s) = _
  rw [← he, LinearMap.trace_conj', scalarTwist_apply, map_smul, smul_eq_mul]
  constructor
  · rfl
  · have h := LinearMap.det_conj ((χ s : k) • ρ s) e.toLinearEquiv
    change LinearMap.det (e.toLinearEquiv.conj ((χ s : k) • ρ s)) = _ at h
    rw [h, LinearMap.det_smul, hV]

section Converse

variable {N R : ℕ} [NeZero N] [NeZero R]
  {ε : DirichletCharacter ℂ N} {ε' : DirichletCharacter ℂ R}
  {g : CuspForm (Gamma1 N) 2} {g' : CuspForm (Gamma1 R) 2}
  {k V W : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Equivalence on an open normal subgroup, with an irreducible restriction,
identifies the second primitive form, including its level, as a classical
Dirichlet twist of the first. -/
theorem exists_primitiveDirichletTwist_of_restrictEquiv
    (hg : CuspForm.IsPrimitiveForm ε g) (hg' : CuspForm.IsPrimitiveForm ε' g')
    (ι : ℂ ≃+* k) (ρ : Representation k Gal V) (σ : Representation k Gal W)
    (hV : Module.finrank k V = 2) (hW : Module.finrank k W = 2)
    (B : Finset ℕ) (hρ : ClassicalPrimitiveFrobenius ε g ρ ι.toRingHom B)
    (hσ : ClassicalPrimitiveFrobenius ε' g' σ ι.toRingHom B)
    (D : Subgroup Gal) [D.Normal] (hD : IsOpen (D : Set Gal))
    [Representation.IsIrreducible (ρ.comp D.subtype)]
    (hres : Nonempty (Representation.Equiv (ρ.comp D.subtype) (σ.comp D.subtype))) :
    ∃ (m : ℕ) (hm : 0 < m),
      letI : NeZero m := ⟨hm.ne'⟩
      ∃ (κ : CyclotomicField m ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
      (ψ : DirichletCharacter ℂ m) (F : Newform N 2),
      ψ.IsPrimitive ∧ F.toCuspForm = g ∧ F.dirichletLift = ε ∧ R = F.primitiveTwistLevel ψ ∧
      (⇑g' : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm ∧
      D ≤ (dirichletGaloisCharacter ψ ι.toRingHom κ).ker ∧
      Nonempty ((scalarTwist ρ (dirichletGaloisCharacter ψ ι.toRingHom κ)).Equiv σ) := by
  classical
  obtain ⟨χ, hχD, ⟨e⟩⟩ := (restrict_equiv_iff_scalarTwist ρ σ D).mp hres
  let χC := (Units.map ι.symm.toMonoidHom).comp χ
  have hker : D ≤ χC.ker := by
    intro x hx
    change Units.map ι.symm.toMonoidHom (χ x) = 1
    rw [hχD ⟨x, hx⟩, map_one]
  obtain ⟨m, hm, κ, ψ, hψ, hψχ⟩ :=
    exists_primitiveDirichletCharacter_of_open_ker χC (Subgroup.isOpen_mono hker hD)
  let : NeZero m := ⟨hm.ne'⟩
  have hχ : dirichletGaloisCharacter ψ ι.toRingHom κ = χ := by
    ext s
    have h := DFunLike.congr_fun hψχ s
    change ψ.toUnitHom (levelCyclotomicCharacter m κ s) = Units.map ι.symm.toMonoidHom (χ s) at h
    change ι (ψ.toUnitHom (levelCyclotomicCharacter m κ s) : ℂ) = (χ s : k)
    rw [h]
    exact ι.apply_symm_apply _
  let L := N * m * R
  let : NeZero L := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne N) (NeZero.ne m)) (NeZero.ne R)⟩
  have hN : N ∣ L := (dvd_mul_right N m).trans (dvd_mul_right _ R)
  have hmL : m ∣ L := (dvd_mul_left m N).trans (dvd_mul_right _ R)
  have hR : R ∣ L := dvd_mul_left _ _
  have hgood (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓL : ℓ.Coprime L) (hB : ℓ ∉ B) :
      qCoeff g' ℓ = ψ (ℓ : ZMod m) * qCoeff g ℓ ∧
      ε' (ℓ : ZMod R) = ε (ℓ : ZMod N) * ψ (ℓ : ZMod m) ^ 2 := by
    let : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨A, s, hA, hs⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, hℓ⟩
    have hℓN := hℓ.coprime_iff_not_dvd.mp (hℓL.coprime_dvd_right hN)
    have hℓR := hℓ.coprime_iff_not_dvd.mp (hℓL.coprime_dvd_right hR)
    have hℓm := hℓ.coprime_iff_not_dvd.mp (hℓL.coprime_dvd_right hmL)
    obtain ⟨ht, hd⟩ := trace_det_of_rankTwo_charpoly (ρ s) (ι (qCoeff g ℓ)) ((ℓ : k) * ι (ε (ℓ : ZMod N))) hV (hρ ℓ hℓ hℓN hB A hA s hs)
    obtain ⟨ht', hd'⟩ := trace_det_of_rankTwo_charpoly (σ s) (ι (qCoeff g' ℓ)) ((ℓ : k) * ι (ε' (ℓ : ZMod R))) hW (hσ ℓ hℓ hℓR hB A hA s hs)
    have hχs : (χ s : k) = ι (ψ (ℓ : ZMod m)) := by
      rw [← hχ]
      exact dirichletGaloisCharacter_frobenius ψ ι.toRingHom κ hℓ hℓm A hA s hs
    obtain ⟨htrace, hdet⟩ := trace_det_scalarTwist_equiv ρ σ hV χ e s
    rw [ht, ht', hχs] at htrace
    rw [hd, hd', hχs] at hdet
    constructor
    · apply ι.injective
      rw [map_mul]
      exact htrace
    · apply ι.injective
      rw [map_mul, map_pow]
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero : (ℓ : k) ≠ 0)
      convert hdet using 1
      ring
  have hψneb : DirichletCharacter.changeLevel hR ε' = DirichletCharacter.changeLevel hN ε *
      (DirichletCharacter.changeLevel hmL ψ) ^ 2 := by
    apply DirichletCharacter.eq_iff_eventually_apply_prime_eq.mpr
    filter_upwards [B.eventually_cofinite_notMem, L.primeFactors.eventually_cofinite_notMem] with ℓ hB hL hℓ
    have hcop := hℓ.coprime_iff_not_dvd.mpr fun h => hL (Nat.mem_primeFactors.mpr ⟨hℓ, h, NeZero.ne L⟩)
    simpa only [pow_two, MulChar.mul_apply, lifted_character_prime _ _ hcop] using (hgood ℓ hℓ hcop hB).2
  obtain ⟨F, hF, hFε, hlev, hform⟩ := tauceti_primitiveTwist_level_eq_of_flt_primitivePackets
    hg hg' ψ hN hmL hR hψneb B (fun ℓ hℓ hcop hB => (hgood ℓ hℓ hcop hB).1)
  exact ⟨m, hm, κ, ψ, F, hψ, hF, hFε, hlev, hform, hχ ▸ (fun _ hx => hχD ⟨_, hx⟩), hχ ▸ ⟨e⟩⟩

end Converse

#print axioms exists_primitiveDirichletTwist_of_restrictEquiv

section Native

open ModularCurve Paper60.OggHecke

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
local notation "k" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N H S p k
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val
local notation "ρ" => intermediateTateEigenrepresentation N H S p k

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance (a : I) : AddCommGroup (E a) := Submodule.addCommGroup _
local instance (a : I) : Module.Free k (E a) := Module.Free.of_divisionRing _ _
local instance (a : I) : Module.Finite k (E a) :=
  Module.Finite.of_injective (E a).subtype Subtype.val_injective

variable {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) 2}
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)

/-- The generator equations selecting the classically normalized native block
determine its rank and its good Frobenius polynomial. -/
theorem classicalPrimitiveFrobenius_of_primitiveTateBlock (hg : CuspForm.IsPrimitiveForm ε g)
    (hS : S.Finite)
    (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)
    (ι : ℂ →+* k) (a : I)
    (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j)))
    (B : Finset ℕ) (hp : p ∈ B) (hSB : S ⊆ (B : Set ℕ)) :
    Module.finrank k (E a) = 2 ∧ ClassicalPrimitiveFrobenius ε g (ρ a) ι B := by
  let f := ι.comp (ev).range.subtype
  obtain ⟨b, _, hdim, _, hb, _, hF, _, _⟩ :=
    exists_classicallyNormalized_primitiveTateQuotient N S H p k hg hS htriv f
  have heq : b = a := Subtype.ext (funext fun j => (hb j).trans (ha j).symm)
  subst b
  refine ⟨hdim, ?_⟩
  intro ℓ hℓ hℓN hB A hA s hs
  have hℓS : ℓ ∉ S := fun h => hB (hSB h)
  have hℓp : ℓ ≠ p := fun h => hB (h ▸ hp)
  have hpoly := hF ℓ hℓ hℓS hℓN hℓp A hA s hs
  let u := ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)
  change LinearMap.charpoly (R := k) (M := E a) (ρ a s) =
      X ^ 2 - C (ι (ev (MvPolynomial.X (.inl ⟨ℓ, hℓ, hℓN, hℓS⟩)))) * X +
      C ((ℓ : k) * ι (ev (MvPolynomial.X (.inr u)))) at hpoly
  simpa only [MvPolynomial.eval₂Hom_X', primitivePacket, DirichletCharacter.changeLevel_self,
    u, ZMod.coe_unitOfCoprime] using hpoly

variable (R : ℕ) [NeZero R] (H' : Subgroup (ZMod R)ˣ) (S' : Set ℕ)
variable {ε' : DirichletCharacter ℂ R} {g' : CuspForm (Gamma1 R) 2}
local notation "I'" => IntermediateTateEigencharacters R H' S' p k
local notation "E'" => fun a : I' => heckeEigenspace (intermediateGoodTateOperator R H' S' p k) a.val
local notation "σ" => intermediateTateEigenrepresentation R H' S' p k
local notation "ev'" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket R S' (dvd_refl R) ε' g')

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH R H')) :=
  (moduleFinite_and_free_padicInt_tateModule_jH R p H').1
local instance (a : I') : AddCommGroup (E' a) := Submodule.addCommGroup _
local instance (a : I') : Module.Free k (E' a) := Module.Free.of_divisionRing _ _
local instance (a : I') : Module.Finite k (E' a) :=
  Module.Finite.of_injective (E' a).subtype Subtype.val_injective

/-- On the classically normalized primitive Tate blocks, an isomorphism
after restriction to an open normal subgroup with irreducible restriction
forces a primitive classical Dirichlet twist with the stated exact level. -/
theorem exists_primitiveDirichletTwist_of_primitiveTateBlock_restrictEquiv
    (hg : CuspForm.IsPrimitiveForm ε g) (hg' : CuspForm.IsPrimitiveForm ε' g')
    (hS : S.Finite) (hS' : S'.Finite)
    (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)
    (htriv' : ∀ u : (ZMod R)ˣ, u ∈ H' → DirichletCharacter.changeLevel (dvd_refl R) ε' (u : ZMod R) = 1)
    (ι : ℂ ≃+* k) (a : I) (a' : I')
    (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j)))
    (ha' : ∀ j, a'.val j = ι ((ev') (conjugatePrimitivePacketPolynomial R S' j)))
    (D : Subgroup Gal) [D.Normal] (hD : IsOpen (D : Set Gal))
    [Representation.IsIrreducible ((ρ a).comp D.subtype)]
    (hres : Nonempty (Representation.Equiv ((ρ a).comp D.subtype) ((σ a').comp D.subtype))) :
    ∃ (m : ℕ) (hm : 0 < m),
      letI : NeZero m := ⟨hm.ne'⟩
      ∃ (κ : CyclotomicField m ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
        (ψ : DirichletCharacter ℂ m) (F : Newform N 2),
        ψ.IsPrimitive ∧ F.toCuspForm = g ∧ F.dirichletLift = ε ∧ R = F.primitiveTwistLevel ψ ∧
        (⇑g' : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm ∧
        D ≤ (dirichletGaloisCharacter ψ ι.toRingHom κ).ker ∧
        Nonempty ((scalarTwist (ρ a) (dirichletGaloisCharacter ψ ι.toRingHom κ)).Equiv (σ a')) := by
  classical
  let B := insert p (hS.toFinset ∪ hS'.toFinset)
  have hp : p ∈ B := Finset.mem_insert_self _ _
  have hSB : S ⊆ (B : Set ℕ) := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (hS.mem_toFinset.mpr h))
  have hSB' : S' ⊆ (B : Set ℕ) := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (hS'.mem_toFinset.mpr h))
  obtain ⟨hd, hρ⟩ := classicalPrimitiveFrobenius_of_primitiveTateBlock N H S p hg hS htriv
    ι.toRingHom a ha B hp hSB
  obtain ⟨hd', hσ⟩ := classicalPrimitiveFrobenius_of_primitiveTateBlock R H' S' p hg' hS' htriv'
    ι.toRingHom a' ha' B hp hSB'
  exact exists_primitiveDirichletTwist_of_restrictEquiv hg hg' ι (ρ a) (σ a')
    hd hd' B hρ hσ D hD hres

end Native

#print axioms classicalPrimitiveFrobenius_of_primitiveTateBlock
#print axioms exists_primitiveDirichletTwist_of_primitiveTateBlock_restrictEquiv


end
end Paper60.OggPort
