import CheckLevel63HeckeGeneric
import CheckSpecialFrobeniusTransport
import CheckSpecialTateFaithful
import CheckReductionTateFrobenius

/-! Proposition 9.1. All geometric automorphisms of the two curves at 127
commute with the square of coefficient Frobenius. The nontrivial diamond
on the degree-two cover stays central in the full geometric group. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Paper60.Specialization

open ModularCurve

theorem coeffAutHom_surjective (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    {K E : Type} [Field K] [Field E] (e : K ≃+* E) :
    Function.Surjective (coeffAutHom N Δ e) := by
  intro g
  refine ⟨coeffAutHom N Δ e.symm g, ?_⟩
  apply AlgEquiv.ext
  intro y
  let r := coeffFieldEquiv N Δ e
  change r (r.symm (g (r (r.symm y)))) = g y
  rw [r.apply_symm_apply, r.apply_symm_apply]

#print axioms coeffAutHom_surjective

end Paper60.Specialization

namespace Paper60.Level63.HeckeTate

open ModularCurve AlgebraicCurve IsLocalRing Paper60.Specialization
noncomputable section

local instance : Fact (Nat.Prime 127) := ⟨by decide⟩
local notation "Qb" => AlgebraicClosure ℚ
local notation "Fb" => AlgebraicClosure (ZMod 127)
private theorem good : ¬ 127 ∣ 63 := by decide
private theorem hp : 2 ≠ (127 : ℕ) := by decide

variable (Δ : Subgroup (ZMod 63)ˣ) (hΔ : Δ = delta63 ∨ Δ = ⊤)
local notation "Γ" => CohCarrier.GammaH 63 Δ

section Residue
variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime 127)
  [CharP (ResidueField A) 127] [IsAlgClosed (ResidueField A)]
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 127)
local notation "k" => ResidueField A
local notation "X" => qExpFunctionFieldC k Γ
local notation "ρ" => specializationRep 63 Δ good A hA 2 hp
local notation "τ" => specialConj (qExpArithFrobC 127 k Γ)

include hΔ in
theorem faithful127 : Function.Injective ρ := by
  apply specializationRep_injective
  obtain ⟨hg, hb⟩ := genera Δ hΔ
  exact special_tate_faithful_of_large 63 Δ good hg k 2
    (mt (CharP.cast_eq_zero_iff k 127 2).mp (by decide)) hb

include hΔ hA hσ in
theorem square_residue (g : X ≃ₐ[k] X) : τ^[2] g = g := by
  obtain ⟨hg, hb⟩ := genera Δ hΔ
  have : Finite (X ≃ₐ[k] X) := finite_special_aut 63 Δ good hg hb k
  exact square_arithmetic Δ hΔ 2 hp A hA σ hσ ρ τ (faithful127 Δ hΔ A hA)
    (specializationRep_frobenius 63 Δ good A hA 2 hp σ hσ) g

local notation "Xδ" => qExpFunctionFieldC k (CohCarrier.GammaH 63 delta63)

include hσ in
theorem central_residue
    (hg : 0 < genusFF Qb (xHFunctionFieldBar 63 delta63))
    (d : (ZMod 63)ˣ) (hd : d ∉ delta63) (g : Xδ ≃ₐ[k] Xδ) :
    Commute g (specialization 63 delta63 good A hA hg (diamondAutHBar 63 delta63 d)) := by
  obtain ⟨hgen, hb⟩ := genera delta63 (.inl rfl)
  have : Finite (Xδ ≃ₐ[k] Xδ) := finite_special_aut 63 delta63 good hgen hb k
  apply central_arithmetic 2 hp A hA σ hσ
    (specializationRep 63 delta63 good A hA 2 hp)
    (specialConj (qExpArithFrobC 127 k (CohCarrier.GammaH 63 delta63)))
    (faithful127 delta63 (.inl rfl) A hA)
    (specializationRep_frobenius 63 delta63 good A hA 2 hp σ hσ) _ _ g
  rw [specializationRep_specialization]
  exact diamond_of_not_mem 2 d hd

end Residue

local notation "X" => qExpFunctionFieldC Fb Γ
local notation "φ" => iterateFrobeniusEquiv Fb 127 2
local notation "Fr" => qExpCoeffRingAut Γ φ
local notation "Fa" => xHFunctionFieldBar 63 Δ
local notation "B" => fixed Fr

include hΔ in
/-- Over the literal algebraic closure, on every Laurent function. -/
theorem square_geometric (g : X ≃ₐ[Fb] X) (x : X) : Fr (g x) = g (Fr x) := by
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨127, by decide⟩
  change A.LiesOverPrime 127 at hA
  have : CharP (ResidueField A) 127 := A.charP_residueField_of_liesOverPrime_def (by decide) hA
  have : IsAlgClosed (ResidueField A) := A.isAlgClosed_residueField
  obtain ⟨e⟩ := ValuationSubring.nonempty_residueField_ringEquiv_algebraicClosure_zmod_of_liesOverPrime A hA
  exact transport_frobenius_commutes 63 Δ 2 e
    (fun a => frobenius_commutes_of_iterate 63 Δ (ResidueField A) 2 a
      (square_residue Δ hΔ A hA σ hσ a)) g x

include hΔ in
theorem square_pic0 (g : X ≃ₐ[Fb] X) (z : Pic0 Fb X) :
    qExpCoeffSemilinearAut Γ φ • (g • z) = g • (qExpCoeffSemilinearAut Γ φ • z) :=
  pic0_commutes_of_frobenius 63 Δ 2 (square_geometric Δ hΔ) g z

theorem constants_card : Nat.card (fixed φ) = 16129 :=
  fixed_constants_card (ℓ := 127) 2 (by decide)

include hΔ in
theorem order_dvd_fixed :
    let _ := fixedAlgebra 63 Δ φ
    Nat.card (Fa ≃ₐ[Qb] Fa) ∣ Nat.card (B ≃ₐ[fixed φ] B) :=
  geometric_aut_dvd_fixed_aut 63 Δ 2 good (genera Δ hΔ).1 (square_pic0 Δ hΔ)

include hΔ in
theorem exhaustion_of_cover
    (G : Subgroup (Fa ≃ₐ[Qb] Fa)) [Finite G] {ι : Type*} [Finite ι]
    (hsize : Nat.card ι ≤ Nat.card G)
    (hcover : let _ := fixedAlgebra 63 Δ φ
              ∃ f : ι → (B ≃ₐ[fixed φ] B), Function.Surjective f) :
    G = ⊤ ∧ Nat.card (Fa ≃ₐ[Qb] Fa) = Nat.card G :=
  geometric_aut_exhaustion_of_frobenius 63 Δ 2 good (genera Δ hΔ).1
    (square_pic0 Δ hΔ) G hsize hcover

local notation "FX" => xHFunctionFieldBar 63 delta63
local notation "SX" => xHFunctionFieldC Fb 63 delta63

/-- An injective specialization over the indicated algebraic closures whose
nontrivial diamond is a central involution in the entire geometric group. -/
theorem geometric_diamond :
    ∃ r : (FX ≃ₐ[Qb] FX) →* (SX ≃ₐ[Fb] SX), Function.Injective r ∧
      ∀ d : (ZMod 63)ˣ, d ∉ delta63 →
        orderOf (r (diamondAutHBar 63 delta63 d)) = 2 ∧
        ∀ g : SX ≃ₐ[Fb] SX, Commute g (r (diamondAutHBar 63 delta63 d)) := by
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨127, by decide⟩
  change A.LiesOverPrime 127 at hA
  have : CharP (ResidueField A) 127 := A.charP_residueField_of_liesOverPrime_def (by decide) hA
  have : IsAlgClosed (ResidueField A) := A.isAlgClosed_residueField
  obtain ⟨e⟩ := ValuationSubring.nonempty_residueField_ringEquiv_algebraicClosure_zmod_of_liesOverPrime A hA
  have hg := (genera delta63 (.inl rfl)).1
  have hpos : 0 < genusFF Qb FX := by rw [genusFF_eq_analyticGenus]; omega
  let f := coeffAutHom 63 delta63 e
  let r := f.comp (specialization 63 delta63 good A hA hpos)
  have hi : Function.Injective r :=
    (coeffAutHom_injective 63 delta63 e).comp (specialization_injective 63 delta63 good A hA hg)
  refine ⟨r, hi, fun d hd => ⟨(orderOf_injective _ hi _).trans (orderOf_diamondAutHBar d hd), ?_⟩⟩
  intro g
  obtain ⟨a, rfl⟩ := coeffAutHom_surjective 63 delta63 e g
  exact (central_residue A hA σ hσ hpos d hd a).map f

#print axioms geometric_diamond
#print axioms faithful127
#print axioms square_residue
#print axioms central_residue
#print axioms square_geometric
#print axioms square_pic0
#print axioms constants_card
#print axioms order_dvd_fixed
#print axioms exhaustion_of_cover

end
end Paper60.Level63.HeckeTate
