import CheckOldformTateDecomposition
import CheckOldformTateSquarefree
import CheckPrimitiveNewformRepresentationTauCeti
import Paper60.CharacterHeckeWork.CMNext.Result

/-! Simultaneous Galois and good Hecke coordinates for the entire Tate module at
squarefree level, using the rank-two primitive blocks and geometric degeneracy
maps at every arithmetic packet. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ}
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "T" => intermediateGoodTateOperator M H S p k

/-- A classical primitive form and specialization realizing a prescribed
arithmetic Hecke and diamond packet. -/
structure IntermediateTatePrimitivePacket (hS : S.Finite) (a : I) where
  level : ℕ
  level_dvd : level ∣ M
  nebentypus : DirichletCharacter ℂ level
  form : CuspForm (CongruenceSubgroup.Gamma1 level) 2
  isPrimitive : CuspForm.IsPrimitiveForm nebentypus form
  trivialOnSubgroup : ∀ u : (ZMod M)ˣ, u ∈ H →
    DirichletCharacter.changeLevel level_dvd nebentypus (u : ZMod M) = 1
  specialization :
    (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
      (primitivePacket M S level_dvd nebentypus form)).range →+* k
  eigencharacter_eq :
    intermediateTateEigencharacter_of_primitivePacket M H S p k hS level_dvd
      isPrimitive trivialOnSubgroup specialization = a

local notation "Packet" =>
  IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k)

namespace IntermediateTatePrimitivePacket

variable {hS : S.Finite} {a : IntermediateTateEigencharacters M H S p k}
  (P : IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)

instance instNeZeroLevel : NeZero (P.level : ℕ) where
  out := by
    intro h
    have hd := P.level_dvd
    rw [h, zero_dvd_iff] at hd
    exact NeZero.ne M hd

/-- The arithmetic primitive packet at the lower level. -/
abbrev lowerEigencharacter : IntermediateTateEigencharacters P.level
    (H.map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p k :=
  oldformLowerEigencharacter H S p k P.level_dvd P.isPrimitive hS P.trivialOnSubgroup
    P.specialization

/-- The primitive Tate constituent from which the geometric oldform copies arise. -/
abbrev Space := heckeEigenspace
  (intermediateGoodTateOperator P.level (H.map (ZMod.unitsMap P.level_dvd))
    (oldformLowerOmissions M S) p k) P.lowerEigencharacter.val

/-- The Galois action on the primitive constituent. -/
abbrev rep : Representation k Gal P.Space :=
  intermediateTateEigenrepresentation P.level (H.map (ZMod.unitsMap P.level_dvd))
    (oldformLowerOmissions M S) p k P.lowerEigencharacter

/-- One geometric copy for each divisor of the level ratio. -/
def copies : ℕ := (M / P.level).divisors.card

omit [IsAlgClosed k] in
theorem finrank_space : Module.finrank k P.Space = 2 :=
  oldformLowerEigencharacter_finrank H S p k P.level_dvd P.isPrimitive hS
    P.trivialOnSubgroup P.specialization

/-- Invert the sum of geometric degeneracy maps to give copy coordinates for a
single arithmetic block. -/
theorem exists_squarefreeCopiedCoordinates (hpS : p ∈ S) (hM : Squarefree M) :
    ∃ e : heckeEigenspace T a.val ≃ₗ[k] (Fin P.copies → P.Space),
      ∀ s x i, e ((intermediateTateEigenrepresentation M H S p k a) s x) i =
        P.rep s (e x i) := by
  classical
  have hfactor : Squarefree (P.level * (M / P.level)) := by
    rwa [Nat.mul_div_cancel' P.level_dvd]
  obtain ⟨hcoprime, _, hratio⟩ := Nat.squarefree_mul_iff.mp hfactor
  obtain ⟨e, he, _⟩ := exists_squarefree_intermediateOldformDegeneracyEquiv H S p k
    P.level_dvd P.isPrimitive hS P.trivialOnSubgroup P.specialization hpS hratio hcoprime
  let D := {d : ℕ // d ∈ Nat.divisors (M / P.level)}
  have hd : Fintype.card D = P.copies := Fintype.card_coe _
  let c : D ≃ Fin P.copies := Fintype.equivFinOfCardEq hd
  let f := e.symm.trans (LinearEquiv.funCongrLeft k P.Space c.symm)
  let upper := intermediateTateEigencharacter_of_primitivePacket M H S p k hS P.level_dvd
    P.isPrimitive P.trivialOnSubgroup P.specialization
  have hG (s : Gal) (x : heckeEigenspace T upper.val) :
      e.symm (intermediateTateEigenrepresentation M H S p k upper s x) =
        fun d => P.rep s (e.symm x d) := by
    apply e.injective
    rw [e.apply_symm_apply]
    have h := he s (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hcopy (b : I) (hb : upper = b) :
      ∃ e : heckeEigenspace T b.val ≃ₗ[k] (Fin P.copies → P.Space),
        ∀ s x i, e ((intermediateTateEigenrepresentation M H S p k b) s x) i =
          P.rep s (e x i) := by
    subst b
    refine ⟨f, fun s x i => ?_⟩
    exact congrFun (hG s x) (c.symm i)
  exact hcopy a P.eigencharacter_eq

end IntermediateTatePrimitivePacket

/-- At squarefree level the entire intermediate Jacobian Tate module splits
into the geometric oldform copies of actual rank-two primitive Tate blocks.
Good Hecke and diamond operators are scalar on each indexed copy, and Galois
acts through its primitive representation. -/
theorem exists_squarefree_intermediateTatePrimitiveCoordinates
    (hS : S.Finite) (hpS : p ∈ S) (hM : Squarefree M) :
    ∃ (P : (a : I) → Packet hS a)
      (e : (k ⊗[ℤ_[p]] TateModule p (JH M H)) ≃ₗ[k]
        (∀ i : Σ a : I, Fin (P a).copies, (P i.1).Space)),
      (∀ a, Module.finrank k (P a).Space = 2) ∧
      (∀ (s : Gal) x i, e (intermediateTateRepresentation M H p k s x) i =
        (P i.1).rep s (e x i)) ∧
      ∀ j x i, e (T j x) i = i.1.val j • e x i := by
  classical
  have hpkt (a : I) : Nonempty (Packet hS a) := by
    obtain ⟨L, hL, ε, g, hg, htriv, _, ϕ, _, hϕ⟩ :=
      exists_primitiveForm_exact_intermediateTate_multiplicity M H S p k hS a
    exact ⟨⟨L, hL, ε, g, hg, htriv, ϕ, Subtype.ext (funext hϕ)⟩⟩
  let P (a : I) := Classical.choice (hpkt a)
  obtain ⟨e, hG, hT⟩ := exists_intermediateTateCopiedCoordinates M H S p k
    (V := fun a => (P a).Space) (fun a => (P a).copies) (fun a => (P a).rep)
    (fun a => (P a).exists_squarefreeCopiedCoordinates hpS hM)
  exact ⟨P, e, fun a => (P a).finrank_space, hG, hT⟩

namespace IntermediateTatePrimitivePacket

variable {hS : S.Finite} {a : IntermediateTateEigencharacters M ⊤ S p k}
  (P : IntermediateTatePrimitivePacket (M := M) (H := ⊤) (S := S) (p := p) (k := k) hS a)

omit [IsAlgClosed k] in
/-- On the full diamond quotient, the primitive nebentypus is trivial. -/
theorem nebentypus_eq_one_of_top : P.nebentypus = 1 := by
  ext u
  obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective P.level_dvd u
  rw [MulChar.one_apply_coe]
  simpa only [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val] using
    P.trivialOnSubgroup v (Subgroup.mem_top v)

omit [IsAlgClosed k] in
/-- Each arithmetic packet for the full diamond quotient at squarefree level
is matched to a classical newform without CM by any negative fundamental
quadratic discriminant. -/
theorem exists_tauceti_newform_withoutCM_of_squarefree_top (hM : Squarefree M) :
    ∃ F : HeckeRing.GL2.Newform P.level 2,
      F.toCuspForm = P.form ∧ F.dirichletLift = P.nebentypus ∧ F.χ = 1 ∧
      ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
        ¬ Paper60.CMBridgeWork.DimensionBridge.HasCMBy F D := by
  obtain ⟨F, hF, hε⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm P.isPrimitive
  have hχ : F.χ = 1 := by
    rw [← F.dirichletLift_equivToUnitHom, hε, P.nebentypus_eq_one_of_top, MulChar.equivToUnitHom_one]
  exact ⟨F, hF, hε, hχ, fun _ hD => Paper60.CharacterHeckeWork.CMNext.not_hasCMBy_of_squarefree
    F hχ (hM.squarefree_of_dvd P.level_dvd) hD⟩

end IntermediateTatePrimitivePacket

#print axioms IntermediateTatePrimitivePacket.finrank_space
#print axioms IntermediateTatePrimitivePacket.exists_squarefreeCopiedCoordinates
#print axioms exists_squarefree_intermediateTatePrimitiveCoordinates
#print axioms IntermediateTatePrimitivePacket.nebentypus_eq_one_of_top
#print axioms IntermediateTatePrimitivePacket.exists_tauceti_newform_withoutCM_of_squarefree_top

end
end Paper60.OggPort
