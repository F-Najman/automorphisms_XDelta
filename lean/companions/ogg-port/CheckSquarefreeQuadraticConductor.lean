import CheckPrimitiveIrreducibilityComplete

/-! Reduction of the squarefree X₀ conductor question to primitive quadratic
twists between distinct Hecke characters. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types true

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Representation
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section General

variable {k V W : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W]

omit [CharZero k] [IsAlgClosed k] in
/-- A twist between rank-two blocks of equal determinant is quadratic. -/
theorem square_eq_one_of_equiv_equal_det (ρ : Representation k Gal V)
    (σ : Representation k Gal W) (χ : Gal →* kˣ) (e : (scalarTwist ρ χ).Equiv σ)
    (hV : Module.finrank k V = 2)
    (hd : ∀ s, LinearMap.det (σ s) = LinearMap.det (ρ s)) (s : Gal) : χ s ^ 2 = 1 := by
  have he : e.toLinearEquiv.conj (scalarTwist ρ χ s) = σ s := by
    ext w
    have hw := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap s (e.symm w)
    change e ((scalarTwist ρ χ s) (e.symm w)) = σ s (e (e.symm w)) at hw
    change e ((scalarTwist ρ χ s) (e.symm w)) = σ s w
    simpa only [e.apply_symm_apply] using hw
  have h := LinearMap.det_conj (scalarTwist ρ χ s) e.toLinearEquiv
  change LinearMap.det (e.toLinearEquiv.conj (scalarTwist ρ χ s)) = _ at h
  rw [he, hd, scalarTwist_apply, LinearMap.det_smul, hV] at h
  have hunit := (Group.isUnit s).map ρ
  have hn : LinearMap.det (ρ s) ≠ 0 := (hunit.map LinearMap.det).ne_zero
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)

omit [CharZero k] in
/-- A strongly irreducible representation has no nontrivial self-twist with
open kernel. Apply Schur on that kernel to the identity intertwiner. -/
theorem eq_one_of_selfTwist_open [Nontrivial V] (ρ : Representation k Gal V)
    (χ : Gal →* kˣ) (e : (scalarTwist ρ χ).Equiv ρ)
    (hD : IsOpen (χ.ker : Set Gal))
    (hirr : ∀ D : Subgroup Gal, IsOpen (D : Set Gal) →
      Representation.IsIrreducible (ρ.comp D.subtype)) : χ = 1 := by
  let _ := hirr χ.ker hD
  ext s
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := restrictedIntertwiner_twist_commutation (H := χ.ker) χ le_rfl e 1 s (ρ s⁻¹ v)
  change ρ s (ρ s⁻¹ v) = (χ s : k) • ρ s (ρ s⁻¹ v) at h
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact smul_left_injective k hv (h.symm.trans (one_smul k v).symm)

end General

variable {M : ℕ} [NeZero M] {S : Set ℕ} {p : ℕ} [Fact p.Prime] {hS : S.Finite}
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I" => IntermediateTateEigencharacters M H₀ S p k
local notation "Packet" => IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S)
  (p := p) (k := k) hS

/-- All primitive constituents of the full diamond quotient have the same
determinant, including the constituents of smaller primitive level. -/
theorem topPrimitivePacket_det {a : I} (P : Packet a)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (s : Gal) :
    LinearMap.det (A := k) (M := P.Space) (P.rep s) =
      algebraMap ℤ_[p] k (↑(cyclotomicCharacter ℚbar p s.toRingEquiv) : ℤ_[p]) := by
  have hd := oldformPrimitiveTate_det_eq_positiveDiamond H₀ S p k P.level_dvd
    P.isPrimitive hS P.trivialOnSubgroup P.specialization κ s
  let d := (levelCyclotomicCharacter M κ s)⁻¹
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    (primitivePacket M S P.level_dvd P.nebentypus P.form)
  have hone : ev.rangeRestrict (MvPolynomial.X (.inr d)) = 1 := by
    apply Subtype.ext
    change ev (MvPolynomial.X (.inr d)) = 1
    rw [show ev (MvPolynomial.X (.inr d)) =
        primitivePacket M S P.level_dvd P.nebentypus P.form (.inr d) by
          simp [ev]]
    exact P.trivialOnSubgroup d (Subgroup.mem_top d)
  change LinearMap.det (A := k) (M := P.Space) (P.rep s) =
    _ * P.specialization (ev.rangeRestrict (MvPolynomial.X (.inr d))) at hd
  rwa [hone, map_one, mul_one] at hd

variable (κ : CyclotomicField M ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
variable (P : (a : IntermediateTateEigencharacters M (⊤ : Subgroup (ZMod M)ˣ) S p k) →
    IntermediateTatePrimitivePacket (M := M) (H := (⊤ : Subgroup (ZMod M)ˣ)) (S := S)
      (p := p) (k := k) hS a)

/-- The conductor divisibility needed for distinct primitive constituents.
Only nontrivial primitive quadratic Dirichlet characters occur in this test. -/
def TopQuadraticConductorBound : Prop :=
  ∀ (a b : I), a ≠ b → ∀ (m : ℕ) [NeZero m], 1 < m →
    ∀ (κm : CyclotomicField m ℚ →ₐ[ℚ] ℚbar) (ε : DirichletCharacter k m),
      ε.IsPrimitive → ε ^ 2 = 1 →
      Nonempty (Representation.Equiv (V := (P a).Space) (W := (P b).Space)
        (scalarTwist (V := (P a).Space) (P a).rep
          (ε.toUnitHom.comp (levelCyclotomicCharacter m κm))) (P b).rep) → m ∣ M

variable [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]

omit [T2Space k] [CharZero k] [IsAlgClosed k] [Algebra ℤ_[p] k] [Algebra ℚ_[p] k]
    [IsScalarTower ℤ_[p] ℚ_[p] k] in
private theorem continuous_of_two_matrices {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k Gal V) (σ : Representation k Gal W)
    (χ : Gal →* kˣ) (e : (scalarTwist ρ χ).Equiv σ)
    (hV : Module.finrank k V = 2) (hW : Module.finrank k W = 2)
    (ha : ∀ b : Module.Basis (Fin 2) k V, Continuous fun s => LinearMap.toMatrix b b (ρ s))
    (hb : ∀ b : Module.Basis (Fin 2) k W, Continuous fun s => LinearMap.toMatrix b b (σ s)) :
    Continuous χ := by
  let _ : FiniteDimensional k V := Module.finite_of_finrank_pos (by rw [hV]; decide)
  let _ : FiniteDimensional k W := Module.finite_of_finrank_pos (by rw [hW]; decide)
  let ba := Module.finBasisOfFinrankEq k V hV
  let bb := Module.finBasisOfFinrankEq k W hW
  exact continuous_scalarTwist_character_of_equiv σ ρ χ e.symm bb ba (hb bb) (ha ba)

omit [T2Space k] in
/-- Every twist between primitive constituents on X₀ is a continuous
quadratic character in the arithmetic Tate realization. -/
theorem continuous_quadratic_of_topTwist (hc : Continuous (algebraMap ℤ_[p] k))
    (a b : I) (χ : Gal →* kˣ)
    (e : Representation.Equiv (V := (P a).Space) (W := (P b).Space)
      (scalarTwist (V := (P a).Space) (P a).rep χ) (P b).rep) :
    Continuous χ ∧ ∀ s, χ s ^ 2 = 1 := by
  let _ : AddCommGroup (P a).Space := Submodule.addCommGroup _
  let _ : AddCommGroup (P b).Space := Submodule.addCommGroup _
  constructor
  · exact continuous_of_two_matrices (V := (P a).Space) (W := (P b).Space)
      (P a).rep (P b).rep χ e (P a).finrank_space (P b).finrank_space
      (fun b₀ => continuous_intermediateTateEigenmatrix (P a).level
        ((H₀).map (ZMod.unitsMap (P a).level_dvd)) p k hc (oldformLowerOmissions M S)
        (P a).lowerEigencharacter (ι := Fin 2) b₀)
      (fun b₀ => continuous_intermediateTateEigenmatrix (P b).level
        ((H₀).map (ZMod.unitsMap (P b).level_dvd)) p k hc (oldformLowerOmissions M S)
        (P b).lowerEigencharacter (ι := Fin 2) b₀)
  · let _ : FiniteDimensional k (P a).Space := Module.finite_of_finrank_pos
      (by rw [(P a).finrank_space]; decide)
    let κ₀ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
    exact square_eq_one_of_equiv_equal_det (V := (P a).Space) (W := (P b).Space)
      (P a).rep (P b).rep χ e (P a).finrank_space
      (fun s => (topPrimitivePacket_det (P b) κ₀ s).trans (topPrimitivePacket_det (P a) κ₀ s).symm)

/-- With strong irreducibility, the conductor question only involves
distinct blocks. The diagonal case follows by Schur on the open kernel. -/
theorem topTwists_of_quadratic_conductor (hc : Continuous (algebraMap ℤ_[p] k))
    (hirr : ∀ a (D : Subgroup Gal), IsOpen (D : Set Gal) →
      letI : AddCommGroup (P a).Space := Submodule.addCommGroup _
      Representation.IsIrreducible ((P a).rep.comp D.subtype))
    (hbound : TopQuadraticConductorBound P) :
    ∀ (a b : I) (χ : Gal →* kˣ),
      Nonempty (Representation.Equiv (V := (P a).Space) (W := (P b).Space)
        (scalarTwist (V := (P a).Space) (P a).rep χ) (P b).rep) →
        (levelCyclotomicCharacter M κ).ker ≤ χ.ker := by
  rintro a b χ ⟨e⟩
  obtain ⟨hcont, hsq⟩ := continuous_quadratic_of_topTwist P hc a b χ e
  have hc' := Units.continuous_val.comp hcont
  by_cases hab : a = b
  · subst b
    have hD := isOpen_galoisCharacter_ker_of_finiteOrder χ hc' 2 (by decide) hsq
    let _ : FiniteDimensional k (P a).Space := Module.finite_of_finrank_pos
      (by rw [(P a).finrank_space]; decide)
    let _ := Module.nontrivial_of_finrank_pos (R := k) (M := (P a).Space)
      (by rw [(P a).finrank_space]; decide)
    have h := eq_one_of_selfTwist_open (V := (P a).Space) (P a).rep χ e hD (hirr a)
    intro s _
    rw [MonoidHom.mem_ker, h, MonoidHom.one_apply]
  obtain ⟨m, hm, κm, ε, hε, hε₂, hf⟩ := exists_primitiveQuadraticDirichletCharacter χ hc' hsq
  let : NeZero m := ⟨hm.ne'⟩
  have hd : m ∣ M := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h|h
    · exact h ▸ one_dvd M
    · exact hbound a b hab m h κm ε hε hε₂ (by rw [hf]; exact ⟨e⟩)
  intro s hs
  have h := DFunLike.congr_fun (levelCyclotomicCharacter_unitsMap hd κm κ) s
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hs, map_one] at h
  rw [MonoidHom.mem_ker, ← hf, MonoidHom.comp_apply, ← h, map_one]

#print axioms continuous_quadratic_of_topTwist
#print axioms topTwists_of_quadratic_conductor

#print axioms square_eq_one_of_equiv_equal_det
#print axioms eq_one_of_selfTwist_open
#print axioms topPrimitivePacket_det

end
end Paper60.OggPort

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke
noncomputable section

variable (M : ℕ) [NeZero M] (S : Set ℕ) (p : ℕ) [Fact p.Prime] (hS : S.Finite)
local notation "Kₚ" => PadicAlgCl p
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I" => IntermediateTateEigencharacters M H₀ S p Kₚ
local notation "Packet" => IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S)
  (p := p) (k := Kₚ) hS

/-- At squarefree level on X₀ with a good Tate prime, the conductor bound
for distinct primitive blocks suffices for the Section 3 realization. The
geometric coordinates and restriction irreducibility are supplied here. -/
theorem exists_squarefreeTop_nonCMRealization_of_quadratic_conductor
    (hpS : p ∈ S) (hM : Squarefree M) (hpM : ¬ p ∣ M)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ P : (a : I) → Packet a, HasTopPrimitiveCoordinates P ∧
      (TopQuadraticConductorBound P → HasTopNonCMRealization κ P) := by
  obtain ⟨P, hP, hirr⟩ :=
    exists_squarefreeTop_stronglyIrreducibleCoordinates M S p hS hpS hM hpM
  refine ⟨P, hP, fun h => ?_⟩
  exact hasTopNonCMRealization_of_coordinates κ P hP
    (topTwists_of_quadratic_conductor κ P
      (continuous_padicInt_algebraMap_padicAlgCl p) hirr h) hirr

#print axioms exists_squarefreeTop_nonCMRealization_of_quadratic_conductor

end
end Paper60.OggPort
