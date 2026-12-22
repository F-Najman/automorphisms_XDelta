import WeightedUnique

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weighted

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH image_orb mem_orb_self)
open private modularLatticeScale modularLatticeScale_mul modularLatticeScale_ne_zero
  from CheckPaper60DiamondNormalization

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

/-- An automorphism of the marked pair in the Weierstrass model. -/
abbrev Aut (Δ : Subgroup (ZMod N)ˣ) (z : ℍ) := MarkedIso Δ z z

theorem aut_of_stabilizer (z : ℍ) (g : stabilizer ΓΔ z) :
    ∃ e : Aut Δ z, ∀ x, e.equiv (point z x) = point z (modularLatticeScale g.val.val z * x) := by
  suffices ∀ w : ℍ, g.val.val • z = w → ∃ e : MarkedIso Δ w z,
      ∀ x, e.equiv (point w x) = point z (modularLatticeScale g.val.val z * x) from
    this z g.property
  rintro _ rfl
  refine ⟨changeIso g.val z, fun x => ?_⟩
  rw [← uniformize_mk]
  change uniformize z (modularTorusEquiv _ _
    ((uniformize _).symm (uniformize _ (torusPoint _ x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact uniformize_mk z _

theorem aut_matrix (hs : (-1 : (ZMod N)ˣ) ∈ Δ) {z : ℍ} (e : Aut Δ z) :
    ∃ g : stabilizer ΓΔ z,
      ∀ x, e.equiv (point z x) = point z (modularLatticeScale g.val.val z * x) := by
  obtain ⟨g,hg,he⟩ := e.matrix hs
  exact ⟨⟨g,hg⟩,he⟩

omit [NeZero N] in
theorem branch_generator (hg : ¬ ℓ ∣ N) (z : ℍ) (a : ΓΔ) :
    (branchEquiv Δ hg z (a : Branch N ℓ Δ)).val =
      ℤ ∙ point z (modularLatticeScale a.val⁻¹ z * (1 / (ℓ : ℂ))) := by
  change Submodule.map (uniformize z).toLinearMap (ℤ ∙ generator ℓ z a.val⁻¹) = _
  rw [Submodule.map_span, Set.image_singleton]
  exact congrArg (fun y : EC z => ℤ ∙ y)
    (uniformize_mk z (modularLatticeScale a.val⁻¹ z * (1 / (ℓ : ℂ))))

private theorem scale_mul (z : ℍ) (a b : SL(2, ℤ)) :
    modularLatticeScale (a*b) z =
      modularLatticeScale b z * modularLatticeScale a (b • z) := by
  conv => rhs; arg 2; unfold modularLatticeScale
  rw [mul_add, ← mul_assoc, mul_comm (modularLatticeScale b z) (a 1 0 : ℂ),
    mul_assoc, modularLatticeScale_mul]
  have hm (j : Fin 2) : (a*b) 1 j = a 1 0 * b 0 j + a 1 1 * b 1 j := by
    change ((a : Matrix (Fin 2) (Fin 2) ℤ) * (b : Matrix (Fin 2) (Fin 2) ℤ)) 1 j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [modularLatticeScale, hm, Int.cast_add, Int.cast_mul]
  ring

theorem orbit_transport (hg : ¬ ℓ ∣ N) {z : ℍ} (g : stabilizer ΓΔ z) (e : Aut Δ z)
    (he : ∀ x, e.equiv (point z x) = point z (modularLatticeScale g.val.val z * x))
    (c : Branch N ℓ Δ) :
    mapLines e.equiv ℓ (branchEquiv Δ hg z c) = branchEquiv Δ hg z (g⁻¹ • c) := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    apply Subtype.ext
    change Submodule.map e.equiv.toLinearMap (branchEquiv Δ hg z (a : Branch N ℓ Δ)).val =
      (branchEquiv Δ hg z ((g.val⁻¹ * a : ΓΔ) : Branch N ℓ Δ)).val
    rw [branch_generator, branch_generator, Submodule.map_span, Set.image_singleton,
      Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, scale_mul, show g.val.val • z = z
        from g.property, mul_assoc]
    exact congrArg (fun y : EC z => ℤ ∙ y) (he _)

/-- The first fibre consists of orbits of kernels under actual marked elliptic
curve automorphisms. -/
theorem firstPoint_iff (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ)
    (B C : Cyclic ℓ z) :
    firstPoint Δ hg z B = firstPoint Δ hg z C ↔
      ∃ e : Aut Δ z, mapLines e.equiv ℓ C = B := by
  obtain ⟨b, rfl⟩ := (branchEquiv Δ hg z).surjective B
  obtain ⟨c, rfl⟩ := (branchEquiv Δ hg z).surjective C
  rw [firstPoint, firstPoint, Equiv.symm_apply_apply, Equiv.symm_apply_apply, branch_eq_iff,
    mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨e, he⟩ := aut_of_stabilizer z g⁻¹
    exact ⟨e, by simpa only [inv_inv] using orbit_transport hg g⁻¹ e he c⟩
  · rintro ⟨e, he⟩
    obtain ⟨g, h⟩ := aut_matrix hs e
    rw [orbit_transport hg g e h] at he
    exact ⟨g⁻¹, (branchEquiv Δ hg z).injective he⟩

theorem orbit_multiplicity (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ)
    (C : Cyclic ℓ z) :
    localMultiplicity (firstProjection N ℓ Δ) (firstPoint Δ hg z C) =
      Nat.card {B : Cyclic ℓ z // ∃ e : Aut Δ z, mapLines e.equiv ℓ C = B} := by
  rw [(firstPoint_weight hg hs z C).2]
  exact Nat.card_congr (Equiv.subtypeEquivProp
    (funext fun B => propext (firstPoint_iff hg hs z B C)))

/-- A scalar acting trivially on every point is determined by its action on the
complex uniformization. -/
theorem scalar_unique (z : ℍ) (a b : ℂ)
    (h : ∀ x : ℂ, point z (a*x) = point z (b*x)) : a = b := by
  by_contra hab
  let x := (1 / (2 : ℂ)) / (a-b)
  have he : pointMap z ((a-b)*x) = 0 := by
    rw [sub_mul, map_sub, sub_eq_zero]
    exact h x
  rw [show (a-b)*x = 1 / (2 : ℂ) from mul_div_cancel₀ _ (sub_ne_zero.mpr hab)] at he
  have hh := point_order z 2
  norm_num only [Nat.cast_ofNat] at hh
  rw [show point z (1 / (2 : ℂ)) = 0 from he, addOrderOf_zero] at hh
  omega

theorem aut_card (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) :
    Nat.card (Aut Δ z) = Nat.card (stabilizer ΓΔ z) := by
  choose f hf using aut_of_stabilizer (Δ := Δ) z
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro a b hab
    have hu := scalar_unique z _ _ (fun x => (hf a x).symm.trans (hab ▸ hf b x))
    have ht := modularLatticeScale_mul a.val.val z
    have hs' := modularLatticeScale_mul b.val.val z
    rw [show a.val.val • z = z from a.property, hu] at ht
    rw [show b.val.val • z = z from b.property] at hs'
    obtain ⟨hc,hd⟩ := affine_unique z hu
    obtain ⟨ha,hb⟩ := affine_unique z (ht.symm.trans hs')
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> assumption
  · intro e
    obtain ⟨g,hg⟩ := aut_matrix hs e
    refine ⟨g, ?_⟩
    have he : (f g).equiv = e.equiv := by
      ext t
      obtain ⟨x, rfl⟩ := point_surj z t
      exact (hf g x).trans (hg x).symm
    exact (show ∀ e f : MarkedIso Δ z z, e.equiv = f.equiv → e = f by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl) _ _ he

/-- The factor 2 is the ineffective centre {±1}. -/
theorem aut_card_projective (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) :
    Nat.card (Aut Δ z) = 2 * Nat.card (stabilizer G z) := by
  rw [aut_card hs]
  have ht := TauCeti.card_stabilizer_eq_card_ker_mul_card_stabilizer
    (sl2zToPSL2R.subgroupMap ΓΔ) (MonoidHom.subgroupMap_surjective _ _) z
    (fun g => UpperHalfPlane.sl2zToPSL2R_smul g z)
  rwa [Subgroup.ker_subgroupMap, sl2zToPSL2R_ker, (card_center_subgroupOf_eq_two_iff _).mpr
    ((neg_one_mem_gammaDelta_iff N Δ).mpr hs)] at ht

end Paper60.Weighted
