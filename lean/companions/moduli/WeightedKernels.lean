import WeightedBranches
import WeightedTorsion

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

open private modularLatticeScale modularLatticeScale_mul from CheckPaper60DiamondNormalization

/-- The generator on the original torus induced by the diagonal isogeny at γz. -/
def generator (ℓ : ℕ) (z : ℍ) (γ : SL(2, ℤ)) : normalizedTorus z :=
  modularTorusEquiv γ z (normalizedMark ℓ (γ • z))

theorem generator_eq (ℓ : ℕ) (z : ℍ) (γ : SL(2, ℤ)) :
    generator ℓ z γ = latticePoint ℓ z (γ 1 0) (γ 1 1) := by
  change Submodule.Quotient.mk (modularLatticeScale γ z * (1 / (ℓ : ℂ))) =
    Submodule.Quotient.mk (modularLatticeScale γ z / (ℓ : ℂ))
  rw [mul_one_div]

theorem generator_order (ℓ : ℕ) [NeZero ℓ] (z : ℍ) (γ : SL(2, ℤ)) :
    addOrderOf (generator ℓ z γ) = ℓ :=
  ((modularTorusEquiv γ z).toAddEquiv.addOrderOf_eq _).trans (normalizedMark_addOrderOf ℓ _)

theorem generator_mul (ℓ : ℕ) (z : ℍ) (a b : SL(2, ℤ)) :
    generator ℓ z (a * b) = modularTorusEquiv b z (generator ℓ (b • z) a) := by
  have he : modularLatticeScale (a*b) z =
      modularLatticeScale b z * modularLatticeScale a (b • z) := by
    conv => rhs; arg 2; unfold modularLatticeScale
    rw [mul_add, ← mul_assoc, mul_comm (modularLatticeScale b z) (a 1 0 : ℂ),
      mul_assoc, modularLatticeScale_mul]
    have hm (j : Fin 2) : (a*b) 1 j = a 1 0 * b 0 j + a 1 1 * b 1 j := by
      change ((a : Matrix (Fin 2) (Fin 2) ℤ) * (b : Matrix (Fin 2) (Fin 2) ℤ)) 1 j = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [modularLatticeScale, hm,
      Int.cast_add, Int.cast_mul]
    ring
  change Submodule.Quotient.mk (modularLatticeScale (a*b) z * (1 / (ℓ : ℂ))) =
    Submodule.Quotient.mk (modularLatticeScale b z *
      (modularLatticeScale a (b • z) * (1 / (ℓ : ℂ))))
  rw [he, mul_assoc]

/-- A multiple of the horizontal generator has vanishing first coordinate modulo ℓ. -/
theorem generator_horizontal (ℓ : ℕ) [NeZero ℓ] (z : ℍ) (a : SL(2, ℤ)) :
    generator ℓ z a ∈ ℤ ∙ normalizedMark ℓ z ↔ a ∈ Gamma0 ℓ := by
  constructor
  · intro hm
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hm
    rw [generator_eq, normalizedMark, ← map_zsmul, zsmul_eq_mul] at hk
    have hh := (Submodule.Quotient.eq (PeriodPair.ofTau z).lattice).mp hk.symm
    rw [PeriodPair.ofTau_lattice, Submodule.span_insert, Submodule.mem_sup] at hh
    obtain ⟨x, hx, y, hy, h⟩ := hh
    obtain ⟨i, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨j, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change i • (z : ℂ) + j • (1 : ℂ) =
      ((a 1 0 : ℂ) * z + (a 1 1 : ℂ)) / ℓ - k * (1 / (ℓ : ℂ)) at h
    have hp : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one_div, ← sub_div, eq_div_iff hp] at h
    have hh := congrArg Complex.im h
    simp [Complex.mul_im] at hh
    have he : (a 1 0 : ℝ) = ℓ * (i : ℝ) := by
      apply mul_right_cancel₀ z.im_pos.ne'
      linear_combination -hh
    exact mem_Gamma0_iff_dvd.mpr ⟨i, by exact_mod_cast he⟩
  · intro ha
    exact Submodule.mem_span_singleton.mpr ⟨a 1 1, (modularTorusMap_mark ℓ ha z).symm⟩

theorem generator_mem (ℓ : ℕ) [NeZero ℓ] (z : ℍ) (a b : SL(2, ℤ)) :
    generator ℓ z a ∈ ℤ ∙ generator ℓ z b ↔ a * b⁻¹ ∈ Gamma0 ℓ := by
  rw [← generator_horizontal ℓ (b • z), Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  let e := modularTorusEquiv b z
  have he : e (generator ℓ (b • z) (a * b⁻¹)) = generator ℓ z a := by
    rw [show e = modularTorusEquiv b z from rfl, ← generator_mul, inv_mul_cancel_right]
  exact exists_congr fun k => by
    rw [← e.injective.eq_iff (a := k • normalizedMark ℓ (b • z)), map_zsmul, he]
    rfl

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

omit [NeZero N] in
theorem generator_span_eq (z : ℍ) (a b : SL(2, ℤ)) :
    ℤ ∙ generator ℓ z a = ℤ ∙ generator ℓ z b ↔ a * b⁻¹ ∈ Gamma0 ℓ := by
  rw [← generator_mem]
  constructor
  · intro h
    rw [← h]
    exact Submodule.mem_span_singleton_self _
  · intro h
    let C : Lines ℓ (normalizedTorus z) := ⟨ℤ ∙ generator ℓ z b, by
      rw [card_span, generator_order]⟩
    refine line_generated C h ?_
    intro h0
    have he := generator_order ℓ z a
    rw [h0, addOrderOf_zero] at he
    exact (Fact.out : ℓ.Prime).one_lt.ne he

/-- Each coset specifies an actual subgroup of order ℓ in the source torus. -/
def kernelLine (z : ℍ) (c : Branch N ℓ Δ) : Lines ℓ (normalizedTorus z) :=
  Quotient.liftOn' c (fun g : ΓΔ => ⟨ℤ ∙ generator ℓ z (g.val⁻¹), by
    rw [card_span, generator_order]⟩) (by
      intro a b hab
      apply Subtype.ext
      apply (generator_span_eq z _ _).mpr
      rw [inv_inv]
      have ht := QuotientGroup.leftRel_apply.mp hab
      exact ht.2)

omit [NeZero N] in
theorem kernelLine_mk (z : ℍ) (g : ΓΔ) :
    (kernelLine z (g : Branch N ℓ Δ)).val = ℤ ∙ generator ℓ z g.val⁻¹ := rfl

omit [NeZero N] in
theorem kernelLine_injective (z : ℍ) :
    Function.Injective (kernelLine (ℓ := ℓ) (N := N) (Δ := Δ) z) := by
  intro c d h
  induction c using QuotientGroup.induction_on with
  | H a =>
    induction d using QuotientGroup.induction_on with
    | H b =>
      have he := congrArg Subtype.val h
      rw [kernelLine_mk, kernelLine_mk, generator_span_eq, inv_inv] at he
      exact QuotientGroup.eq.mpr ⟨(a⁻¹*b).property, he⟩

omit [NeZero N] in
/-- The branches are indexed by all order-ℓ subgroups, with no choice of generator. -/
def kernelEquiv (Δ : Subgroup (ZMod N)ˣ) (hg : ¬ ℓ ∣ N) (z : ℍ) :
    Branch N ℓ Δ ≃ Lines ℓ (normalizedTorus z) := by
  obtain ⟨hf, hb⟩ := lines_bound (ℓ := ℓ) z
  let f := kernelLine (ℓ := ℓ) (Δ := Δ) z
  have hi : Function.Injective f := kernelLine_injective z
  have hcard := card_branch (Δ := Δ) hg Fact.out
  refine Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi, ?_⟩)
  exact le_antisymm (Nat.card_le_card_of_injective f hi) (hcard.symm ▸ hb)

end Paper60.Weighted
