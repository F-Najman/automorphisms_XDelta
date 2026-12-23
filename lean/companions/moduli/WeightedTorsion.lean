import CheckPaper60DiamondNormalization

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

/-- All order-ℓ subgroups of an additive group. The module structure records integer
multiplication only. -/
abbrev Lines (ℓ : ℕ) (E : Type) [AddCommGroup E] :=
  {C : Submodule ℤ E // Nat.card C = ℓ}

section Counting
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [AddCommGroup E]

theorem card_span (x : E) : Nat.card (ℤ ∙ x) = addOrderOf x := by
  have he : (ℤ ∙ x).toAddSubgroup = AddSubgroup.zmultiples x := by
    ext y
    exact Submodule.mem_span_singleton.trans AddSubgroup.mem_zmultiples_iff.symm
  change Nat.card (ℤ ∙ x).toAddSubgroup = _
  rw [he, Nat.card_zmultiples]

theorem line_finite (C : Lines ℓ E) : Finite C.val :=
  (Nat.card_pos_iff.mp (C.property.symm ▸ (Fact.out : ℓ.Prime).pos)).2

omit [Fact ℓ.Prime] in
theorem line_annihilate (C : Lines ℓ E) (x : C.val) : ℓ • (x : E) = 0 := by
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
  rw [C.property] at h
  exact congrArg (fun y : C.val => (y : E)) h

theorem line_generated (C : Lines ℓ E) {x : E} (hx : x ∈ C.val) (hne : x ≠ 0) :
    ℤ ∙ x = C.val := by
  have : Finite C.val.toAddSubgroup := line_finite C
  have ho : addOrderOf x = ℓ := addOrderOf_eq_prime (line_annihilate C ⟨x, hx⟩) hne
  apply Submodule.toAddSubgroup_injective
  apply AddSubgroup.eq_of_le_of_card_ge (show (ℤ ∙ x).toAddSubgroup ≤ C.val.toAddSubgroup from
    (show ℤ ∙ x ≤ C.val from Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  change Nat.card C.val ≤ Nat.card (ℤ ∙ x)
  rw [card_span, ho, C.property]

private theorem nonzero_card (A : Type) [Zero A] [Finite A] :
    Nat.card {a : A // a ≠ 0} = Nat.card A - 1 := by
  let := Fintype.ofFinite A
  simp only [Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

abbrev Torsion (ℓ : ℕ) (E : Type) [AddCommGroup E] := {x : E // ℓ • x = 0}

private def punctured (C : Lines ℓ E) := {x : C.val // x ≠ 0}

private theorem punctured_card (C : Lines ℓ E) : Nat.card (punctured C) = ℓ - 1 := by
  have := line_finite C
  rw [punctured, nonzero_card, C.property]

/-- Disjointness away from zero bounds the number of cyclic subgroups. -/
theorem count_lines [Finite (Torsion ℓ E)] (h : Nat.card (Torsion ℓ E) ≤ ℓ * ℓ) :
    Finite (Lines ℓ E) ∧ Nat.card (Lines ℓ E) ≤ ℓ + 1 := by
  have hp := (Fact.out : ℓ.Prime).one_lt
  let t : (Σ C : Lines ℓ E, punctured C) → Torsion ℓ E :=
    fun p => ⟨p.2.1.val, line_annihilate p.1 p.2.1⟩
  have ht : Function.Injective t := by
    rintro ⟨C,x⟩ ⟨D,y⟩ hxy
    have e : (x.val : E) = y.val := congrArg Subtype.val hxy
    have hx : (x.val : E) ≠ 0 := fun h0 => x.property (Subtype.ext h0)
    have he : C = D := Subtype.ext ((line_generated C x.val.property hx).symm.trans
      (line_generated D (e.symm ▸ y.val.property) hx))
    subst D
    exact congrArg (Sigma.mk C) (Subtype.ext (Subtype.ext e))
  have hs := Finite.of_injective t ht
  have hnon (C : Lines ℓ E) : Nonempty (punctured C) := by
    apply (Nat.card_pos_iff.mp _).1
    rw [punctured_card]; omega
  have hf : Finite (Lines ℓ E) := Finite.of_surjective
    (Sigma.fst : (Σ C : Lines ℓ E, punctured C) → Lines ℓ E)
    (fun C => ⟨⟨C, (hnon C).some⟩, rfl⟩)
  let := Fintype.ofFinite (Lines ℓ E)
  have hc : ∀ C : Lines ℓ E, Finite (punctured C) := fun C => by
    have := line_finite C
    unfold punctured
    infer_instance
  -- Zero is missed by the union. Retain the strict inequality also at ℓ = 2.
  have hm : ¬ Function.Surjective t := by
    intro he
    obtain ⟨⟨C, x⟩, hx⟩ := he ⟨0, smul_zero _⟩
    exact x.property (Subtype.ext (congrArg (fun u : Torsion ℓ E => (u.val : E)) hx))
  have hlt : Nat.card (Σ C : Lines ℓ E, punctured C) < ℓ * ℓ := by
    refine lt_of_lt_of_le (lt_of_le_of_ne (Nat.card_le_card_of_injective t ht) ?_) h
    exact fun he => hm ((Nat.bijective_iff_injective_and_card t).mpr ⟨ht, he⟩).2
  rw [Nat.card_sigma] at hlt
  simp only [punctured_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  refine ⟨hf, ?_⟩
  rw [Nat.card_eq_fintype_card]
  by_contra! hbad
  have he : (ℓ+2) * (ℓ-1) ≤ Fintype.card (Lines ℓ E) * (ℓ-1) :=
    Nat.mul_le_mul_right _ hbad
  have he' : (ℓ - 1) + 1 = ℓ := by omega
  nlinarith
end Counting

section Lattice
variable {ℓ : ℕ} [Fact ℓ.Prime]

def latticePoint (ℓ : ℕ) (z : ℍ) (a b : ℤ) : normalizedTorus z :=
  (PeriodPair.ofTau z).lattice.mkQ (((a : ℂ) * z + b) / ℓ)

theorem latticePoint_torsion (z : ℍ) (a b : ℤ) :
    ℓ • latticePoint ℓ z a b = 0 := by
  have hp : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  rw [latticePoint, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hp]
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero, PeriodPair.ofTau_lattice]
  have h := add_mem (Submodule.smul_mem (Submodule.span ℤ {(z : ℂ), 1}) a
    (Submodule.subset_span (by simp : (z : ℂ) ∈ ({(z : ℂ), 1} : Set ℂ))))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp : (1 : ℂ) ∈ ({(z : ℂ), 1} : Set ℂ))))
  simpa only [zsmul_eq_mul, mul_one] using h

theorem latticePoint_congr (z : ℍ) {a b c d : ℤ}
    (ha : (a : ZMod ℓ) = c) (hb : (b : ZMod ℓ) = d) :
    latticePoint ℓ z a b = latticePoint ℓ z c d := by
  obtain ⟨i, hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ ℓ).mp ha.symm
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ ℓ).mp hb.symm
  have hi' : (a : ℂ) - c = ℓ * (i : ℂ) := by exact_mod_cast hi
  have hj' : (b : ℂ) - d = ℓ * (j : ℂ) := by exact_mod_cast hj
  have hp : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  apply (Submodule.Quotient.eq _).mpr
  rw [PeriodPair.ofTau_lattice]
  convert add_mem (Submodule.smul_mem (Submodule.span ℤ {(z : ℂ), 1}) i
    (Submodule.subset_span (by simp : (z : ℂ) ∈ ({(z : ℂ), 1} : Set ℂ))))
      (Submodule.smul_mem _ j (Submodule.subset_span (by simp : (1 : ℂ) ∈ ({(z : ℂ), 1} : Set ℂ)))) using 1
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, ← sub_div, div_eq_iff hp]
  linear_combination (z : ℂ) * hi' + hj'

theorem lines_bound (z : ℍ) :
    Finite (Lines ℓ (normalizedTorus z)) ∧ Nat.card (Lines ℓ (normalizedTorus z)) ≤ ℓ + 1 := by
  let P : ZMod ℓ × ZMod ℓ → Torsion ℓ (normalizedTorus z) :=
    fun u => ⟨_, latticePoint_torsion z u.1.val u.2.val⟩
  have hs : Function.Surjective P := by
    rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (ℓ • x) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, PeriodPair.ofTau_lattice, Submodule.span_insert,
      Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, h⟩ := hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, nsmul_eq_mul] at h
    refine ⟨(a, b), Subtype.ext ?_⟩
    refine (latticePoint_congr z (c := a) (d := b) ?_ ?_).trans ?_
    · simp
    · simp
    · have hp : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
      change Submodule.Quotient.mk (((a : ℂ) * z + b) / ℓ) = Submodule.Quotient.mk x
      rw [h, mul_div_cancel_left₀ _ hp]
  have := Finite.of_surjective P hs
  apply count_lines
  simpa only [Nat.card_prod, Nat.card_zmod] using Nat.card_le_card_of_surjective P hs

end Lattice
end Paper60.Weighted
