import Theorems.Thm_AlgebraicCurve_RegularProlongation_sum_genusFF_le_of_sum_finrank_eq_of_isAlgClosed
import Theorems.Thm_AlgebraicCurve_RegularProlongation_sum_finrank_adjoin_residue_le
import Theorems.Thm_AlgebraicCurve_degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
import Theorems.Thm_AlgebraicCurve_exists_poleDivisor_of_transcendental
import Theorems.Thm_AlgebraicCurve_Place_min_ord_le_ord_add
import Theorems.Thm_AlgebraicCurve_finiteDimensional_adjoin_of_transcendental

/-! Uniqueness of a positive-genus good-reduction valuation. We use the genus
inequality for two prolongations. A common parameter with full total residue
degree is constructed by adding one parameter from each prolongation. -/

set_option autoImplicit false

namespace Paper60.Specialization

open AlgebraicCurve IsLocalRing IntermediateField

variable {L : Type} [Field L] [IsAlgClosed L] {A : ValuationSubring L}
  {F : Type} [Field F] [Algebra L F]
  {Fbar : Type} [Field Fbar] [Algebra (ResidueField A) Fbar]

local notation "k" => ResidueField A

private theorem constant_of_algebraic {K E : Type} [Field K] [IsAlgClosed K] [Field E]
    [Algebra K E] {z : E} (h : IsAlgebraic K z) : ∃ c : K, algebraMap K E c = z := by
  let : Algebra.IsAlgebraic K K⟮z⟯ := isAlgebraic_adjoin_simple h.isIntegral
  have hb : K⟮z⟯ = (⊥ : IntermediateField K E) := eq_bot_of_isAlgClosed_of_isAlgebraic _
  exact mem_bot.mp (hb ▸ mem_adjoin_simple_self K z : z ∈ (⊥ : IntermediateField K E))

private theorem transcendental_of_residue (R : RegularProlongation A F Fbar)
    {x : F} (hx : x ∈ R.integers) (ht : Transcendental k (R.residue ⟨x, hx⟩)) :
    Transcendental L x := by
  intro h
  obtain ⟨c, rfl⟩ := constant_of_algebraic h
  have hc := (R.algebraMap_mem_iff c).mp hx
  apply ht
  rw [R.residue_algebraMap ⟨c, hc⟩]
  exact isAlgebraic_algebraMap _

private theorem pole_degree_add_le (hF : ∃ z : F, Transcendental L z ∧ FiniteDimensional L⟮z⟯ F)
    {x y : F} (hx : Transcendental L x) (hy : Transcendental L y)
    (hxy : Transcendental L (x + y)) :
    Module.finrank L⟮x + y⟯ F ≤ Module.finrank L⟮x⟯ F + Module.finrank L⟮y⟯ F := by
  obtain ⟨z, _, hz⟩ := hF
  let := finiteDimensional_adjoin_of_transcendental z hx
  let := finiteDimensional_adjoin_of_transcendental z hy
  let := finiteDimensional_adjoin_of_transcendental z hxy
  obtain ⟨D, hD⟩ := exists_poleDivisor_of_transcendental x hx
  obtain ⟨E, hE⟩ := exists_poleDivisor_of_transcendental y hy
  obtain ⟨T, hT⟩ := exists_poleDivisor_of_transcendental (x+y) hxy
  have h : 0 ≤ Divisor.degree (D + E - T) := by
    change 0 ≤ (D + E - T).sum (fun v n => n * (v.deg : ℤ))
    apply Finset.sum_nonneg
    intro v _
    apply mul_nonneg _ (Int.natCast_nonneg _)
    rw [Finsupp.sub_apply, Finsupp.add_apply, hD, hE, hT]
    have := v.min_ord_le_ord_add hx.ne_zero hy.ne_zero hxy.ne_zero
    omega
  rw [map_sub, map_add, degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental x hx D hD,
    degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental y hy E hE,
    degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental (x+y) hxy T hT] at h
  omega

/-- Distinct full-genus prolongations would make the degree inequality strict
for any parameter transcendental on both special fibres. -/
private theorem two_degrees_lt (hF : ∃ x : F, Transcendental L x ∧ FiniteDimensional L⟮x⟯ F)
    (hg : 0 < genusFF L F) (hgood : genusFF k Fbar = genusFF L F)
    (R S : RegularProlongation A F Fbar) (hne : R.integers ≠ S.integers)
    (f : F) (hR : f ∈ R.integers) (hS : f ∈ S.integers)
    (hR' : Transcendental k (R.residue ⟨f, hR⟩))
    (hS' : Transcendental k (S.residue ⟨f, hS⟩)) :
    Module.finrank k⟮R.residue ⟨f, hR⟩⟯ Fbar + Module.finrank k⟮S.residue ⟨f, hS⟩⟯ Fbar <
      Module.finrank L⟮f⟯ F := by
  let U : Bool → RegularProlongation A F Fbar := fun b => cond b R S
  have hu : Function.Injective (fun i => (U i).integers) := by
    intro i j
    cases i <;> cases j <;> simp [U, hne, Ne.symm hne]
  have hf : ∀ i, f ∈ (U i).integers := by rintro (_|_) <;> [exact hS; exact hR]
  have ht : ∀ i, Transcendental k ((U i).residue ⟨f, hf i⟩) := by
    rintro (_|_) <;> [exact hS'; exact hR']
  have htr := transcendental_of_residue R hR hR'
  obtain ⟨z, _, hz⟩ := hF
  let hfd := finiteDimensional_adjoin_of_transcendental z htr
  have hd := (RegularProlongation.sum_finrank_adjoin_residue_le A (fun _ => Fbar) U hu f hf ht).2
  suffices hs : (∑ i, Module.finrank k⟮(U i).residue ⟨f, hf i⟩⟯ Fbar) < Module.finrank L⟮f⟯ F by
    rw [Fintype.sum_bool] at hs
    exact hs
  refine lt_of_le_of_ne hd fun heq => ?_
  have h := RegularProlongation.sum_genusFF_le_of_sum_finrank_eq_of_isAlgClosed A
    (fun _ => Fbar) U hu f hf htr hfd ht heq
  rw [Fintype.sum_bool, hgood] at h
  omega

private theorem adjoin_inv_eq {K E : Type} [Field K] [Field E] [Algebra K E] (x : E) :
    K⟮x⁻¹⟯ = K⟮x⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self K x))
  · apply adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self K x⁻¹)

/-- Inverting a full-degree parameter if necessary makes it integral at both
prolongations. Its residue at the other one must then be constant. -/
private theorem separate_parameter [IsAlgClosed k]
    (hF : ∃ x : F, Transcendental L x ∧ FiniteDimensional L⟮x⟯ F)
    (hg : 0 < genusFF L F) (hgood : genusFF k Fbar = genusFF L F)
    (R S : RegularProlongation A F Fbar) (hne : R.integers ≠ S.integers)
    (hR : ∃ x : R.integers, Transcendental k (R.residue x) ∧
      Module.finrank L⟮(x : F)⟯ F = Module.finrank k⟮R.residue x⟯ Fbar) :
    ∃ (x : F) (hx : x ∈ R.integers) (hx' : x ∈ S.integers),
      Transcendental k (R.residue ⟨x, hx⟩) ∧
      Module.finrank L⟮x⟯ F = Module.finrank k⟮R.residue ⟨x, hx⟩⟯ Fbar ∧
      ∃ c : k, algebraMap k Fbar c = S.residue ⟨x, hx'⟩ := by
  obtain ⟨x, ht, hd⟩ := hR
  have hex : ∃ y : R.integers, (y : F) ∈ S.integers ∧ Transcendental k (R.residue y) ∧
      Module.finrank L⟮(y : F)⟯ F = Module.finrank k⟮R.residue y⟯ Fbar := by
    rcases S.integers.mem_or_inv_mem (x : F) with h | h
    · exact ⟨x, h, ht, hd⟩
    let u := R.isUnit_of_residue_ne_zero ht.ne_zero
    let y : R.integers := ↑u.unit⁻¹
    have hm : y * x = 1 := u.val_inv_mul
    have hy : (y : F) = (x : F)⁻¹ := eq_inv_of_mul_eq_one_left (congrArg Subtype.val hm)
    have hres : R.residue y = (R.residue x)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, hm, map_one])
    refine ⟨y, hy.symm ▸ h, ?_, ?_⟩
    · rw [hres]
      exact fun ha => ht (IsAlgebraic.inv_iff.mp ha)
    · rw [hy, hres, adjoin_inv_eq, adjoin_inv_eq]
      exact hd
  obtain ⟨y, hy, ht', hd'⟩ := hex
  refine ⟨y, y.2, hy, ht', hd', constant_of_algebraic ?_⟩
  by_contra htS
  have h := two_degrees_lt hF hg hgood R S hne y y.2 hy ht' htS
  rw [hd'] at h
  exact (not_lt_of_ge (Nat.le_add_right _ _)) h

omit [IsAlgClosed L] in
private theorem residue_add_constant (R : RegularProlongation A F Fbar)
    {x y : F} (hx : x ∈ R.integers) (hy : y ∈ R.integers)
    (ht : Transcendental k (R.residue ⟨x, hx⟩))
    {c : k} (hc : algebraMap k Fbar c = R.residue ⟨y, hy⟩) :
    Transcendental k (R.residue ⟨x+y, add_mem hx hy⟩) ∧
      k⟮R.residue ⟨x+y, add_mem hx hy⟩⟯ = k⟮R.residue ⟨x, hx⟩⟯ := by
  have he : R.residue ⟨x+y, add_mem hx hy⟩ = R.residue ⟨x, hx⟩ + algebraMap k Fbar c := by
    rw [hc, ← map_add]
    rfl
  rw [he, adjoin_simple_add_algebraMap]
  refine ⟨fun h => ht ?_, rfl⟩
  simpa only [add_sub_cancel_right] using h.sub (isAlgebraic_algebraMap c)

/-- Two prolongations of full genus with full-degree parameters coincide
when the generic genus is positive. -/
theorem integers_eq [IsAlgClosed k]
    (hF : ∃ x : F, Transcendental L x ∧ FiniteDimensional L⟮x⟯ F)
    (hg : 0 < genusFF L F) (hgood : genusFF k Fbar = genusFF L F)
    (R S : RegularProlongation A F Fbar)
    (hR : ∃ x : R.integers, Transcendental k (R.residue x) ∧
      Module.finrank L⟮(x : F)⟯ F = Module.finrank k⟮R.residue x⟯ Fbar)
    (hS : ∃ x : S.integers, Transcendental k (S.residue x) ∧
      Module.finrank L⟮(x : F)⟯ F = Module.finrank k⟮S.residue x⟯ Fbar) :
    R.integers = S.integers := by
  by_contra hne
  obtain ⟨x, hx, hx', tx, dx, cx, ex⟩ := separate_parameter hF hg hgood R S hne hR
  obtain ⟨y, hy, hy', ty, dy, cy, ey⟩ := separate_parameter hF hg hgood S R (Ne.symm hne) hS
  obtain ⟨tr, dr⟩ := residue_add_constant R hx hy' tx ey
  have hs : Transcendental k (S.residue ⟨x + y, add_mem hx' hy⟩) ∧
      k⟮S.residue ⟨x+y, add_mem hx' hy⟩⟯ = k⟮S.residue ⟨y, hy⟩⟯ := by
    simpa only [add_comm y x] using residue_add_constant S hy hx' ty ex
  have hlt := two_degrees_lt hF hg hgood R S hne (x+y) (add_mem hx hy') (add_mem hx' hy) tr hs.1
  rw [dr, hs.2, ← dx, ← dy] at hlt
  exact (not_lt_of_ge (pole_degree_add_le hF (transcendental_of_residue R hx tx)
    (transcendental_of_residue S hy ty) (transcendental_of_residue R _ tr))) hlt

#print axioms integers_eq

end Paper60.Specialization
