import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound
import TauCeti.Algebra.Order.Field.OrbifoldDeficit
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.Galois.IsGaloisGroup

/-! # The gap in the Hurwitz bound

Let `F / k` be a function field of genus `g ≥ 2` over a constant field of characteristic zero, and
let `G` be a finite group of automorphisms.  Riemann–Hurwitz for `F / F^G` gives
`2g - 2 = |G| (2γ - 2 + ∑_P (1 - 1/e_P))` with all `e_P ≥ 2`.  A positive deficit
`2γ - 2 + ∑ (1 - 1/e_P)` is either `1/42` (signature `(0; 2, 3, 7)`) or at least `1/24`
(Tau Ceti, `TauCeti.one_div_twenty_four_le_orbifold_deficit_of_ne`).  Hence

`|G| = 84 (g - 1)` or `|G| ≤ 48 (g - 1)`.

This is the proof of `TauCeti.natCard_le_eighty_four_mul_genus_sub_one`, with the `1/42` bound
replaced by the `1/42`–`1/24` gap.  It excludes, for example, a group of order `240` in genus `4`
(`48 · 3 = 144 < 240 < 252 = 84 · 3`). -/

namespace Paper60.HurwitzGap

open TauCeti

/-- **Numerical half**: if `n · (2γ - 2 + ∑ (1 - 1/eᵢ)) = 2g - 2` with `g ≥ 2` and no `eᵢ = 1`,
then `n = 84 (g - 1)` or `n ≤ 48 (g - 1)`. -/
theorem eq_or_le_of_key {n g γ : ℕ} {e : Multiset ℕ} (he : 1 ∉ e) (hg : 2 ≤ g)
    (hkey : (n : ℚ) * (2 * (γ : ℚ) - 2 + (e.map fun m : ℕ ↦ 1 - 1 / (m : ℚ)).sum) =
      2 * (g : ℚ) - 2) :
    n = 84 * (g - 1) ∨ n ≤ 48 * (g - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inr (Nat.zero_le _)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hgQ : (2 : ℚ) ≤ g := by exact_mod_cast hg
  have hDpos : 0 < 2 * (γ : ℚ) - 2 + (e.map fun m : ℕ ↦ 1 - 1 / (m : ℚ)).sum := by
    by_contra hcon
    have hle := mul_nonpos_of_nonneg_of_nonpos hnQ.le (not_lt.mp hcon)
    rw [hkey] at hle
    linarith
  have hg1 : ((g - 1 : ℕ) : ℚ) = (g : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  by_cases h7 : γ = 0 ∧ e = {2, 3, 7}
  · left
    obtain ⟨rfl, rfl⟩ := h7
    have hD : (2 * ((0 : ℕ) : ℚ) - 2 +
        (({2, 3, 7} : Multiset ℕ).map fun m : ℕ ↦ 1 - 1 / (m : ℚ)).sum) = 1 / 42 := by
      simp; norm_num
    rw [hD] at hkey
    have : (n : ℚ) = ((84 * (g - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, hg1]; push_cast; linarith
    exact_mod_cast this
  · right
    have h24 := one_div_twenty_four_le_orbifold_deficit_of_ne (K := ℚ) (g := γ) (c := 0) he
      (by simpa using hDpos) (fun ⟨h1, _, h3⟩ ↦ h7 ⟨h1, h3⟩)
    simp only [Nat.cast_zero, add_zero] at h24
    have hmul := mul_le_mul_of_nonneg_left h24 hnQ.le
    rw [hkey] at hmul
    have hnat : (n : ℚ) ≤ ((48 * (g - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, hg1]; push_cast; linarith
    exact_mod_cast hnat

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- **The Hurwitz gap for a finite tame group**: `|G| = 84 (g - 1)` or `|G| ≤ 48 (g - 1)`. -/
theorem natCard_eq_or_le_of_tame (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (G : Subgroup (F ≃ₐ[k] F)) [Finite G]
    (hgenus : 2 ≤ genus k F)
    (htame : ∀ P : Place k F, Place.IsTame k (IntermediateField.fixedField G) P) :
    Nat.card G = 84 * (genus k F - 1) ∨ Nat.card G ≤ 48 * (genus k F - 1) := by
  classical
  set E := IntermediateField.fixedField G
  have hcard : Module.finrank ↥E F = Nat.card G := (IsGaloisGroup.card_eq_finrank G E F).symm
  have hFE : IsFunctionField k ↥E := hF.fixedField G
  have hexE : IsIntegrallyClosedIn k ↥E := E.val.isIntegrallyClosedIn E.val.injective hex
  have hfinite := Place.finite_setOf_one_lt_ramificationIdxIn hF hFE
  let s : Finset (Place k ↥E) := hfinite.toFinset
  have hhur : 2 * (genus k F : ℤ) - 2 =
      Module.finrank ↥E F * (2 * (genus k ↥E : ℤ) - 2) +
        Divisor.degree (Divisor.tameDifferent k F hFE) := by
    have := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE hF hexE hex).mpr htame
    rwa [geometricDegree_eq_finrank] at this
  have hbranch : (Divisor.degree (Divisor.tameDifferent k F hFE) : ℚ) =
      Module.finrank ↥E F * ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn F : ℚ)) * P.degree := by
    refine Divisor.degree_tameDifferent_eq_finrank_mul_sum hFE hF s fun P' hP' ↦ ?_
    refine hfinite.mem_toFinset.mpr ?_
    rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
  set e : Multiset ℕ := s.val.bind fun P ↦ Multiset.replicate P.degree (P.ramificationIdxIn F)
    with he
  have hsum : (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum =
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn F : ℚ)) * P.degree := by
    rw [he, Multiset.map_bind, Multiset.sum_bind, Finset.sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun P _ ↦ ?_)
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, mul_comm]
  have hone : 1 ∉ e := by
    intro h1
    rw [he, Multiset.mem_bind] at h1
    obtain ⟨P, hP, hm⟩ := h1
    have h1P := Multiset.eq_of_mem_replicate hm
    have hP' : 1 < P.ramificationIdxIn F := hfinite.mem_toFinset.mp (Finset.mem_val.mp hP)
    omega
  have hkey : (Nat.card G : ℚ) *
      (2 * (genus k ↥E : ℚ) - 2 + (e.map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) =
        2 * (genus k F : ℚ) - 2 := by
    have hcastQ := congrArg (fun n : ℤ ↦ (n : ℚ)) hhur
    push_cast at hcastQ
    rw [hbranch] at hcastQ
    rw [hsum, ← hcard]
    linarith [hcastQ]
  exact eq_or_le_of_key hone hgenus hkey

/-- **The Hurwitz gap for the whole automorphism group in characteristic zero**: if
`Aut(F / k)` is finite and `g ≥ 2`, then `#Aut = 84 (g - 1)` or `#Aut ≤ 48 (g - 1)`. -/
theorem card_algEquiv_eq_or_le_of_charZero [CharZero k] [Finite (F ≃ₐ[k] F)]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hgenus : 2 ≤ genus k F) :
    Nat.card (F ≃ₐ[k] F) = 84 * (genus k F - 1) ∨
      Nat.card (F ≃ₐ[k] F) ≤ 48 * (genus k F - 1) := by
  have h := natCard_eq_or_le_of_tame hF hex ⊤ hgenus fun P ↦
    Place.isTame_of_charZero k ↥(IntermediateField.fixedField (⊤ : Subgroup (F ≃ₐ[k] F))) P
  rwa [Nat.card_congr Subgroup.topEquiv.toEquiv] at h

end Paper60.HurwitzGap

#print axioms Paper60.HurwitzGap.card_algEquiv_eq_or_le_of_charZero
