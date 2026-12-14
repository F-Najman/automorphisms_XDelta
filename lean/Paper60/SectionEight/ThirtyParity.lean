import Paper60.NearHurwitzWork.Row39Orbit
import Paper60.NearHurwitzWork.GapChecks
import Mathlib.GroupTheory.IndexNormal

/-! # Parity obstruction for the signatures (2,5,5) and (2,3,9)

An index-two subgroup would give a quadratic cover of a genus-zero
curve ramified above at most one place. Apply the obstruction to the
sign of the action on the cosets of the modular subgroup.
-/

namespace Paper60.SectionEight.ThirtyParity

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Paper60.NearHurwitzWork
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup A)

set_option maxHeartbeats 800000 in
/-- A normal prime-index subgroup needs at least two branch values
whose ramification index is divisible by that prime. -/
theorem no_prime_quotient {p : ℕ} (hp : p.Prime) (hgenus : genus ℂ E = 0)
    (s : Finset (Place ℂ E))
    (hs : (s.val.map (fun Q ↦ Q.ramificationIdxIn FX) |>.filter (fun n => p ∣ n)).card ≤ 1)
    (hmem : ∀ P : Place ℂ FX, 1 < Place.ramificationIdx E P → P.restrict ℂ E ∈ s)
    (N : Subgroup A) [N.Normal] (hn : N.index = p) : False := by
  classical
  let L := IntermediateField.fixedField N
  have : IsGaloisGroup N L FX := IsGaloisGroup.fixedField N
  have hEL : E ≤ L := IntermediateField.fixedField_le le_top
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower ℂ E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E L FX := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional E L := FiniteDimensional.left E L FX
  have : Module.Free E L := Module.Free.of_divisionRing E L
  have hdegree : Module.finrank E L = p := by
    apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := L) (M := FX))
    rw [Module.finrank_mul_finrank, ← IsGaloisGroup.card_eq_finrank (⊤ : Subgroup A) E FX,
      ← IsGaloisGroup.card_eq_finrank N L FX, Subgroup.card_top, ← hn, N.index_mul_card]
  have : IsGaloisGroup A E FX := by
    let e := (Subgroup.topEquiv (G := A)).symm.trans (PlaceStab.galEquiv (⊤ : Subgroup A)).symm
    apply IsGaloisGroup.of_mulEquiv_algEquiv e
    intro a x
    have he := PlaceStab.coe_galEquiv (⊤ : Subgroup A) (e a)
    have he' : (e a).restrictScalars ℂ = a := by
      rw [← he]
      change (((PlaceStab.galEquiv (⊤ : Subgroup A))
        ((PlaceStab.galEquiv (⊤ : Subgroup A)).symm (Subgroup.topEquiv.symm a)) :
          (⊤ : Subgroup A)) : A) = a
      rw [MulEquiv.apply_symm_apply]
      rfl
    exact congrArg (fun σ : A ↦ σ x) he'
  let : MulSemiringAction A L := IsGaloisGroup.mulSemiringActionOfNormal A L FX N
  have : SMulDistribClass A L FX := IsGaloisGroup.smulDistribClass_smulOfNormal A L FX N
  let : MulSemiringAction (A ⧸ N) L := IsGaloisGroup.mulSemiringActionQuotient A L FX N
  have : IsScalarTower A (A ⧸ N) L :=
    IsGaloisGroup.isScalarTower_mulSemiringActionQuotient A L FX N
  have : SMulCommClass (A ⧸ N) E L := IsGaloisGroup.smulCommClassQuotient A E L FX N
  have : IsGaloisGroup (A ⧸ N) E L := IsGaloisGroup.quotient A E L FX N
  have hGalois : IsGalois E L := IsGaloisGroup.isGalois (A ⧸ N) E L
  have hE := fixedField_isFunctionField (X := X) (⊤ : Subgroup A)
  have hL : IsFunctionField ℂ L := fixedField_isFunctionField (X := X) N
  let t := s.filter (fun Q ↦ p ∣ Q.ramificationIdxIn FX)
  have ht : t.card ≤ 1 := by
    rw [Multiset.filter_map, Multiset.card_map] at hs
    exact hs
  have hbranch : ∀ Q : Place ℂ L, 1 < Place.ramificationIdx E Q → Q.restrict ℂ E ∈ t := by
    intro Q hQ
    have hQdvd : Place.ramificationIdx E Q ∣ p := by
      have h := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := E) Q
      rw [hdegree] at h
      refine ⟨{P : Place ℂ L | P.restrict ℂ E = Q.restrict ℂ E}.ncard * Place.relativeDegree ℂ E Q, ?_⟩
      rw [← h]
      ring
    have hQeq := (hp.eq_one_or_self_of_dvd _ hQdvd).resolve_left (by omega)
    obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ)
      hL (MeromorphicFunction.isFunctionField (X := X)) Q
    change P.restrict ℂ L = Q at hP
    have hP' : P.restrict ℂ E = Q.restrict ℂ E := by
      rw [← hP, Place.restrict_restrict (k₁ := ℂ) (F₁ := L)]
    have hdvd : p ∣ Place.ramificationIdx E P := by
      rw [Place.ramificationIdx_restrict_mul (k₁ := ℂ) (F₁ := L), hP, hQeq]
      exact dvd_mul_left _ _
    have hPg : 1 < Place.ramificationIdx E P :=
      lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Place.ramificationIdx_pos E P) hdvd)
    have hPs := hmem P hPg
    have hIndex : (P.restrict ℂ E).ramificationIdxIn FX = Place.ramificationIdx E P :=
      Place.ramificationIdxIn_eq_ramificationIdx (P' := P) rfl
    exact Finset.mem_filter.mpr ⟨hP' ▸ hPs, by rw [← hP', hIndex]; exact hdvd⟩
  have hRH := (two_mul_genus_sub_two_eq_iff_forall_isTame hE hL
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ E)
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ L)).mpr
    (fun P ↦ Place.isTame_of_charZero ℂ E P)
  rw [geometricDegree_eq_finrank, hgenus] at hRH
  have hc := congrArg (fun n : ℤ ↦ (n : ℚ)) hRH
  push_cast at hc
  rw [Divisor.degree_tameDifferent_eq_finrank_mul_sum hE hL t hbranch, hdegree] at hc
  have hsum : ∑ P ∈ t, (1 - 1 / (P.ramificationIdxIn L : ℚ)) * P.degree < 1 := by
    by_cases h0 : t = ∅
    · simp [h0]
    obtain ⟨P, hp⟩ := Finset.card_eq_one.mp
      (le_antisymm ht (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)))
    obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ) hE hL P
    rw [hp, Finset.sum_singleton, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE,
      Place.ramificationIdxIn_eq_ramificationIdx hQ]
    have hpos : (0 : ℚ) < Place.ramificationIdx E Q := by exact_mod_cast Place.ramificationIdx_pos E Q
    simpa only [Nat.cast_one, mul_one, sub_lt_self_iff] using one_div_pos.mpr hpos
  have hpos : (0 : ℚ) ≤ genus ℂ L := by positivity
  have hmul := mul_lt_mul_of_pos_left hsum (show (0 : ℚ) < p by exact_mod_cast hp.pos)
  have hdeg : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  norm_num at hc hmul
  linarith only [hc, hpos, hmul, hdeg]

private theorem parity {n : ℕ} (hg : genus ℂ FX = 9) (hc : Nat.card A = n)
    (hn : 2 ∣ n) (hbig : 96 < n)
    (D : List ℕ) (hD : ∀ x, 2 ≤ x → x ∣ n → x ∈ D)
    (ht : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, n / a + n / b + n / c + 16 = n →
      (({a,b,c} : Multiset ℕ).filter (fun i => 2 ∣ i)).card ≤ 1)
    (N : Subgroup A) : N.index ≠ 2 := by
  obtain ⟨s, hs, hmem, hr⟩ := exists_branch_finset_genus (X := X) (⊤ : Subgroup A)
  rw [Subgroup.card_top, hc] at hs hr
  rw [show 2 * (genus ℂ FX : ℚ) - 2 = 16 by rw [hg]; norm_num] at hr
  let e := s.val.map (fun Q ↦ Q.ramificationIdxIn FX)
  have he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ n := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
    exact hs Q (Finset.mem_val.mp hQ)
  obtain ⟨h0,a,b,c,heq,hsum⟩ := three_of_branch (K := 16) he hn (by decide) hbig hr
  intro hi
  have := Subgroup.normal_of_index_eq_two hi
  refine no_prime_quotient Nat.prime_two h0 s ?_ hmem N hi
  have hd (x) (hx : x ∈ e) := hD x (he x hx).1 (he x hx).2
  rw [show s.val.map _ = _ from heq]
  exact ht a (hd _ (by rw [heq]; simp)) b (hd _ (by rw [heq]; simp))
    c (hd _ (by rw [heq]; simp)) hsum

set_option maxHeartbeats 1500000 in
theorem no_index_two (hg : genus ℂ FX = 9) (hc : Nat.card B = 160 ∨ Nat.card B = 288)
    (N : Subgroup A) : N.index ≠ 2 := by
  rw [Nat.card_congr (autField (X := X)).toEquiv] at hc
  rcases hc with h | h
  · exact parity hg h (by decide) (by decide) [2, 4, 5, 8, 10, 16, 20, 32, 40, 80, 160]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel) N
  · exact parity hg h (by decide) (by decide) [2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 72, 96, 144, 288]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel) N


theorem sign_trivial (hg : genus ℂ FX = 9) (hc : Nat.card B = 160 ∨ Nat.card B = 288)
    (f : B →* ℤˣ) (u : B) : f u = 1 := by
  by_contra hn
  let e := autField (X := X)
  let g := f.comp e.symm.toMonoidHom
  have hsurj : Function.Surjective g := by
    intro a
    rcases Int.units_eq_one_or a with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨e u, by simpa [g] using (Int.units_eq_one_or (f u)).resolve_left hn⟩
  apply no_index_two hg hc g.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

end Paper60.SectionEight.ThirtyParity
