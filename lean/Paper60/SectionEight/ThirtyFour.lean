import Paper60.NearHurwitzWork.Row39Orbit
import Paper60.NearHurwitzWork.GapChecks
import Mathlib.GroupTheory.IndexNormal

/-! # Each of the signatures (2,3,8) and (2,4,5) forbids a quotient of order four

The ramification indices in a Galois quotient of degree four divide
the gcd of the original indices with four. This gives insufficient
ramification for a degree-four cover of the projective line.
-/

namespace Paper60.SectionEight.ThirtyFour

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

set_option maxHeartbeats 1300000 in
private theorem no_four (hgenus : genus ℂ E = 0)
    (s : Finset (Place ℂ E))
    (hs : ((s.val.map (fun Q ↦ Q.ramificationIdxIn FX)).map
      (fun i => 1 - 1 / (Nat.gcd i 4 : ℚ))).sum < 3 / 2)
    (hmem : ∀ P : Place ℂ FX, 1 < Place.ramificationIdx E P → P.restrict ℂ E ∈ s)
    (N : Subgroup A) [N.Normal] (hn : N.index = 4) : False := by
  classical
  let L := IntermediateField.fixedField N
  have : IsGaloisGroup N L FX := IsGaloisGroup.fixedField N
  have hEL : E ≤ L := IntermediateField.fixedField_le le_top
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower ℂ E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E L FX := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional E L := FiniteDimensional.left E L FX
  have : Module.Free E L := Module.Free.of_divisionRing E L
  have hdegree : Module.finrank E L = 4 := by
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
  have hdiv (Q : Place ℂ L) :
      Place.ramificationIdx E Q ∣ Nat.gcd ((Q.restrict ℂ E).ramificationIdxIn FX) 4 := by
    apply Nat.dvd_gcd
    · obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ)
        hL (MeromorphicFunction.isFunctionField (X := X)) Q
      change P.restrict ℂ L = Q at hP
      have hP' : P.restrict ℂ E = Q.restrict ℂ E := by
        rw [← hP, Place.restrict_restrict (k₁ := ℂ) (F₁ := L)]
      rw [Place.ramificationIdxIn_eq_ramificationIdx hP',
        Place.ramificationIdx_restrict_mul (k₁ := ℂ) (F₁ := L) P, hP]
      exact dvd_mul_left _ _
    have h := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := E) Q
    rw [hdegree] at h
    refine ⟨{P : Place ℂ L | P.restrict ℂ E = Q.restrict ℂ E}.ncard * Place.relativeDegree ℂ E Q, ?_⟩
    rw [← h]
    ring
  have hbranch : ∀ Q : Place ℂ L, 1 < Place.ramificationIdx E Q → Q.restrict ℂ E ∈ s := by
    intro Q hQ
    obtain ⟨P,hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ)
      hE (MeromorphicFunction.isFunctionField (X := X)) (Q.restrict ℂ E)
    rw [← hP]
    apply hmem
    exact hQ.trans_le (Nat.le_of_dvd (Place.ramificationIdx_pos E P)
      (by rw [← Place.ramificationIdxIn_eq_ramificationIdx hP]
          exact (hdiv Q).trans (Nat.gcd_dvd_left _ _)))
  have hRH := (two_mul_genus_sub_two_eq_iff_forall_isTame hE hL
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ E)
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ L)).mpr
    (fun P ↦ Place.isTame_of_charZero ℂ E P)
  rw [geometricDegree_eq_finrank, hgenus] at hRH
  have hc := congrArg (fun n : ℤ ↦ (n : ℚ)) hRH
  push_cast at hc
  rw [Divisor.degree_tameDifferent_eq_finrank_mul_sum hE hL s hbranch, hdegree] at hc
  have hsum : ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn L : ℚ)) * P.degree < 3 / 2 := by
    apply lt_of_le_of_lt _ hs
    rw [Multiset.map_map]
    change _ ≤ ∑ P ∈ s, (1 - 1 / (Nat.gcd (P.ramificationIdxIn FX) 4 : ℚ))
    apply Finset.sum_le_sum
    intro P _
    rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE, Nat.cast_one, mul_one]
    obtain ⟨Q,hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ) hE hL P
    rw [Place.ramificationIdxIn_eq_ramificationIdx hQ]
    apply sub_le_sub_left
    apply one_div_le_one_div_of_le
    · exact_mod_cast Place.ramificationIdx_pos E Q
    · have h := hdiv Q
      change Q.restrict ℂ E = P at hQ
      rw [hQ] at h
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide)) h
  have hpos : (0 : ℚ) ≤ genus ℂ L := by positivity
  norm_num at hc hsum
  linarith only [hc, hsum, hpos]

set_option maxHeartbeats 2000000 in
private theorem no_index_four_of_signature (hg : genus ℂ FX = 9)
    {n : ℕ} (hc : Nat.card B = n) (hn : 2 ∣ n) (hlarge : 6 * 16 < n)
    (D : List ℕ) (hD : ∀ x, 2 ≤ x → x ∣ n → x ∈ D)
    (sig : Multiset ℕ)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      n / a + n / b + n / c + 16 = n → ({a,b,c} : Multiset ℕ) = sig)
    (hsmall : (sig.map (fun i => 1 - 1 / (Nat.gcd i 4 : ℚ))).sum < 3 / 2)
    (N : Subgroup A) [N.Normal] : N.index ≠ 4 := by
  intro hi
  rw [Nat.card_congr (autField (X := X)).toEquiv] at hc
  obtain ⟨s, hs, hmem, hr⟩ := exists_branch_finset_genus (X := X) (⊤ : Subgroup A)
  rw [Subgroup.card_top, hc] at hs hr
  rw [show 2 * (genus ℂ FX : ℚ) - 2 = 16 by rw [hg]; norm_num] at hr
  let e := s.val.map (fun Q ↦ Q.ramificationIdxIn FX)
  have he : ∀ x ∈ e, 2 ≤ x ∧ x ∣ n := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
    exact hs Q (Finset.mem_val.mp hQ)
  obtain ⟨h0,a,b,c,heq,hsum⟩ := three_of_branch (K := 16) he hn (by decide) hlarge hr
  have hd (x) (hx : x ∈ e) := hD x (he x hx).1 (he x hx).2
  have hsig := htri a (hd _ (by rw [heq]; simp)) b (hd _ (by rw [heq]; simp))
    c (hd _ (by rw [heq]; simp)) hsum
  refine no_four h0 s ?_ hmem N hi
  rw [show s.val.map _ = _ from heq, hsig]
  exact hsmall

set_option maxHeartbeats 2000000 in
theorem no_index_four (hg : genus ℂ FX = 9) (hc : Nat.card B = 384)
    (N : Subgroup A) [N.Normal] : N.index ≠ 4 :=
  no_index_four_of_signature hg hc (by decide) (by decide)
    [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384]
    (mem_of_bounded (by decide) (by decide +kernel)) {2,3,8}
    (by decide +kernel) (by norm_num) N

set_option maxHeartbeats 2000000 in
theorem no_index_four_320 (hg : genus ℂ FX = 9) (hc : Nat.card B = 320)
    (N : Subgroup A) [N.Normal] : N.index ≠ 4 :=
  no_index_four_of_signature hg hc (by decide) (by decide)
    [2,4,5,8,10,16,20,32,40,64,80,160,320]
    (mem_of_bounded (by decide) (by decide +kernel)) {2,4,5}
    (by decide +kernel) (by norm_num) N

/-- Two independent sign characters would give the forbidden quotient. -/
theorem dependent (hg : genus ℂ FX = 9) (hc : Nat.card B = 384)
    (f g : B →* ℤˣ) (a b : B) (ha : f a = -1) (ha' : g a = 1)
    (hb : f b = -1) (hb' : g b = -1) : False := by
  let e := autField (X := X)
  let φ := (f.prod g).comp e.symm.toMonoidHom
  have hs : Function.Surjective φ := by
    rintro ⟨x,y⟩
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨e (a * b), by simp [φ, map_mul, ha, ha', hb, hb']⟩
    · exact ⟨e a, by simp [φ, ha, ha']⟩
    · exact ⟨e b, by simp [φ, hb, hb']⟩
  apply no_index_four hg hc φ.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

end Paper60.SectionEight.ThirtyFour
