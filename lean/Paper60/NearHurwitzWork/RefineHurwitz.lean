import Paper60.NearHurwitzWork.Level28
import Paper60.NearHurwitzWork.Level54
import Paper60.NearHurwitzWork.Row39Orbit
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.Transfer

/-! # The Hurwitz alternatives for Table 1, rows 6 and 27

An index-seven subgroup gives a quotient of order dividing `7!`. In the two candidate orders,
the quotient order divides `252` and is a multiple of `7`. Sylow theory and Burnside transfer
rule out perfect groups of these orders. The `(2,3,7)` signature, on the other hand, forces the
full automorphism group to be perfect: a prime-degree cyclic quotient would give a Galois cover
of a genus-zero field with at most one branch place.
-/

namespace Paper60.NearHurwitzWork

open Subgroup

private theorem not_perfect_of_dvd_252 {A : Type*} [Group A] [Finite A]
    (hdiv : Nat.card A ∣ 252) (h7 : 7 ∣ Nat.card A) : ¬ Group.IsPerfect A := by
  intro hPerfect
  let : Group.IsPerfect A := hPerfect
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 A := Classical.choice inferInstance
  have hP7 : 7 ∣ Nat.card P := P.dvd_card_of_dvd_card h7
  have hPdiv : Nat.card P ∣ 252 := P.toSubgroup.card_subgroup_dvd_card.trans hdiv
  have hP : Nat.card P = 7 := by
    obtain ⟨e, he⟩ := IsPGroup.iff_card.mp P.isPGroup
    have he0 : e ≠ 0 := by
      intro h; rw [h, pow_zero] at he; rw [he] at hP7; norm_num at hP7
    have he2 : ¬ 2 ≤ e := by
      intro h
      have hd : 7 ^ 2 ∣ 252 := (pow_dvd_pow 7 h).trans (he ▸ hPdiv)
      norm_num at hd
    have he1 : e = 1 := by omega
    simpa [he1] using he
  have hCyclic : IsCyclic P := isCyclic_of_prime_card hP
  have hPindex : P.index ∣ 36 := by
    rw [← P.toSubgroup.index_mul_card, hP] at hdiv
    exact (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 7)) (by simpa using hdiv)
  have hCount : Nat.card (Sylow 7 A) = 1 ∨ Nat.card (Sylow 7 A) = 36 := by
    have hcheck : ∀ t : Fin 37, t.val ∣ 36 → t.val % 7 = 1 → t.val = 1 ∨ t.val = 36 := by
      decide +kernel
    have hd := P.card_dvd_index.trans hPindex
    exact hcheck ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (card_sylow_modEq_one 7 A)
  have hCenter : normalizer (P : Set A) ≤ centralizer (P : Set A) := by
    rcases hCount with hCount | hCount
    · let : Subsingleton (Sylow 7 A) := (Nat.card_eq_one_iff_unique.mp hCount).1
      let : (P : Subgroup A).Normal := P.normal_of_subsingleton
      let := (IsCyclic.mulAutMulEquiv P).toMonoidHom.commGroupOfInjective
        (IsCyclic.mulAutMulEquiv P).injective
      let : Group.IsPerfect (normalizer (P : Set A)) := by
        change Group.IsPerfect (normalizer ((P : Subgroup A) : Set A))
        rw [normalizer_eq_top (P : Subgroup A)]
        infer_instance
      have h := Group.Abelianization.commutator_le_ker P.toSubgroup.normalizerMonoidHom
      rw [Group.IsPerfect.commutator_eq_top, Subgroup.normalizerMonoidHom_ker] at h
      intro a ha
      exact h (show (⟨a, ha⟩ : normalizer (P : Set A)) ∈ ⊤ from Subgroup.mem_top _)
    · have hNorm : (normalizer (P : Set A)).index = 36 :=
        P.card_eq_index_normalizer.symm.trans hCount
      have hSize := (normalizer (P : Set A)).index_mul_card
      rw [hNorm] at hSize
      have hLe : Nat.card (normalizer (P : Set A)) ≤ 7 := by
        have := Nat.le_of_dvd (by decide : 0 < 252) hdiv
        omega
      have hEq : normalizer (P : Set A) = P := by
        symm
        apply eq_of_le_of_card_ge le_normalizer
        change Nat.card (normalizer (P : Set A)) ≤ Nat.card P
        rw [hP]
        exact hLe
      rw [hEq]
      have : IsMulCommutative (P : Subgroup A) := hCyclic.isMulCommutative
      exact le_centralizer (P : Subgroup A)
  let f := MonoidHom.transferSylow P hCenter
  have h := Group.Abelianization.commutator_le_ker f
  rw [Group.IsPerfect.commutator_eq_top, top_le_iff] at h
  have hc := (MonoidHom.ker_transferSylow_isComplement' P hCenter).index_eq_card
  change P.index = Nat.card f.ker at hc
  rw [h, card_top, ← P.toSubgroup.index_mul_card, hP] at hc
  exact Nat.ne_of_gt (show P.index < P.index * 7 by have := P.toSubgroup.index_pos; omega) hc.symm

/-- A finite group of order `252` or `756` with an index-seven subgroup is not perfect. -/
theorem not_perfect_of_index_seven {A : Type*} [Group A] [Finite A] (G : Subgroup A)
    (hG : G.index = 7) (hA : Nat.card A = 252 ∨ Nat.card A = 756) : ¬ Group.IsPerfect A := by
  intro hPerfect
  let : Group.IsPerfect A := hPerfect
  apply not_perfect_of_dvd_252 (A := A ⧸ G.normalCore) ?_ ?_ inferInstance
  · have hf := G.index_normalCore_dvd_factorial_index
    rw [hG] at hf
    have hd := G.normalCore.index_dvd_card
    rw [← G.normalCore.index_eq_card]
    rcases hA with hA | hA
    · exact hA ▸ hd
    · rw [hA] at hd
      exact Nat.dvd_gcd hf hd
  · rw [← G.normalCore.index_eq_card, ← hG]
    exact index_dvd_of_le G.normalCore_le

end Paper60.NearHurwitzWork

#print axioms Paper60.NearHurwitzWork.not_perfect_of_index_seven

namespace Paper60.NearHurwitzWork

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold ContDiff

section PrimeCover

variable {E L : Type*} [Field E] [Field L] [Algebra ℂ E] [Algebra ℂ L] [Algebra E L]
  [IsScalarTower ℂ E L] [FiniteDimensional E L] [IsGalois E L]

/-- A Galois cover of a genus-zero function field cannot have only one possible branch place. -/
private theorem false_of_one_branch (hE : IsFunctionField ℂ E) (hL : IsFunctionField ℂ L)
    (hgenus : genus ℂ E = 0) (hdegree : 1 < Module.finrank E L)
    (s : Finset (Place ℂ E)) (hs : s.card ≤ 1)
    (hbranch : ∀ P : Place ℂ L, 1 < Place.ramificationIdx E P → P.restrict ℂ E ∈ s) : False := by
  have hd := Divisor.degree_tameDifferent_eq_finrank_mul_sum hE hL s hbranch
  have hRH := (two_mul_genus_sub_two_eq_iff_forall_isTame hE hL
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ E)
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ L)).mpr
    (fun P ↦ Place.isTame_of_charZero ℂ E P)
  rw [geometricDegree_eq_finrank, hgenus] at hRH
  have hsum : ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn L : ℚ)) * P.degree < 1 := by
    by_cases h0 : s = ∅
    · simp [h0]
    · have h1 : s.card = 1 := le_antisymm hs (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0))
      obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ) hE hL P
      rw [Finset.sum_singleton, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE,
        Place.ramificationIdxIn_eq_ramificationIdx hQ]
      have hp : (0 : ℚ) < Place.ramificationIdx E Q := by
        exact_mod_cast Place.ramificationIdx_pos E Q
      have := one_div_pos.mpr hp
      simpa only [Nat.cast_one, mul_one, sub_lt_self_iff] using this
  have hcast := congrArg (fun n : ℤ ↦ (n : ℚ)) hRH
  push_cast at hcast
  rw [hd] at hcast
  have hdegQ : (2 : ℚ) ≤ Module.finrank E L := by exact_mod_cast hdegree
  have hmul := mul_lt_mul_of_pos_left hsum (show (0 : ℚ) < Module.finrank E L by linarith)
  have hgenusQ : (0 : ℚ) ≤ genus ℂ L := by positivity
  linarith

end PrimeCover

section HurwitzCover

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup A)

set_option maxHeartbeats 800000 in
/-- A group whose quotient cover has signature `(0;2,3,7)` is perfect. -/
private theorem perfect_of_hurwitz_signature (hgenus : genus ℂ E = 0)
    (s : Finset (Place ℂ E))
    (hs : (s.val.map fun Q ↦ Q.ramificationIdxIn FX) = {2, 3, 7})
    (hmem : ∀ P : Place ℂ FX, 1 < Place.ramificationIdx E P → P.restrict ℂ E ∈ s) :
    Group.IsPerfect A := by
  classical
  by_contra hn
  have hAb : Nontrivial (Group.Abelianization A) := by
    apply not_subsingleton_iff_nontrivial.mp
    exact fun h ↦ hn (Group.subsingleton_abelianization_iff_isPerfect.mp h)
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup (Group.Abelianization A))).resolve_left
    bot_ne_top
  let N := M.comap (Group.Abelianization.of : A →* Group.Abelianization A)
  have hprime : N.index.Prime := by
    have hSimple : IsSimpleGroup (Group.Abelianization A ⧸ M) :=
      Group.isSimpleGroup_of_isCoatom hM
    dsimp only [N]
    rw [M.index_comap_of_surjective (Group.Abelianization.surjective_of A), M.index_eq_card]
    exact CommGroup.is_simple_iff_prime_card.mp hSimple
  have : N.Normal := by dsimp only [N]; infer_instance
  let L := IntermediateField.fixedField N
  have : IsGaloisGroup N L FX := IsGaloisGroup.fixedField N
  have hEL : E ≤ L := IntermediateField.fixedField_le le_top
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower ℂ E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E L FX := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional E L := FiniteDimensional.left E L FX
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
  have hdegree : Module.finrank E L = N.index := by
    rw [N.index_eq_card, ← IsGaloisGroup.card_eq_finrank (A ⧸ N) E L]
  have hE := PlaceStab.fixedField_isFunctionField (X := X) (⊤ : Subgroup A)
  have hL : IsFunctionField ℂ L := PlaceStab.fixedField_isFunctionField (X := X) N
  let t := s.filter (fun Q ↦ Q.ramificationIdxIn FX = N.index)
  have ht : t.card ≤ 1 := by
    rw [Finset.card_def]
    change (s.val.filter (fun Q ↦ Q.ramificationIdxIn FX = N.index)).card ≤ 1
    have hf : (s.val.filter (fun Q ↦ Q.ramificationIdxIn FX = N.index)) =
        s.val.filter (fun Q ↦ N.index = Q.ramificationIdxIn FX) := by
      congr 1
      funext Q
      exact propext eq_comm
    rw [hf, ← Multiset.count_map, hs]
    by_cases h2 : N.index = 2 <;> by_cases h3 : N.index = 3 <;> by_cases h7 : N.index = 7 <;>
      simp_all
  apply false_of_one_branch hE hL hgenus (hdegree ▸ hprime.one_lt) t ht
  intro Q hQ
  have hQdvd : Place.ramificationIdx E Q ∣ N.index := by
    have h := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := E) Q
    rw [hdegree] at h
    refine ⟨{P : Place ℂ L | P.restrict ℂ E = Q.restrict ℂ E}.ncard * Place.relativeDegree ℂ E Q, ?_⟩
    rw [← h]
    ring
  have hQeq := (hprime.eq_one_or_self_of_dvd _ hQdvd).resolve_left (by omega)
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ)
    hL (MeromorphicFunction.isFunctionField (X := X)) Q
  change P.restrict ℂ L = Q at hP
  have hP' : P.restrict ℂ E = Q.restrict ℂ E := by
    rw [← hP, Place.restrict_restrict (k₁ := ℂ) (F₁ := L)]
  have hdvd : N.index ∣ Place.ramificationIdx E P := by
    rw [Place.ramificationIdx_restrict_mul (k₁ := ℂ) (F₁ := L), hP, hQeq]
    exact dvd_mul_left _ _
  have hPg : 1 < Place.ramificationIdx E P :=
    lt_of_lt_of_le hprime.one_lt (Nat.le_of_dvd (Place.ramificationIdx_pos E P) hdvd)
  have hPs := hmem P hPg
  have hIndex : (P.restrict ℂ E).ramificationIdxIn FX = Place.ramificationIdx E P :=
    Place.ramificationIdxIn_eq_ramificationIdx (P' := P) rfl
  have hVal : (P.restrict ℂ E).ramificationIdxIn FX ∈ ({2, 3, 7} : Multiset ℕ) := by
    rw [← hs]
    exact Multiset.mem_map.mpr ⟨_, Finset.mem_val.mpr hPs, rfl⟩
  have hPprime : (Place.ramificationIdx E P).Prime := by
    rw [hIndex] at hVal
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hVal
    rcases hVal with h | h | h <;> rw [h] <;> decide
  have hPeq := ((hPprime.eq_one_or_self_of_dvd _ hdvd).resolve_left hprime.ne_one).symm
  exact Finset.mem_filter.mpr ⟨hP' ▸ hPs, by rw [← hP', hIndex, hPeq]⟩


/-- Attainment of the Hurwitz bound forces perfectness of the full automorphism group. -/
theorem perfect_of_hurwitz_bound {K : ℕ} (hK : 0 < K)
    (hcard : Nat.card A = 42 * K) (hgenus : 2 * (genus ℂ FX : ℚ) - 2 = K) :
    Group.IsPerfect A := by
  classical
  obtain ⟨_, s, hs, hmem, -⟩ := exists_branch_finset (X := X) (⊤ : Subgroup A)
  have hE := PlaceStab.fixedField_isFunctionField (X := X) (⊤ : Subgroup A)
  have hF := MeromorphicFunction.isFunctionField (X := X)
  have hRH := (two_mul_genus_sub_two_eq_iff_forall_isTame hE hF
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ E)
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ FX)).mpr
    (fun P ↦ Place.isTame_of_charZero ℂ E P)
  rw [geometricDegree_eq_finrank] at hRH
  have hd := Divisor.degree_tameDifferent_eq_finrank_mul_sum hE hF s hmem
  let e := s.val.map (fun Q ↦ Q.ramificationIdxIn FX)
  have hsum : (e.map (fun n : ℕ ↦ 1 - 1 / (n : ℚ))).sum =
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn FX : ℚ)) * P.degree := by
    rw [Finset.sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun P _ ↦ ?_)
    rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]
    simp
  have hsize : Module.finrank E FX = 42 * K := by
    rw [← IsGaloisGroup.card_eq_finrank (⊤ : Subgroup A) E FX,
      Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
  have hcast := congrArg (fun n : ℤ ↦ (n : ℚ)) hRH
  push_cast at hcast
  rw [hd, ← hsum, hsize, hgenus] at hcast
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hK
  have hdeficit : 2 * (genus ℂ E : ℚ) - 2 +
      (e.map (fun n : ℕ ↦ 1 - 1 / (n : ℚ))).sum = 1 / 42 := by
    apply (mul_left_inj' (show ((42 * K : ℕ) : ℚ) ≠ 0 by positivity)).mp
    have heq : ((42 * K : ℕ) : ℚ) * (1 / 42) = K := by push_cast; ring
    rw [mul_comm (1 / 42 : ℚ), heq]
    linarith
  have h1 : 1 ∉ e := by
    intro h
    obtain ⟨Q, hQ, hVal⟩ := Multiset.mem_map.mp h
    have := (hs Q (Finset.mem_val.mp hQ)).1
    omega
  by_contra hn
  have hne : ¬ (genus ℂ E = 0 ∧ e = {2, 3, 7}) := by
    rintro ⟨h0, he⟩
    exact hn (perfect_of_hurwitz_signature h0 s he hmem)
  have h24 := one_div_twenty_four_le_orbifold_deficit_of_ne (K := ℚ)
    (g := genus ℂ E) (c := 0) h1
    (by simp only [Nat.cast_zero, add_zero, hdeficit]; norm_num)
    (fun ⟨h0, _, he⟩ ↦ hne ⟨h0, he⟩)
  simp only [Nat.cast_zero, add_zero, hdeficit] at h24
  norm_num at h24


/-- The order `252` or `756` cannot attain the Hurwitz bound with an index-seven subgroup. -/
theorem no_hurwitz_bound_of_index_seven {K : ℕ} (hK : 0 < K)
    (hgenus : 2 * (genus ℂ FX : ℚ) - 2 = K) (hcard : Nat.card A = 42 * K)
    (horder : Nat.card A = 252 ∨ Nat.card A = 756)
    (G : Subgroup (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)) (hG : G.index = 7) : False := by
  let e := PlaceStab.autField (X := X)
  exact not_perfect_of_index_seven (G.map e.toMonoidHom)
    ((G.index_map_equiv e).trans hG) horder (perfect_of_hurwitz_bound hK hcard hgenus)

end HurwitzCover

end Paper60.NearHurwitzWork

namespace Paper60.NearHurwitzWork

/-- The analytic curve in Table 1, row 6 cannot have `252` automorphisms. -/
theorem L28.card_aut_ne_252 : Nat.card (Analytic.Aut H) ≠ 252 := by
  intro hcard
  let G := Analytic.modularAutSubgroup H
  have hGcard : Nat.card G = 36 := modular_card
  have hindex := G.index_mul_card
  rw [hGcard, hcard] at hindex
  have hfield : Nat.card (K28 ≃ₐ[ℂ] K28) = 252 := card_aut_eq_card_fieldAut.symm.trans hcard
  exact no_hurwitz_bound_of_index_seven (X := X28) (by decide : 0 < 6) two_genus_sub_two
    hfield (Or.inl hfield) G (by omega)

/-- The analytic curve in Table 1, row 27 cannot have `756` automorphisms. -/
theorem L54.card_aut_ne_756 : Nat.card (Analytic.Aut H) ≠ 756 := by
  intro hcard
  let G := Analytic.modularAutSubgroup H
  have hGcard : Nat.card G = 108 := modular_card
  have hindex := G.index_mul_card
  rw [hGcard, hcard] at hindex
  have hfield : Nat.card (K54 ≃ₐ[ℂ] K54) = 756 := card_aut_eq_card_fieldAut.symm.trans hcard
  exact no_hurwitz_bound_of_index_seven (X := X54) (by decide : 0 < 18) two_genus_sub_two
    hfield (Or.inr hfield) G (by omega)

/-- Table 1, row 6 has full complex automorphism order in `{36, 72, 108, 144}`. -/
theorem table1_row6_genus_card_aut_refined :
    let r := NormalizerLean.Table1.entries (6 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 4 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} = 36 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({36, 72, 108, 144} : Finset ℕ) := by
  intro r
  refine ⟨L28.genus_H, L28.modular_card, ?_⟩
  change Nat.card (Analytic.Aut L28.H) ∈ ({36, 72, 108, 144} : Finset ℕ)
  have h := L28.card_aut_mem
  simpa only [Finset.mem_insert, Finset.mem_singleton, L28.card_aut_ne_252, or_false] using h

/-- Table 1, row 27 has full complex automorphism order in `{108, 216, 324, 432}`. -/
theorem table1_row27_genus_card_aut_refined :
    let r := NormalizerLean.Table1.entries (27 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 10 ∧
      Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} = 108 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ∈
        ({108, 216, 324, 432} : Finset ℕ) := by
  intro r
  refine ⟨L54.genus_H, L54.modular_card, ?_⟩
  change Nat.card (Analytic.Aut L54.H) ∈ ({108, 216, 324, 432} : Finset ℕ)
  have h := L54.card_aut_mem
  simpa only [Finset.mem_insert, Finset.mem_singleton, L54.card_aut_ne_756, or_false] using h

end Paper60.NearHurwitzWork

#print axioms Paper60.NearHurwitzWork.perfect_of_hurwitz_bound
#print axioms Paper60.NearHurwitzWork.table1_row6_genus_card_aut_refined
#print axioms Paper60.NearHurwitzWork.table1_row27_genus_card_aut_refined
