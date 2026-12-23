import Paper60.NearHurwitzWork.Exclude

/-! # Points of a given ramification index form one orbit (triangle case)

Let `X` be a compact Riemann surface with function field `F = ℂ(X)`, finite automorphism group
`A = Aut(F/ℂ)` and `E = F^A`.

* `exists_branch_finset`: Riemann–Hurwitz for `F / F^G` as in `PlaceStab.exists_branch_data`, but
  keeping the finite set `s` of branch places of `F^G`: the branch multiset is the image of `s`
  under `Q ↦ e(Q)`, and every ramified place of `F` lies over a place of `s`.
* `restrict_eq_of_branch`: if the finite check of `Gap.three_of_branch` shows that at most one
  entry of the branch triple equals `m`, then two places of `F` of ramification index `m` lie over
  the same place of `E`.
* `exists_conj_pow_of_branch`: consequently (transitivity of the Galois group on a fibre,
  `Place.exists_smul_eq_of_restrict_eq`), if `t` of order `m` fixes a point `x` of ramification
  index `m`, and `y` fixes a point `p` of ramification index `m`, then `y` is conjugate in
  `Aut(X)` to a power of `t`: the stabilizer of `x` has order `m`, so it is `⟨t⟩`, and the
  stabilizer of `p` is its conjugate. -/

namespace Paper60.NearHurwitzWork

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- **Riemann–Hurwitz for `F → F^G`, keeping the set of branch places.** -/
theorem exists_branch_finset_genus
    (G : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)) [Finite G] :
    ∃ (s : Finset (Place ℂ (IntermediateField.fixedField G))),
      (∀ Q ∈ s, 2 ≤ Q.ramificationIdxIn (MeromorphicFunction X) ∧
        Q.ramificationIdxIn (MeromorphicFunction X) ∣ Nat.card G) ∧
      (∀ P : Place ℂ (MeromorphicFunction X),
        1 < Place.ramificationIdx (IntermediateField.fixedField G) P →
          P.restrict ℂ (IntermediateField.fixedField G) ∈ s) ∧
      (Nat.card G : ℚ) * (2 * (genus ℂ (IntermediateField.fixedField G) : ℚ) - 2 +
        ((s.val.map fun Q ↦ Q.ramificationIdxIn (MeromorphicFunction X)).map
          fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) =
        2 * (genus ℂ (MeromorphicFunction X) : ℚ) - 2 := by
  classical
  have hF := MeromorphicFunction.isFunctionField (X := X)
  have hex : IsIntegrallyClosedIn ℂ (MeromorphicFunction X) := isIntegrallyClosedIn_of_isAlgClosed
  have hcard : Module.finrank (IntermediateField.fixedField G) (MeromorphicFunction X) =
      Nat.card G :=
    (IsGaloisGroup.card_eq_finrank G (IntermediateField.fixedField G)
      (MeromorphicFunction X)).symm
  have hFE := PlaceStab.fixedField_isFunctionField G
  have hexE : IsIntegrallyClosedIn ℂ (IntermediateField.fixedField G) :=
    (IntermediateField.fixedField G).val.isIntegrallyClosedIn
      (IntermediateField.fixedField G).val.injective hex
  have htame : ∀ P : Place ℂ (MeromorphicFunction X),
      Place.IsTame ℂ (IntermediateField.fixedField G) P := fun P ↦
    Place.isTame_of_charZero ℂ (IntermediateField.fixedField G) P
  have hfinite := Place.finite_setOf_one_lt_ramificationIdxIn hF hFE
  let s : Finset (Place ℂ (IntermediateField.fixedField G)) := hfinite.toFinset
  have hhur : 2 * (genus ℂ (MeromorphicFunction X) : ℤ) - 2 =
      Module.finrank (IntermediateField.fixedField G) (MeromorphicFunction X) *
          (2 * (genus ℂ (IntermediateField.fixedField G) : ℤ) - 2) +
        Divisor.degree (Divisor.tameDifferent ℂ (MeromorphicFunction X) hFE) := by
    have := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE hF hexE hex).mpr htame
    rwa [geometricDegree_eq_finrank] at this
  have hbranch : (Divisor.degree (Divisor.tameDifferent ℂ (MeromorphicFunction X) hFE) : ℚ) =
      Module.finrank (IntermediateField.fixedField G) (MeromorphicFunction X) *
        ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn (MeromorphicFunction X) : ℚ)) * P.degree := by
    refine Divisor.degree_tameDifferent_eq_finrank_mul_sum hFE hF s fun P' hP' ↦ ?_
    refine hfinite.mem_toFinset.mpr ?_
    rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
  have hsum : ((s.val.map fun Q ↦ Q.ramificationIdxIn (MeromorphicFunction X)).map
      fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum =
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn (MeromorphicFunction X) : ℚ)) * P.degree := by
    rw [Multiset.map_map, Finset.sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun P _ ↦ ?_)
    rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE]
    simp
  have hGal : Nat.card (MeromorphicFunction X ≃ₐ[IntermediateField.fixedField G]
      MeromorphicFunction X) = Nat.card G := Nat.card_congr (PlaceStab.galEquiv G).toEquiv
  refine ⟨s, ?_, ?_, ?_⟩
  · intro P hPs
    have hP1 : 1 < P.ramificationIdxIn (MeromorphicFunction X) := by
      have := hfinite.mem_toFinset.mp hPs
      simpa using this
    obtain ⟨P', hP'⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ℂ) hFE hF P
    rw [Place.ramificationIdxIn_eq_ramificationIdx hP'] at hP1 ⊢
    refine ⟨hP1, ?_⟩
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx G P', ← hGal]
    exact Subgroup.card_subgroup_dvd_card _
  · intro P' hP'
    refine hfinite.mem_toFinset.mpr ?_
    rwa [Set.mem_ofPred_eq, Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl]
  · have hcastQ := congrArg (fun n : ℤ ↦ (n : ℚ)) hhur
    push_cast at hcastQ
    rw [hbranch] at hcastQ
    rw [hsum, ← hcard]
    linarith [hcastQ]

/-- **Riemann–Hurwitz for `F → F^G`, keeping the set of branch places.** -/
theorem exists_branch_finset
    (G : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)) [Finite G] :
    ∃ (γ : ℕ) (s : Finset (Place ℂ (IntermediateField.fixedField G))),
      (∀ Q ∈ s, 2 ≤ Q.ramificationIdxIn (MeromorphicFunction X) ∧
        Q.ramificationIdxIn (MeromorphicFunction X) ∣ Nat.card G) ∧
      (∀ P : Place ℂ (MeromorphicFunction X),
        1 < Place.ramificationIdx (IntermediateField.fixedField G) P →
          P.restrict ℂ (IntermediateField.fixedField G) ∈ s) ∧
      (Nat.card G : ℚ) * (2 * (γ : ℚ) - 2 +
        ((s.val.map fun Q ↦ Q.ramificationIdxIn (MeromorphicFunction X)).map
          fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum) =
        2 * (genus ℂ (MeromorphicFunction X) : ℚ) - 2 := by
  obtain ⟨s, hs⟩ := exists_branch_finset_genus G
  exact ⟨_, s, hs⟩

/-- **At most one branch point of index `m`**: two places of ramification index `m` lie over the
same place of the fixed field of the full automorphism group. -/
theorem restrict_eq_of_branch [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]
    {n K : ℕ} (D : List ℕ) (m : ℕ)
    (hD : ∀ x, 2 ≤ x → x ∣ n → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, n / a + n / b + n / c + K = n →
      ¬ (a = m ∧ b = m) ∧ ¬ (a = m ∧ c = m) ∧ ¬ (b = m ∧ c = m))
    (hn : 2 ∣ n) (hK0 : 0 < K) (hK : 6 * K < n)
    (hcard : Nat.card (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) = n)
    (hgenus : 2 * (genus ℂ (MeromorphicFunction X) : ℚ) - 2 = K)
    (hm : 1 < m)
    (P P' : Place ℂ (MeromorphicFunction X))
    (hP : Place.ramificationIdx (IntermediateField.fixedField
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) P = m)
    (hP' : Place.ramificationIdx (IntermediateField.fixedField
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) P' = m) :
    P.restrict ℂ (IntermediateField.fixedField
        (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) =
      P'.restrict ℂ (IntermediateField.fixedField
        (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) := by
  classical
  obtain ⟨γ, s, hs, hmem, hkey⟩ := exists_branch_finset (X := X) ⊤
  have hc : Nat.card (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)) = n := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
  rw [hc] at hs hkey
  rw [hgenus] at hkey
  set f : Place ℂ (IntermediateField.fixedField
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) → ℕ :=
    fun Q ↦ Q.ramificationIdxIn (MeromorphicFunction X) with hf
  have he : ∀ x ∈ s.val.map f, 2 ≤ x ∧ x ∣ n := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
    exact hs Q (Finset.mem_val.mp hQ)
  obtain ⟨-, a, b, c, habc, hsum⟩ := three_of_branch he hn hK0 hK hkey
  have ha := he a (by rw [habc]; simp)
  have hb := he b (by rw [habc]; simp)
  have hc' := he c (by rw [habc]; simp)
  have key := htri a (hD a ha.1 ha.2) b (hD b hb.1 hb.2) c (hD c hc'.1 hc'.2) hsum
  have hcount : (s.val.map f).count m ≤ 1 := by
    rw [habc]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    obtain ⟨k1, k2, k3⟩ := key
    split_ifs <;> simp_all
  by_contra hne
  have hPs := hmem P (by rw [hP]; exact hm)
  have hP's := hmem P' (by rw [hP']; exact hm)
  have hfP : f (P.restrict ℂ _) = m := by
    rw [hf]
    change (P.restrict ℂ _).ramificationIdxIn (MeromorphicFunction X) = m
    rw [Place.ramificationIdxIn_eq_ramificationIdx (P' := P) rfl, hP]
  have hfP' : f (P'.restrict ℂ _) = m := by
    rw [hf]
    change (P'.restrict ℂ _).ramificationIdxIn (MeromorphicFunction X) = m
    rw [Place.ramificationIdxIn_eq_ramificationIdx (P' := P') rfl, hP']
  have h2 : 1 < (s.val.map f).count m := by
    rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Finset.one_lt_card]
    exact ⟨_, Finset.mem_filter.mpr ⟨hPs, hfP.symm⟩, _, Finset.mem_filter.mpr ⟨hP's, hfP'.symm⟩,
      hne⟩
  omega

section Conj

variable [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

/-- `Aut(X) ≅ Gal(F / F^{Aut(F/ℂ)})`. -/
noncomputable def autGal : (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) ≃*
    (MeromorphicFunction X ≃ₐ[IntermediateField.fixedField
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))] MeromorphicFunction X) :=
  (PlaceStab.autField.trans Subgroup.topEquiv.symm).trans (PlaceStab.galEquiv ⊤).symm

theorem restrictScalars_autGal (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    (autGal u).restrictScalars ℂ = PlaceStab.autField u := by
  rw [← PlaceStab.coe_galEquiv]
  change (((PlaceStab.galEquiv ⊤) ((PlaceStab.galEquiv ⊤).symm
    (Subgroup.topEquiv.symm (PlaceStab.autField u))) :
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) :
        MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem autGal_mem_stabilizer_iff (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (z : X) :
    autGal u ∈ MulAction.stabilizer (MeromorphicFunction X ≃ₐ[IntermediateField.fixedField
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))] MeromorphicFunction X)
      (place z) ↔ u z = z := by
  rw [MulAction.mem_stabilizer_iff, Place.smul_eq_map, restrictScalars_autGal]
  exact PlaceStab.place_map_autField_eq_iff u z

end Conj

/-- If the branch data of `X → X/Aut` have at most one branch point of index `m`, then all points
of ramification index `m` form one `Aut`-orbit; so if `t` (of order `m`) fixes `x`, and `y` fixes
`p`, both points of ramification index `m`, then `y` is conjugate in `Aut(X)` to a power of `t`. -/
theorem exists_conj_pow_of_branch [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]
    {n K : ℕ} (D : List ℕ) (m : ℕ)
    (hD : ∀ x, 2 ≤ x → x ∣ n → x ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, n / a + n / b + n / c + K = n →
      ¬ (a = m ∧ b = m) ∧ ¬ (a = m ∧ c = m) ∧ ¬ (b = m ∧ c = m))
    (hn : 2 ∣ n) (hK0 : 0 < K) (hK : 6 * K < n)
    (hcard : Nat.card (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) = n)
    (hgenus : 2 * (genus ℂ (MeromorphicFunction X) : ℚ) - 2 = K)
    (hm : 1 < m)
    (t y : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (x p : X) (ht : t x = x) (hy : y p = p)
    (hto : orderOf t = m)
    (hx : Place.ramificationIdx (IntermediateField.fixedField
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) (place x) = m)
    (hp : Place.ramificationIdx (IntermediateField.fixedField
      (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))) (place p) = m) :
    ∃ (a : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (k : ℕ), y = a * t ^ k * a⁻¹ := by
  have hres := restrict_eq_of_branch (X := X) D m hD htri hn hK0 hK hcard hgenus hm
    (place x) (place p) hx hp
  obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq hres
  -- the stabilizer of `place x` is generated by `t`
  have hord : orderOf (autGal t) = m := by
    rw [MulEquiv.orderOf_eq, hto]
  have hstab : Subgroup.zpowers (autGal t) =
      MulAction.stabilizer (MeromorphicFunction X ≃ₐ[IntermediateField.fixedField
        (⊤ : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X))] MeromorphicFunction X)
        (place x) := by
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]
      exact (autGal_mem_stabilizer_iff t x).mpr ht
    · rw [PlaceStab.card_stabilizer_eq_ramificationIdx, hx, Nat.card_zpowers, hord]
  -- the stabilizer of `place p` is its conjugate
  have hyp := (autGal_mem_stabilizer_iff y p).mpr hy
  rw [← hσ, MulAction.stabilizer_smul_eq_stabilizer_map_conj, ← hstab] at hyp
  obtain ⟨g, hg, hgy⟩ := Subgroup.mem_map.mp hyp
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hm0 : (0 : ℤ) < (orderOf (autGal t) : ℤ) := by
    rw [hord]
    exact_mod_cast (by omega : 0 < m)
  have hk0 : 0 ≤ k % (orderOf (autGal t) : ℤ) := Int.emod_nonneg _ hm0.ne'
  have hpow : autGal t ^ k = autGal t ^ (k % (orderOf (autGal t) : ℤ)).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hk0, zpow_mod_orderOf]
  refine ⟨autGal.symm σ, (k % (orderOf (autGal t) : ℤ)).toNat, ?_⟩
  apply autGal.injective
  rw [map_mul, map_mul, map_inv, map_pow, MulEquiv.apply_symm_apply, ← hpow, ← hgy]
  rfl

end Paper60.NearHurwitzWork
