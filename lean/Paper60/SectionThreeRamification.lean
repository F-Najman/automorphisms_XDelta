import Mathlib.RepresentationTheory.Invariants
import Paper60.Twists
import TauCeti.NumberTheory.LocalField.Herbrand.ArtinConductor
import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient

/-!
# Comparing the conductors of a representation and its twist

On a descending filtration, the deepest group on which the twisting character
acts nontrivially supplies a single representation whose invariants have positive
codimension at every subgroup contributing to the rank-one conductor.
-/

namespace Paper60

open scoped BigOperators

section Filtration

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- The codimension of the vectors fixed by a subgroup. -/
noncomputable def invariantCodim (ρ : Representation k G V) (S : Subgroup G) : ℕ :=
  Module.finrank k V - Module.finrank k (Representation.invariants (ρ.comp S.subtype))

private theorem invariantCodim_pos_of_not_le_ker [FiniteDimensional k V]
    (ρ : Representation k G V) (S : Subgroup G) (h : ¬ S ≤ ρ.ker) :
    0 < invariantCodim ρ S := by
  let ρS : Representation k S V := ρ.comp S.subtype
  have hp : ρS.invariants ≠ ⊤ := by
    intro ht
    apply h
    intro g hg
    apply LinearMap.ext
    intro v
    have hv : v ∈ ρS.invariants := ht ▸ Submodule.mem_top
    exact (Representation.mem_invariants ρS v).1 hv ⟨g, hg⟩
  exact Nat.sub_pos_of_lt (Submodule.finrank_lt hp)

theorem invariantCodim_bot (ρ : Representation k G V) :
    invariantCodim ρ (⊥ : Subgroup G) = 0 := by
  let ρS : Representation k (⊥ : Subgroup G) V := ρ.comp (⊥ : Subgroup G).subtype
  have hp : ρS.invariants = ⊤ := by
    rw [eq_top_iff]
    intro v _
    apply (Representation.mem_invariants ρS v).2
    intro g
    change ρ (g : G) v = v
    rw [Subgroup.mem_bot.mp g.property, map_one]
    rfl
  change Module.finrank k V - Module.finrank k ρS.invariants = 0
  rw [congrArg (fun T : Submodule k V => Module.finrank k T) hp]
  simp

theorem invariantCodim_character (χ : G →* kˣ) (S : Subgroup G)
    [Decidable (S ≤ χ.ker)] :
    invariantCodim (scalarTwist (Representation.trivial k G k) χ) S =
      if S ≤ χ.ker then 0 else 1 := by
  let τ : Representation k G k := scalarTwist (Representation.trivial k G k) χ
  let τS : Representation k S k := τ.comp S.subtype
  have hτ (g : S) (x : k) : τS g x = (χ g : k) • x := rfl
  change Module.finrank k k - Module.finrank k τS.invariants = _
  split_ifs with hχ
  · have hinv : τS.invariants = ⊤ := by
      rw [eq_top_iff]
      intro x _
      apply (Representation.mem_invariants τS x).2
      intro g
      rw [hτ, show χ g = 1 from hχ g.property]
      exact one_smul k x
    rw [congrArg (fun T : Submodule k k => Module.finrank k T) hinv]
    simp
  · have hinv : τS.invariants = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      change x = 0
      by_contra hx₀
      apply hχ
      intro g hg
      have he := (Representation.mem_invariants τS x).1 hx ⟨g, hg⟩
      rw [hτ] at he
      apply Units.ext
      exact smul_left_injective k hx₀ (he.trans (one_smul k x).symm)
    rw [congrArg (fun T : Submodule k k => Module.finrank k T) hinv]
    simp

private theorem character_trivial_of_twist_trivial [Nontrivial V]
    (ρ : Representation k G V) (χ : G →* kˣ) (S : Subgroup G)
    (hρ : S ≤ ρ.ker) (hτ : S ≤ (scalarTwist ρ χ).ker) : S ≤ χ.ker := by
  intro g hg
  have hgρ : ρ g = 1 := hρ hg
  have hgτ : scalarTwist ρ χ g = 1 := hτ hg
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have he := LinearMap.congr_fun hgτ v
  rw [scalarTwist_apply, hgρ] at he
  change (χ g : k) • v = v at he
  apply Units.ext
  exact smul_left_injective k hv (he.trans (one_smul k v).symm)

/-- The weighted sum of codimensions along the first `n` subgroups of a filtration. -/
noncomputable def weightedInvariantCodim (ρ : Representation k G V) (F : ℕ → Subgroup G)
    (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, w i * invariantCodim ρ (F i)

/-- For any nonnegative weights on a descending filtration, one of the two
representations dominates the rank-one twist character in the weighted fixed-space sum. -/
theorem weighted_character_le_max_of_twist [Nontrivial V] [FiniteDimensional k V]
    (ρ : Representation k G V) (χ : G →* kˣ) (F : ℕ → Subgroup G) (hF : Antitone F)
    (w : ℕ → ℕ) (n : ℕ) [DecidablePred fun i => F i ≤ χ.ker] :
    (∑ i ∈ Finset.range n, if F i ≤ χ.ker then 0 else w i) ≤
      max (weightedInvariantCodim ρ F w n) (weightedInvariantCodim (scalarTwist ρ χ) F w n) := by
  classical
  let active := (Finset.range n).filter (fun i => ¬ F i ≤ χ.ker)
  by_cases ha : active.Nonempty
  · let t := active.max' ha
    have ht : ¬ F t ≤ χ.ker := (Finset.mem_filter.mp (active.max'_mem ha)).2
    have hbound (τ : Representation k G V) (hτ : ¬ F t ≤ τ.ker) :
        (∑ i ∈ Finset.range n, if F i ≤ χ.ker then 0 else w i) ≤
          weightedInvariantCodim τ F w n := by
      unfold weightedInvariantCodim
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with hχ
      · exact Nat.zero_le _
      · have hit : i ≤ t := active.le_max' i (Finset.mem_filter.mpr ⟨hi, hχ⟩)
        have hni : ¬ F i ≤ τ.ker := fun h => hτ ((hF hit).trans h)
        have hc : 1 ≤ invariantCodim τ (F i) := invariantCodim_pos_of_not_le_ker τ (F i) hni
        simpa only [mul_one] using Nat.mul_le_mul_left (w i) hc
    by_cases hr : F t ≤ ρ.ker
    · have hτ : ¬ F t ≤ (scalarTwist ρ χ).ker :=
        fun h => ht (character_trivial_of_twist_trivial ρ χ (F t) hr h)
      exact (hbound _ hτ).trans (le_max_right _ _)
    · exact (hbound _ hr).trans (le_max_left _ _)
  · have h0 : (∑ i ∈ Finset.range n, if F i ≤ χ.ker then 0 else w i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hχ : F i ≤ χ.ker := by
        by_contra hn
        exact ha ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
      simp [hχ]
    rw [h0]
    exact Nat.zero_le _

end Filtration

section Local

open TauCeti.LocalFieldsRamification

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Nontrivial V] [FiniteDimensional k V]

local notation "G" => L ≃ₐ[K] L

/-- The numerator of the lower-ramification Artin conductor formula,
summed over `G₀, …, Gₙ₋₁`. The denominator is the cardinality of `G₀`. -/
noncomputable def lowerArtinConductorNumerator (ρ : Representation k G V) (n : ℕ) : ℕ :=
  weightedInvariantCodim ρ (fun i => lowerRamificationGroup K L i)
    (fun i => Nat.card (lowerRamificationGroup K L (i : ℕ))) n

/-- The lower ramification sum for a character is bounded by the larger of the two
higher-dimensional sums. The extension used for the filtration may be nonabelian. -/
theorem lowerArtinConductorNumerator_character_le_max
    (ρ : Representation k G V) (χ : G →* kˣ) (n : ℕ)
    [DecidablePred fun i : ℕ => lowerRamificationGroup K L i ≤ χ.ker] :
    (∑ i ∈ Finset.range n, if lowerRamificationGroup K L i ≤ χ.ker then 0
      else Nat.card (lowerRamificationGroup K L i)) ≤
      max (lowerArtinConductorNumerator K L ρ n)
        (lowerArtinConductorNumerator K L (scalarTwist ρ χ) n) :=
  weighted_character_le_max_of_twist ρ χ (fun i => lowerRamificationGroup K L i)
    (fun _ _ h => lowerRamificationGroup_antitone K L (by exact_mod_cast h))
    (fun i => Nat.card (lowerRamificationGroup K L (i : ℕ))) n

private theorem lowerArtinConductorNumerator_character
    (χ : G →* kˣ) (n : ℕ)
    [DecidablePred fun i : ℕ => lowerRamificationGroup K L i ≤ χ.ker] :
    lowerArtinConductorNumerator K L (scalarTwist (Representation.trivial k G k) χ) n =
      ∑ i ∈ Finset.range n, if lowerRamificationGroup K L i ≤ χ.ker then 0
        else Nat.card (lowerRamificationGroup K L i) := by
  unfold lowerArtinConductorNumerator weightedInvariantCodim
  apply Finset.sum_congr rfl
  intro i _
  rw [invariantCodim_character]
  split_ifs <;> simp

/-- The Artin conductor computed from lower ramification groups, with the usual
normalization by the order of inertia. -/
noncomputable def lowerArtinConductor (ρ : Representation k G V) : ℚ :=
  (↑(∑ᶠ i : ℕ, Nat.card (lowerRamificationGroup K L i) *
      invariantCodim ρ (lowerRamificationGroup K L i)) : ℚ) /
    Nat.card (lowerRamificationGroup K L 0)

omit [Nontrivial V] [FiniteDimensional k V] in
private theorem lowerArtinConductor_eq_of_truncation
    (ρ : Representation k G V) (n : ℕ)
    (hn : ∀ i : ℕ, n ≤ i → lowerRamificationGroup K L i = ⊥) :
    lowerArtinConductor K L ρ =
      (lowerArtinConductorNumerator K L ρ n : ℚ) / Nat.card (lowerRamificationGroup K L 0) := by
  unfold lowerArtinConductor lowerArtinConductorNumerator weightedInvariantCodim
  congr 2
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change i ∈ Finset.range n
  rw [Finset.mem_range]
  by_contra hni
  exact hi (by simp [hn i (Nat.le_of_not_gt hni), invariantCodim_bot])

/-- The rank-one Artin conductor is bounded by the maximum of the conductors
of the original representation and its character twist. This comparison of
the lower-ramification formulas holds over every finite Galois local extension. -/
theorem lowerArtinConductor_character_le_max_of_twist [IsGalois K L]
    (ρ : Representation k G V) (χ : G →* kˣ) :
    lowerArtinConductor K L (scalarTwist (Representation.trivial k G k) χ) ≤
      max (lowerArtinConductor K L ρ) (lowerArtinConductor K L (scalarTwist ρ χ)) := by
  classical
  obtain ⟨n, hn⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  simp only [lowerArtinConductor_eq_of_truncation K L _ n hn]
  rw [lowerArtinConductorNumerator_character]
  have h := lowerArtinConductorNumerator_character_le_max K L ρ χ n
  rcases le_total (lowerArtinConductorNumerator K L ρ n)
      (lowerArtinConductorNumerator K L (scalarTwist ρ χ) n) with hρ | hτ
  · rw [max_eq_right hρ] at h
    exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans (le_max_right _ _)
  · rw [max_eq_left hτ] at h
    exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans (le_max_left _ _)

/-- A natural-number bound for the weighted rank-one conductor also bounds
the conductor defined using the upper ramification groups. The argument works
in a finite Galois splitting field without requiring it to be abelian. -/
theorem artinConductorExponent_le_of_lowerArtinConductor_le [IsGalois K L]
    (χ : G →* kˣ) (C : ℕ)
    (hC : lowerArtinConductor K L (scalarTwist (Representation.trivial k G k) χ) ≤ C) :
    artinConductorExponent K L χ ≤ C := by
  classical
  rw [artinConductorExponent_le_iff_lowerRamificationGroup_psiNat_le]
  let t := psiNat K L C
  change lowerRamificationGroup K L t ≤ χ.ker
  by_contra ht
  obtain ⟨n, hn⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have htn : t < n := by
    by_contra h
    apply ht
    rw [hn t (Nat.le_of_not_gt h)]
    exact bot_le
  let d := Nat.card (lowerRamificationGroup K L 0)
  have hd : 0 < d := Nat.card_pos
  have himp (i : ℕ) (hi : i ∈ Finset.range (t + 1)) :
      ¬ lowerRamificationGroup K L i ≤ χ.ker := by
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact fun h => ht ((lowerRamificationGroup_antitone K L (by exact_mod_cast hit)).trans h)
  have hψ := (psiNat_eq_iff K L).1 (show psiNat K L C = t from rfl)
  have hsum : ∑ i ∈ Finset.range t, Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) = C * d := by
    rw [Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun i : ℕ => Nat.card (lowerRamificationGroup K L i)) 0 t 1, zero_add,
      Finset.Ico_add_one_right_eq_Icc]
    exact hψ
  let τ : Representation k G k := scalarTwist (Representation.trivial k G k) χ
  have hsegment : lowerArtinConductorNumerator K L τ (t + 1) = C * d + d := by
    rw [lowerArtinConductorNumerator_character,
      Finset.sum_congr rfl fun i hi => ite_eq_right (himp i hi),
      Finset.sum_range_succ', hsum, Nat.cast_zero, add_comm]
  have hle : lowerArtinConductorNumerator K L τ (t + 1) ≤
      lowerArtinConductorNumerator K L τ n := by
    unfold lowerArtinConductorNumerator weightedInvariantCodim
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr htn)
      (fun _ _ _ => Nat.zero_le _)
  have hnum : lowerArtinConductorNumerator K L τ n ≤ C * d := by
    rw [lowerArtinConductor_eq_of_truncation K L τ n hn] at hC
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast hd : (0 : ℚ) < (d : ℚ))).1 hC
  have hbad := hle.trans hnum
  rw [hsegment] at hbad
  omega

/-- The lower-filtration formula on a rank-one representation agrees with Tau Ceti's
integer-valued Artin conductor for abelian local extensions. -/
theorem lowerArtinConductor_character_eq_exponent [IsAbelianGalois K L] (χ : G →* kˣ) :
    lowerArtinConductor K L (scalarTwist (Representation.trivial k G k) χ) =
      (artinConductorExponent K L χ : ℚ) := by
  classical
  obtain ⟨n, hn⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hn' : lowerRamificationGroup K L n ≤ χ.ker := by
    rw [hn n le_rfl]
    exact bot_le
  rw [lowerArtinConductor_eq_of_truncation K L _ n hn, lowerArtinConductorNumerator_character,
    ← artinConductorExponent_mul_card_eq_sum_range K L χ hn', Nat.cast_mul]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.card_pos.ne')

/-- In a finite abelian local extension, Tau Ceti's rank-one Artin conductor is bounded
by a common bound for the weighted conductors of the two higher-dimensional representations. -/
theorem artinConductorExponent_character_le_of_twist [IsAbelianGalois K L]
    (ρ : Representation k G V) (χ : G →* kˣ) (n C : ℕ)
    (hn : lowerRamificationGroup K L n ≤ χ.ker)
    (hρ : lowerArtinConductorNumerator K L ρ n ≤ C * Nat.card (lowerRamificationGroup K L 0))
    (hτ : lowerArtinConductorNumerator K L (scalarTwist ρ χ) n ≤
      C * Nat.card (lowerRamificationGroup K L 0)) :
    artinConductorExponent K L χ ≤ C := by
  classical
  have h := (lowerArtinConductorNumerator_character_le_max K L ρ χ n).trans (max_le hρ hτ)
  rw [← artinConductorExponent_mul_card_eq_sum_range K L χ hn] at h
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos

end Local

section Inflation

open TauCeti.LocalFieldsRamification

variable (K L M : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [Algebra L M] [Module.Finite L M]
  [Algebra K M] [ValuativeExtension K M] [IsScalarTower K L M]
  [IsGalois K L] [IsGalois K M]

/-- Inflating a character to a larger finite Galois local field leaves the upper
Artin conductor exponent unchanged. -/
theorem artinConductorExponent_comp_restrictNormalHom {A : Type*} [MulOneClass A]
    (χ : (L ≃ₐ[K] L) →* A) :
    artinConductorExponent K M (χ.comp (AlgEquiv.restrictNormalHom L)) =
      artinConductorExponent K L χ := by
  have : Module.Finite K M := Module.Finite.trans L M
  refine eq_of_forall_ge_iff fun n => ?_
  simp only [artinConductorExponent_le_iff, ← MonoidHom.comap_ker,
    ← Subgroup.map_le_iff_le_comap, map_restrictNormalHom_upperRamificationGroup]

end Inflation

end Paper60
