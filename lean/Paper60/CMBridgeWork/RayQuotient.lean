import Paper60.CMBridgeWork.RayConductor

/-! # The finite abelian extensions cut out by a continuous character

For every positive radius, the kernel of reduction at that precision is
an open normal subgroup of the absolute Galois group. Its fixed field
gives the exact finite quotient, without a choice of coefficient field
or a lattice in the representation. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField IntermediateField
open scoped NumberField

noncomputable section

variable {G k : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [NormedField k]

/-- Every value of a continuous character of a compact group has norm one. -/
theorem norm_character_eq_one (φ : G →* kˣ) (hφ : Continuous φ) (s : G) :
    ‖(φ s : k)‖ = 1 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Units.continuous_val.comp hφ).continuousOn
  have hb (t : G) : ‖(φ t : k)‖ ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    have e : ‖(φ (t ^ n) : k)‖ ≤ C := hC _ (Set.mem_univ _)
    rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at e
    exact hn.not_ge e
  apply le_antisymm (hb s)
  calc
    1 = ‖(φ s : k)‖ * ‖(φ s⁻¹ : k)‖ := by
      rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (hb _)

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [IsUltrametricDist k] {ε : ℝ}

/-- The finite quotient given by congruence of character values is the
Galois group of a finite abelian extension. Equality of restrictions is
equivalent to congruence, so the extension has no extra ramification
coming from an unnecessarily small subgroup. -/
theorem exists_character_field (φ : (Ω ≃ₐ[K] Ω) →* kˣ) (hφ : Continuous φ) (hε : 0 < ε) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L),
      ∀ s t : Ω ≃ₐ[K] Ω,
        s.restrictNormal L = t.restrictNormal L ↔ ‖(φ s : k) - (φ t : k)‖ < ε := by
  have hnorm := norm_character_eq_one φ hφ
  have hdiv (s t : Ω ≃ₐ[K] Ω) :
      ‖(φ (s * t⁻¹) : k) - 1‖ = ‖(φ s : k) - (φ t : k)‖ := by
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      ← div_eq_mul_inv, div_sub_one (φ t).ne_zero, norm_div, hnorm, div_one]
  let H : Subgroup (Ω ≃ₐ[K] Ω) := {
    carrier := {s | ‖(φ s : k) - 1‖ < ε}
    one_mem' := by simpa using hε
    mul_mem' := by
      intro s t hs ht
      change ‖(φ s : k) - 1‖ < ε at hs
      change ‖(φ t : k) - 1‖ < ε at ht
      change ‖(φ (s * t) : k) - 1‖ < ε
      rw [map_mul, Units.val_mul]
      apply lt_of_le_of_lt (IsUltrametricDist.norm_sub_le_max_norm_sub _ (φ t : k) _)
      rw [← sub_one_mul, norm_mul, hnorm, mul_one, norm_sub_rev (1 : k)]
      exact max_lt hs ht
    inv_mem' := by
      intro s hs
      change ‖(φ s⁻¹ : k) - 1‖ < ε
      simpa only [one_mul, map_one, Units.val_one, norm_sub_rev (1 : k)]
        using (hdiv 1 s).trans_lt (by rw [map_one, Units.val_one, norm_sub_rev]; exact hs) }
  have ho : IsOpen (H : Set (Ω ≃ₐ[K] Ω)) :=
    isOpen_lt ((Units.continuous_val.comp hφ).sub continuous_const).norm continuous_const
  have hn : H.Normal := by
    refine ⟨fun s hs t ↦ ?_⟩
    change ‖(φ (t * s * t⁻¹) : k) - 1‖ < ε
    rw [map_mul, map_mul, map_inv, mul_comm (φ t), mul_inv_cancel_right]
    exact hs
  let L := fixedField H
  have hL : L.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  have hfin : FiniteDimensional K L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [hL]; exact ho)
  have hg : IsGalois K L :=
    (InfiniteGalois.normal_iff_isGalois L).mp (by rw [hL]; exact hn)
  let π := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L
  have he (s t : Ω ≃ₐ[K] Ω) : π s = π t ↔ ‖(φ s : k) - (φ t : k)‖ < ε := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, ← hdiv]
    change s * t⁻¹ ∈ (AlgEquiv.restrictNormalHom L).ker ↔ _
    rw [L.restrictNormalHom_ker, hL]
    rfl
  have hsur : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective Ω
  have hcomm : IsMulCommutative (L ≃ₐ[K] L) := by
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨s,rfl⟩ := hsur x
    obtain ⟨t,rfl⟩ := hsur y
    rw [← map_mul, ← map_mul, he, map_mul, map_mul, mul_comm (φ s), sub_self, norm_zero]
    exact hε
  exact ⟨L, hfin, IsAbelianGalois.mk, he⟩

#print axioms norm_character_eq_one
#print axioms exists_character_field

end
end Paper60.CMBridgeWork.IdealCharacters
