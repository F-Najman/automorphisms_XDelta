import CheckRibetInertia
import Paper60.SectionSeven.CM

/-! # Unconditional CM vanishing at levels supported on primes 1 modulo 4

Every divisor of such a level is also 1 modulo 4. In contrast, the
absolute discriminant of an imaginary quadratic field is 0 or 3 modulo 4.
The Tate inertia argument already suffices to separate these possibilities.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.IdealCharacters CMBridgeWork.DimensionBridge
open CongruenceSubgroup HeckeRing.GL2 SectionSeven IndependentWork.HeckeInclusion
open scoped MatrixGroups

variable {N D : ℕ} [NeZero N]

/-- At every level the list of possible CM fields is finite, without
invoking the classification of CM newforms. -/
theorem mem_discriminant_divisors {M : ℕ} [NeZero M] (hM : M ∣ N)
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) {g : Newform M 2} (hg : HasCMBy g D) :
    D ∈ (4 * N).divisors := by
  obtain ⟨K,_,_,_,hK,hD⟩ := quadratic_field hd
  exact Nat.mem_divisors.mpr ⟨(discr_dvd_four_mul_level hK hD hg).trans
    (Nat.mul_dvd_mul_left _ hM),mul_ne_zero (by decide) (NeZero.ne N)⟩

/-- A finite sum of CM subspaces suffices for certification.
Additional prime-support tests can prune this list further. -/
theorem cmSubspace_eq_iSup_divisors (χ : (ZMod N)ˣ →* ℂˣ) :
    cmSubspace N χ =
      ⨆ D ∈ (4 * N).divisors, ⨆ _ : Int.IsFundamentalDiscr (-(D : ℤ)),
        cmSubspaceBy N χ D := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨hind,D,hd,hcm⟩, rfl⟩
    have hm := mem_discriminant_divisors (dvd_of_mul_left_dvd x.1.property) hd hcm
    apply Submodule.mem_iSup_of_mem D
    apply Submodule.mem_iSup_of_mem hm
    apply Submodule.mem_iSup_of_mem hd
    exact Submodule.subset_span ⟨x, ⟨hind,hcm⟩, rfl⟩
  · refine iSup_le fun D ↦ iSup_le fun _ ↦ iSup_le fun hd ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨x, ⟨hind,hcm⟩, rfl⟩
    exact Submodule.subset_span ⟨x, ⟨hind,D,hd,hcm⟩, rfl⟩

theorem mod_four_one_of_support (n : ℕ)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1) : n % 4 = 1 := by
  induction n using Nat.recOnMul with
  | zero => have := h 2 Nat.prime_two (dvd_zero _); contradiction
  | one => decide
  | prime q hq => exact h q hq (dvd_refl q)
  | mul a b ha hb =>
    rw [Nat.mul_mod,ha (fun q hp hqa ↦ h q hp (hqa.trans (dvd_mul_right _ _))),
      hb (fun q hp hqb ↦ h q hp (hqb.trans (dvd_mul_left _ _)))]

omit [NeZero N] in
theorem cmIndex_empty_of_mod_four (h : ∀ q : ℕ, q.Prime → q ∣ N → q % 4 = 1)
    (χ : (ZMod N)ˣ →* ℂˣ) : cmIndex N χ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨_,D,hd,hcm⟩
  obtain ⟨K,_,_,_,hK,hD⟩ := quadratic_field hd
  have hm := mod_four_one_of_support D fun q hq hdq ↦
    h q hq ((dvd_level_of_dvd_discr hK hD hcm hq hdq).trans
      (dvd_of_mul_left_dvd x.1.property))
  have := hd.1
  omega

omit [NeZero N] in
theorem cmSubspace_zero_of_mod_four (h : ∀ q : ℕ, q.Prime → q ∣ N → q % 4 = 1)
    (χ : (ZMod N)ˣ →* ℂˣ) : cmSubspace N χ = ⊥ := by
  rw [cmSubspace,cmIndex_empty_of_mod_four h,Set.image_empty,Submodule.span_empty]

theorem cmSubspaceDelta_zero_of_mod_four (h : ∀ q : ℕ, q.Prime → q ∣ N → q % 4 = 1)
    (Δ : Subgroup (ZMod N)ˣ) : cmSubspaceDelta N Δ = ⊥ := by
  change (⨆ χ : deltaCharacters Δ, cmSubspace N χ.val).comap
    (resH (gamma1_le_gammaDelta N Δ)) = ⊥
  simp only [cmSubspace_zero_of_mod_four h,iSup_bot,Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr (resH_injective (gamma1_le_gammaDelta N Δ))

/-- The actual cusp-space CM inequality in §7 holds here for *every*
signed intermediate subgroup, even at nonsquarefree level. -/
theorem cm_inequality_of_mod_four (hn : 200 < N)
    (h : ∀ q : ℕ, q.Prime → q ∣ N → q % 4 = 1)
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  have hg := two_le_genus_gamma0_of_gt_200 N hn
  have hi := genus_gammaDelta_ge_index N Δ hs (by omega)
  have := Nat.mul_pos Δ.index_pos (show 0 < Analytic.genus (Gamma0 N) - 1 by omega)
  rw [cmSubspaceDelta_zero_of_mod_four h,finrank_bot]
  omega

#print axioms mem_discriminant_divisors
#print axioms cmSubspace_eq_iSup_divisors
#print axioms cmIndex_empty_of_mod_four
#print axioms cmSubspace_zero_of_mod_four
#print axioms cmSubspaceDelta_zero_of_mod_four
#print axioms cm_inequality_of_mod_four

end Paper60.OggPort.Ribet
