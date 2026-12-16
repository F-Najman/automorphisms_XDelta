import CheckClassicalCMTrace

/-! # The character sums in the scan of §§7–8

A Li–Ribet index carries its degeneracy divisor. Partitioning by the
induced character counts every old copy once, even when several quadratic
fields are candidates for the same CM form.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

abbrev charIndices (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) : Set (LRIndex N 2) :=
  {v | Induces v.2 (dvd_of_mul_left_dvd v.1.property) χ}

/-- Remove the character label. It is determined by the primitive
nebentypus and the level, so no duplicates are introduced. -/
def splitByCharacter (s : ((ZMod N)ˣ →* ℂˣ) → Set (LRIndex N 2))
    (hs : ∀ χ, s χ ⊆ charIndices N χ) :
    (Σ χ : deltaCharacters Δ, ↥(s χ.val)) ≃
      {v : LRIndex N 2 // ∃ χ : deltaCharacters Δ, v ∈ s χ.val} := by
  let f : (Σ χ : deltaCharacters Δ, ↥(s χ.val)) →
      {v : LRIndex N 2 // ∃ χ : deltaCharacters Δ, v ∈ s χ.val} :=
    fun i => ⟨i.2.val, i.1, i.2.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨χ, v, hv⟩ ⟨ψ, w, hw⟩ h
    have e : v = w := congrArg Subtype.val h
    subst w
    have hχ : χ = ψ := Subtype.ext (Eq.trans (Eq.symm (hs _ hv)) (hs _ hw))
    subst ψ
    rfl
  · rintro ⟨v, χ, hv⟩
    exact ⟨⟨χ, v, hv⟩, rfl⟩

def splitCM : (Σ χ : deltaCharacters Δ, ↥(cmIndex N χ.val)) ≃ compatibleCMIndices Δ :=
  splitByCharacter Δ (cmIndex N) fun _ _ h => h.1

def splitAll : (Σ χ : deltaCharacters Δ, ↥(charIndices N χ.val)) ≃ compatibleIndices Δ :=
  splitByCharacter Δ (charIndices N) fun _ => Set.Subset.rfl

theorem dimension_sum :
    Module.finrank ℂ (cmSubspaceDelta N Δ) =
      ∑ χ : deltaCharacters Δ, Module.finrank ℂ (cmSubspace N χ.val) := by
  rw [← card_compatibleCMIndices_eq Δ, ← Nat.card_congr (splitCM Δ), Nat.card_sigma]
  exact Finset.sum_congr rfl fun χ _ => (finrank_cmSubspace χ.val).symm

local instance (χ : (ZMod N)ˣ →* ℂˣ) : Fintype (cmIndex N χ) := Fintype.ofFinite _
local instance (χ : (ZMod N)ˣ →* ℂˣ) : Fintype (charIndices N χ) := Fintype.ofFinite _
local instance : Fintype (compatibleIndices Δ) := Fintype.ofFinite _
local instance : Fintype (compatibleCMIndices Δ) := Fintype.ofFinite _
local instance : Fintype (compatibleNonCMIndices Δ) := Fintype.ofFinite _

def normAt (ℓ : ℕ) (v : LRIndex N 2) : ℝ := ‖qCoeff v.2.toCuspForm ℓ‖ ^ 2

theorem cm_norm_sum (ℓ : ℕ) :
    classicalCMNorm Δ ℓ = ∑ χ : deltaCharacters Δ, ∑ v : cmIndex N χ.val, normAt ℓ v.val := by
  unfold classicalCMNorm
  symm
  rw [← Fintype.sum_sigma (fun i : Σ χ : deltaCharacters Δ, ↥(cmIndex N χ.val) =>
    normAt ℓ i.2.val)]
  exact Fintype.sum_equiv (splitCM Δ) _ _ fun _ => rfl

private def pickCM :
    {v : compatibleIndices Δ // v.val ∈ compatibleCMIndices Δ} ≃ compatibleCMIndices Δ where
  toFun v := ⟨v.val.val, v.property⟩
  invFun v := ⟨⟨v.val, by obtain ⟨χ, hχ⟩ := v.property; exact ⟨χ, hχ.1⟩⟩, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem total_norm_sum (ℓ : ℕ) :
    classicalNonCMNorm Δ ℓ + classicalCMNorm Δ ℓ =
      ∑ χ : deltaCharacters Δ, ∑ v : charIndices N χ.val, normAt ℓ v.val := by
  rw [← Fintype.sum_sigma (fun i : Σ χ : deltaCharacters Δ, ↥(charIndices N χ.val) =>
    normAt ℓ i.2.val)]
  have he : (∑ i : Σ χ : deltaCharacters Δ, ↥(charIndices N χ.val), normAt ℓ i.2.val) =
      ∑ v : compatibleIndices Δ, normAt ℓ v.val :=
    Fintype.sum_equiv (splitAll Δ) _ _ fun _ => rfl
  rw [he, ← Fintype.sum_subtype_add_sum_subtype
    (fun v : compatibleIndices Δ => v.val ∈ compatibleCMIndices Δ) (fun v => normAt ℓ v.val),
    add_comm]
  congr 1
  · symm
    unfold classicalCMNorm
    exact Fintype.sum_equiv (pickCM Δ) _ _ fun _ => rfl
  · unfold classicalNonCMNorm
    have aux (I J : Fintype (compatibleNonCMIndices Δ)) :
        (∑ v ∈ @Finset.univ _ I, normAt ℓ v.val.val) =
        ∑ v ∈ @Finset.univ _ J, normAt ℓ v.val.val := by
      rw [Subsingleton.elim I J]
    exact aux _ _

#print axioms dimension_sum
#print axioms cm_norm_sum
#print axioms total_norm_sum

end
end Paper60.OggPort.Scan
