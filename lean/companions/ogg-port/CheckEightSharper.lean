import CheckScanPerDelta

/-! # A genus bound for a single nontrivial character -/

set_option autoImplicit false
namespace Paper60.OggPort.Scan
open CMBridgeWork.DimensionBridge CongruenceSubgroup SectionSeven
open scoped Classical

variable {N : ℕ} [NeZero N]

theorem actual_one (N : ℕ) [NeZero N] :
    Module.finrank ℂ (actualSpace N 1) = Analytic.genus (Gamma0 N) := by
  rw [finrank_actual_eq, ← Trivial.compatible_top_count]
  congr 2
  ext i
  rw [Trivial.compatible_top_iff]
  exact Trivial.trivial_iff i.2 (dvd_of_mul_left_dvd i.1.property)

/-- The χ and trivial eigenspaces both occur on the curve for ker χ. -/
theorem actual_ker (χ : (ZMod N)ˣ →* ℂˣ) (h : χ ≠ 1) :
    Module.finrank ℂ (actualSpace N χ) + Analytic.genus (Gamma0 N) ≤
      Analytic.genus (gammaDelta N χ.ker) := by
  let c : deltaCharacters χ.ker :=
    ⟨χ, (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ χ.ker χ).mpr
      (fun x hx => MonoidHom.mem_ker.mp hx)⟩
  have hc : c ≠ 1 := fun e => h (congrArg Subtype.val e)
  rw [genus_sum, ← actual_one]
  let f (a : deltaCharacters χ.ker) := Module.finrank ℂ (actualSpace N a.val)
  have he : ∑ a ∈ ({c,1} : Finset _), f a = f c + f 1 := by simp [hc]
  change f c + f 1 ≤ _
  rw [← he]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem cm_ker (χ : (ZMod N)ˣ →* ℂˣ) (h : χ ≠ 1) :
    Module.finrank ℂ (cmSubspace N χ) + Analytic.genus (Gamma0 N) ≤
      Analytic.genus (gammaDelta N χ.ker) :=
  (Nat.add_le_add_right (Submodule.finrank_mono (cmSubspace_le_actualSpace χ)) _).trans
    (actual_ker χ h)

#print axioms cm_ker
end Paper60.OggPort.Scan
