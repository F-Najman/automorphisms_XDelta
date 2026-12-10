import Paper60.Congruence
import Paper60.CompactCurve
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective

/-! The index of the intermediate group parametrizing the good-prime Hecke correspondence. -/

namespace Paper60.Hecke
open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

def sourceGroup (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ) : Subgroup SL(2, ℤ) :=
  gammaDelta N Δ ⊓ Gamma0 p

/-- Reduction at a new prime gives all cosets of the Borel in the level-p group. -/
theorem source_relIndex (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (hp : p.Prime) (hg : ¬ p ∣ N) :
    (sourceGroup N p Δ).relIndex (gammaDelta N Δ) = p + 1 := by
  let A := gammaDelta N Δ
  let B := Gamma0 p
  let f := QuotientGroup.mk' (Gamma p)
  have hk : f.ker = Gamma p := QuotientGroup.ker_mk' _
  have hB : f.ker ≤ B := by rw [hk]; exact Gamma_le_Gamma0 p
  have hA : A ⊔ f.ker = ⊤ := by
    apply top_unique
    have hc := (hp.coprime_iff_not_dvd.mpr hg).symm
    rw [← Gamma_one_top, ← hc.gcd_eq_one, Gamma_gcd_eq_sup]
    exact sup_le_sup ((Gamma_le_Gamma1 N).trans (gamma1_le_gammaDelta N Δ)) hk.ge
  change (A ⊓ B).relIndex A = p + 1
  rw [inf_comm, Subgroup.inf_relIndex_right]
  calc
    B.relIndex A = (B.map f).relIndex (A.map f) := by
      rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq, sup_eq_left.mpr hB]
    _ = B.index := by
      rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hB, hA, Subgroup.relIndex_top_right]
    _ = p + 1 := Gamma0_prime_index p hp

theorem projective_source_relIndex (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hp : p.Prime) (hg : ¬ p ∣ N) :
    (Analytic.projectiveGroup (sourceGroup N p Δ)).relIndex
      (Analytic.projectiveGroup (gammaDelta N Δ)) = p + 1 := by
  have hsA := (neg_one_mem_gammaDelta_iff N Δ).2 hs
  have hsD : (-1 : SL(2, ℤ)) ∈ sourceGroup N p Δ := ⟨hsA, neg_one_mem_Gamma0⟩
  change ((sourceGroup N p Δ).map sl2zToPSL2R).relIndex ((gammaDelta N Δ).map sl2zToPSL2R) = _
  rw [Subgroup.relIndex_map_map, sl2zToPSL2R_ker, sup_eq_left.mpr (center_le_iff_neg_one_mem.mpr hsD),
    sup_eq_left.mpr (center_le_iff_neg_one_mem.mpr hsA), source_relIndex N p Δ hp hg]

end Paper60.Hecke
