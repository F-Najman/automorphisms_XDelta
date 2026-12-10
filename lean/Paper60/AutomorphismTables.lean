import NormalizerDelta.Table1
import Paper60.NormalizerOrder
import Paper60.TableOneSubgroup
import Paper60.Level63Genus
import Paper60.MainStatement

namespace Paper60
open Analytic NormalizerLean.Table1

private theorem neg_one_mem_row (r : Row) : (-1 : (ZMod r.level)ˣ) ∈ r.subgroup := by
  apply (show Subgroup.zpowers (-1 : (ZMod r.level)ˣ) ≤ r.subgroup from
    le_trans le_sup_left (le_trans le_sup_left le_sup_left))
  exact Subgroup.mem_zpowers _

/-- All 42 modular counts from Table 1 count actual biholomorphisms of the
compactified analytic curves. -/
theorem table1_modularAutomorphisms (i : Fin 42) :
    let r := entries i
    Nat.card {u : Aut (gammaDelta r.level r.subgroup) // IsModular u} = r.modularCount := by
  let r := entries i
  change Nat.card {u : Aut (gammaDelta r.level r.subgroup) // IsModular u} = r.modularCount
  rw [card_modularAut_eq_real_normalizer_relIndex _ _ (neg_one_mem_row r),
    gammaDeltaReal_eq_normalizerLean]
  exact (NormalizerLean.Table1.indices i).2

/-- The extra intermediate curve of level 63 has exactly 48 modular automorphisms. -/
theorem level63_modularAut_count :
    Nat.card {u : Aut (gammaDelta 63 delta63) // IsModular u} = 48 := by
  rw [TableOne.delta63_eq_table1]
  have h := table1_modularAutomorphisms (30 : Fin 42)
  change Nat.card {u : Aut (gammaDelta 63 (Subgroup.zpowers (-1) ⊔
    Subgroup.zpowers TableOne.unit59 ⊔ Subgroup.zpowers TableOne.unit37 ⊔
    Subgroup.zpowers (ZMod.unitOfCoprime 1 (by decide)))) // IsModular u} = 48 at h
  have he : (ZMod.unitOfCoprime 1 (by decide) : (ZMod 63)ˣ) = 1 := by decide
  rw [he] at h
  exact h

/-- After the genus and modular count, the remaining numerical assertion of
Theorem 1.1 at level 63 is the full geometric automorphism count. -/
theorem level63Conclusion_iff :
    Level63Conclusion ↔ Nat.card (Aut (gammaDelta 63 delta63)) = 96 := by
  simp [Level63Conclusion, gammaDelta63_genus, level63_modularAut_count]

end Paper60
