import Paper60.Row33.Jets

/-! # The 97 coefficients for each relation

Check one identity per kernel reduction to limit peak memory.
-/
namespace Paper60.Row33
set_option maxHeartbeats 0
set_option maxRecDepth 8000

private theorem rel0 : ∀ n : Fin 97, rel (fun i j => prodJet i j n) 0 = 0 := by
  decide +kernel

private theorem rel1 : ∀ n : Fin 97, rel (fun i j => prodJet i j n) 1 = 0 := by
  decide +kernel

private theorem rel2 : ∀ n : Fin 97, rel (fun i j => prodJet i j n) 2 = 0 := by
  decide +kernel

theorem rel_jet : ∀ q (n : Fin 97), rel (fun i j => prodJet i j n) q = 0 := by
  intro q
  fin_cases q
  · exact rel0
  · exact rel1
  · exact rel2

end Paper60.Row33
