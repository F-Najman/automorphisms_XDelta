import Paper60.OpusBases.X81.All
import Paper60.OpusBases.X54.All
import Paper60.OpusBases.Genus4.Segre
import Paper60.OpusBases.Genus4.Disc
import Paper60.OpusBases.Genus4.CheckX54
import Paper60.OpusBases.T1R6.Classification
import Paper60.OpusBases.T1R7.Classification
import Paper60.OpusBases.X38.Classification
import Paper60.OpusBases.X44.Classification
import Paper60.OpusBases.X45.Classification

/-! # Genus-four trigonal curves (Opus eight-hour shift, 16–17 December 2026): umbrella

Endpoints:
* `X81.full81 : X0Batch.Full 81 4 18`, `X54.full54 : X0Batch.Full 54 4 36`;
* `T1R6.table1_row6_full_aut` (Table 1 row 6, 36 automorphisms, all modular) and
  `T1R7.table1_row7_full_aut` (Table 1 row 7, 8 automorphisms, all modular);
* the generic tools `Genus4.segre`, `Genus4.ruling`, `Genus4.card_le_cone7`,
  `Genus4.card_le_bicyclic`, `Genus4.card_le_bicyclic_gen`, `Genus4.root_of_transform`;
* `X45.full45 : X0Batch.Full 45 3 24` (plane quartic, nine homology centres);
* `X38.full38 : X0Batch.Full 38 4 4` (non-Galois trigonal; generic `X38.Bidegree.card_le`);
* `X44.full44 : X0Batch.Full 44 4 12` (non-Galois trigonal over ℚ(√−2)) (`X38.Sections`, `X44.Sections`). -/

#check (Paper60.OpusBases.X81.full81 : Paper60.X0Batch.Full 81 4 18)
#check (Paper60.OpusBases.X54.full54 : Paper60.X0Batch.Full 54 4 36)
#check @Paper60.OpusBases.T1R6.table1_row6_full_aut
#check @Paper60.OpusBases.T1R7.table1_row7_full_aut
#check (Paper60.OpusBases.X45.full45 : Paper60.X0Batch.Full 45 3 24)
#check (Paper60.OpusBases.X38.full38 : Paper60.X0Batch.Full 38 4 4)
#check (Paper60.OpusBases.X44.full44 : Paper60.X0Batch.Full 44 4 12)

#print axioms Paper60.OpusBases.X81.full81
#print axioms Paper60.OpusBases.X54.full54
#print axioms Paper60.OpusBases.T1R6.table1_row6_full_aut
#print axioms Paper60.OpusBases.T1R7.table1_row7_full_aut
#print axioms Paper60.OpusBases.X45.full45
#print axioms Paper60.OpusBases.X38.full38
#print axioms Paper60.OpusBases.X44.full44
#print axioms Paper60.OpusBases.X38.Bidegree.card_le
#print axioms Paper60.OpusBases.Genus4.segre
#print axioms Paper60.OpusBases.Genus4.ruling
#print axioms Paper60.OpusBases.Genus4.card_le_cone7
#print axioms Paper60.OpusBases.Genus4.card_le_bicyclic
#print axioms Paper60.OpusBases.Genus4.card_le_bicyclic_gen
#print axioms Paper60.OpusBases.Genus4.root_of_transform
#print axioms Paper60.OpusBases.X38.cubic_r_independent
#print axioms Paper60.OpusBases.X44.cubic_r_independent
