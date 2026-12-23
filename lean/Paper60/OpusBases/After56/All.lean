import Paper60.OpusBases.After56.Reduce
import Paper60.OpusBases.After56.Row29
import Paper60.OpusBases.After56.Row4
import Paper60.OpusBases.After56.Row5
import Paper60.OpusBases.After56.W26Full
import Paper60.OpusBases.After56.W50Full
import Paper60.OpusBases.After56.W39Full

/-! # After 56: local umbrella

Imports every module of `Paper60/OpusBases/After56/` and prints the axioms of the endpoints.

* `W26.X0_26_full_aut : X0Batch.Full 26 2 4`, `W50.X0_50_full_aut : X0Batch.Full 50 2 4`,
  `W39.X0_39_full_aut : X0Batch.Full 39 3 4`;
* `full60_of_lt` and the field versions at 34, 39, 43, 45, 57, 60 (reductions to a bound);
* `table1_row29_of_full60` (Table 1 row 29 from `Full 60 7 24` and centrality of `⟨13⟩`);
* `table1_row4_of_frobenius_realization` (Table 1 row 4 without the base hypothesis);
* `table1_row5_of_normal` (Table 1 row 5 from normality of the deck group alone). -/

#check (Paper60.OpusBases.After56.W26.X0_26_full_aut : Paper60.X0Batch.Full 26 2 4)
#check (Paper60.OpusBases.After56.W50.X0_50_full_aut : Paper60.X0Batch.Full 50 2 4)
#check (Paper60.OpusBases.After56.W39.X0_39_full_aut : Paper60.X0Batch.Full 39 3 4)
#check @Paper60.OpusBases.After56.full60_of_lt
#check @Paper60.OpusBases.After56.table1_row29_of_full60
#check @Paper60.OpusBases.After56.table1_row4_of_frobenius_realization
#check @Paper60.OpusBases.After56.table1_row5_of_normal

#print axioms Paper60.OpusBases.After56.W26.X0_26_full_aut
#print axioms Paper60.OpusBases.After56.W50.X0_50_full_aut
#print axioms Paper60.OpusBases.After56.W39.X0_39_full_aut
#print axioms Paper60.OpusBases.After56.full60_of_lt
#print axioms Paper60.OpusBases.After56.full60_of_field_lt
#print axioms Paper60.OpusBases.After56.full57_of_field_lt
#print axioms Paper60.OpusBases.After56.full34_of_field_lt
#print axioms Paper60.OpusBases.After56.full39_of_field_lt
#print axioms Paper60.OpusBases.After56.full43_of_field_lt
#print axioms Paper60.OpusBases.After56.full45_of_field_lt
#print axioms Paper60.OpusBases.After56.table1_row29_of_full60
#print axioms Paper60.OpusBases.After56.table1_row4_of_frobenius_realization
#print axioms Paper60.OpusBases.After56.table1_row5_of_normal
