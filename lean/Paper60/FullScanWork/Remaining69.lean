import Paper60.FullScanWork.Data69.SmAll
import Paper60.FullScanWork.Data69.SLGood
import Paper60.FullScanWork.Data69.CTOKAll

/-! # The large part of the Proposition 6.9 scan: every candidate above 500

`all_good : ∀ n ∈ candidates, Good n`, i.e. no real candidate `n > 500` outside `exactLevels`
is flagged.  Ingredients (all kernel-checked):
* `Data69.smAll_run` : the Proposition 6.9 scan `runL` over all 5,671 smooth parts
  `x = 2^a 3^b 5^c 7^d` (47 shards `Data69.Sm*`), which re-runs the certified real DFS of
  Proposition 6.8 (`X69.xchk`, `Scan69.chkM` on the verified prime table, with the analytic
  cut-offs for the end of the table and the exponent tails) and certifies `Good` at every member
  node; it returns `2,370,285 = #candidates` (`Full68`), so every candidate is visited
  (`X69.good_all`);
* member check `Mem69.memOK`: selection-free bound with Lemma 6.5 class numbers, or with exact
  class numbers from the certified tree `Data69.ctT` (`Data69.ctT_ok`, 4,714 discriminants
  counted by `cntH`), or a level of `Data69.slAll`;
* `Data69.slAll_good` : the 320 levels of `slAll` refuted by the exhaustive parity-aware
  search (`CT69.slV`, signed unit correction included);
* `Data69.smAll_incr` : the smooth parts are distinct. -/

namespace Paper60.FullScanWork.Remaining69

open Paper60.FullScanSpec Paper60.FullScanWork Mem69 CT69 X69 Data69

theorem all_good : ∀ n ∈ candidates, Good n :=
  good_all ⟨ctT_ok, slAll_good⟩ smAll smAll_run (incr_ne smAll_incr)

end Paper60.FullScanWork.Remaining69
