import Paper60.FullScanTargets
import Paper60.FullScanWork.NodeSound
import Paper60.FullScanWork.SmallEnt

/-! # Membership of the maximum `266378112000 = 2^10·3^3·5^3·7^2·11^2·13`

The state of the node is built prime power by prime power from the root with
`NodeSound.child_ok_gen`.  The logarithms are enclosed by `logLoOK`/`logHiOK`
(`1 + t ≤ exp t`, 64 squarings), the roots `√8, √3, √5, √7, √11, √13` by squaring, and
`κ(p,e)` by `kappaEnc` over the local types (`SmallEnt.kappaEnc_gen`).  All checks are
outward-rounded fixed-point computations (`S = 2^128`); `g_bounds` turns the final
lower bound `S ≤ gLo` into `1 ≤ G 266378112000`. -/

namespace Paper60.FullScanWork.MaximumWitness

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.FixedPoint
open Paper60.FullScanWork.NodeSound Paper60.FullScanWork.SmallEnt

/-- A bare table entry carrying only the prime and its log enclosure. -/
def pe (q lo hi : ℕ) : PEnt := ⟨q, lo, hi, 0, 0, [], 0, 0⟩

/-- Generic step `x ↦ x * q^e` with all side conditions reduced to Boolean checks. -/
theorem step {x : ℕ} {s : St} (hs : StOK x s) (q e lgLo lgHi rlo rhi : ℕ) (hq : q.Prime)
    (hlo : logLoOK q lgLo = true) (hhi : logHiOK q lgHi = true)
    (hr : sqrtOK (if q = 2 then 8 else q) rlo rhi = true) (hqx : ¬ q ∣ x) (he : 1 ≤ e) :
    StOK (x * q ^ e) (child s (pe q lgLo lgHi) e (kappaEnc q e rlo rhi)) :=
  child_ok_gen (d := pe q lgLo lgHi) hs hq
    ⟨logLoOK_sound hq.pos hlo, logHiOK_sound hq.pos hhi⟩ hqx he
    (kappaEnc_gen hq.pos (sqrtOK_sound hr))

def l2lo : ℕ := 235865763225513292957352522046743180975
def l2hi : ℕ := 235865763225513295318535763481565787823
def r2lo : ℕ := 962463876672018046180135089910500227708
def r2hi : ℕ := 962463876672018046180135089910500227709
def l3lo : ℕ := 373838389916413666422902563943059520693
def l3hi : ℕ := 373838389916413668784085805377882127541
def r3lo : ℕ := 589386348426860482768174911371534154633
def r3hi : ℕ := 589386348426860482768174911371534154634
def l5lo : ℕ := 547663342255369771486802719221881582068
def l5hi : ℕ := 547663342255369773847985960656704188916
def r5lo : ℕ := 760894503979744209794847347199792877672
def r5hi : ℕ := 760894503979744209794847347199792877673
def l7lo : ℕ := 662158911336018177860724178689197858886
def l7hi : ℕ := 662158911336018180221907420124020465734
def r7lo : ℕ := 900302518413235012075259862738701787349
def r7hi : ℕ := 900302518413235012075259862738701787350
def l11lo : ℕ := 815961479056358956574534648999386149989
def l11hi : ℕ := 815961479056358958935717890434208756837
def r11lo : ℕ := 1128588933850796779847311188588898241723
def r11hi : ℕ := 1128588933850796779847311188588898241724
def l13lo : ℕ := 872807038389351993481604213364963164419
def l13hi : ℕ := 872807038389351995842787454799785771267
def r13lo : ℕ := 1226905522069694876025492951269288512476
def r13hi : ℕ := 1226905522069694876025492951269288512477

def s1 : St := child rootSt (pe 2 l2lo l2hi) 10 (kappaEnc 2 10 r2lo r2hi)
def s2 : St := child s1 (pe 3 l3lo l3hi) 3 (kappaEnc 3 3 r3lo r3hi)
def s3 : St := child s2 (pe 5 l5lo l5hi) 3 (kappaEnc 5 3 r5lo r5hi)
def s4 : St := child s3 (pe 7 l7lo l7hi) 2 (kappaEnc 7 2 r7lo r7hi)
def s5 : St := child s4 (pe 11 l11lo l11hi) 2 (kappaEnc 11 2 r11lo r11hi)
def s6 : St := child s5 (pe 13 l13lo l13hi) 1 (kappaEnc 13 1 r13lo r13hi)

theorem ok1 : StOK (1 * 2 ^ 10) s1 :=
  step root_ok 2 10 l2lo l2hi r2lo r2hi Nat.prime_two (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num)
theorem ok2 : StOK (1 * 2 ^ 10 * 3 ^ 3) s2 :=
  step ok1 3 3 l3lo l3hi r3lo r3hi Nat.prime_three (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num)
theorem ok3 : StOK (1 * 2 ^ 10 * 3 ^ 3 * 5 ^ 3) s3 :=
  step ok2 5 3 l5lo l5hi r5lo r5hi Nat.prime_five (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num)
theorem ok4 : StOK (1 * 2 ^ 10 * 3 ^ 3 * 5 ^ 3 * 7 ^ 2) s4 :=
  step ok3 7 2 l7lo l7hi r7lo r7hi (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num)
theorem ok5 : StOK (1 * 2 ^ 10 * 3 ^ 3 * 5 ^ 3 * 7 ^ 2 * 11 ^ 2) s5 :=
  step ok4 11 2 l11lo l11hi r11lo r11hi (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num)
theorem ok6 : StOK (1 * 2 ^ 10 * 3 ^ 3 * 5 ^ 3 * 7 ^ 2 * 11 ^ 2 * 13 ^ 1) s6 :=
  step ok5 13 1 l13lo l13hi r13lo r13hi (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num)

/-- Verified factorization of the witness. -/
theorem factorization_eq : 1 * 2 ^ 10 * 3 ^ 3 * 5 ^ 3 * 7 ^ 2 * 11 ^ 2 * 13 ^ 1 = 266378112000 := by
  norm_num

/-- The certified lower bound exceeds one (fixed-point, outward rounded). -/
theorem lower_ge : S ≤ gLo s6 := by decide +kernel

/-- `G(266378112000) ≥ gLo s6 / 2^128 ≥ 1`. -/
theorem G_ge_one : 1 ≤ G 266378112000 := by
  have hb := (g_bounds ok6).1
  rw [factorization_eq] at hb
  refine le_trans ?_ hb
  rw [le_div_iff₀ S_pos, one_mul]
  exact_mod_cast lower_ge

theorem result : Paper60.FullScanSpec.Goal.MaximumWitness :=
  show 2 ≤ 266378112000 ∧ 1 ≤ G 266378112000 from ⟨by norm_num, G_ge_one⟩

end Paper60.FullScanWork.MaximumWitness
