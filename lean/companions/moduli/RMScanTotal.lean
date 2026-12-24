import RMScanPositive
import RMScanCount

/-! # RMScanTotal: at least 1362 of the 1449 curves satisfy Proposition 4.1 (r2)

main.tex l. 575: "There are $1449$ curves [...] and $1362$ of them satisfy one of the conditions of
\Cref{prop:corr} [...] The remaining $87$ curves are the following."

`count_1362`: `1362 ≤ ∑_{13 ≤ N ≤ 200} #{Δ : -1 ∈ Δ, g ≥ 2, Prop41 N Δ}`, by injecting the
1449 eligible pairs into (pairs satisfying `Prop41`) ⊔ (the 87 printed pairs), level by level.
-/

set_option autoImplicit false

namespace Paper60.RMScan
open Paper60.IndependentWork.GenusEnumeration Paper60.OggPort Paper60.OggPort.Scan
open Paper60.SectionEight

/-- The printed list as literals (kernel-checked equal to `printed`). -/
def printedLit : List (ℕ × ℕ) :=
  [(22, 2794154),
   (23, 8388606),
   (26, 44731050),
   (28, 176859690),
   (29, 536870910),
   (30, 545925250),
   (31, 2147483646),
   (33, 7358604726),
   (34, 11453115050),
   (35, 32980810590),
   (37, 137438953470),
   (38, 183251413674),
   (39, 471152151990),
   (40, 698614426250),
   (42, 2339189172258),
   (43, 8796093022206),
   (44, 11719534092970),
   (45, 29024127248790),
   (48, 151907130288290),
   (50, 715381172480650),
   (54, 9722056338450594),
   (56, 47475411710028330),
   (57, 123527029186588086),
   (60, 586182774248581250),
   (61, 2305843009213693950),
   (63, 7833126881541696822),
   (64, 12297829382473034410),
   (72, 2548578736786792655010),
   (80, 768134684994632417946250),
   (81, 2072444262196507156639158),
   (84, 10287862777863889754925090),
   (96, 42758055960079166320325306530),
   (98, 208799068834516086183168748074),
   (100, 805447595452931682280407706250),
   (108, 175136997212484265248052455549090),
   (128, 226854911280625642308916404954512140970),
   (144, 12035322805556209314479593988413401447671970),
   (13, 4098),
   (16, 32770),
   (18, 131074),
   (20, 524290),
   (21, 1048578),
   (22, 2097154),
   (24, 8388610),
   (30, 536870914),
   (21, 1057026),
   (24, 8519810),
   (24, 8912930),
   (25, 17039490),
   (26, 42074634),
   (26, 35651618),
   (28, 134258690),
   (28, 168296970),
   (30, 537397250),
   (31, 1174405218),
   (32, 2147647490),
   (33, 7013073174),
   (36, 34360393730),
   (36, 34401691650),
   (37, 71613566274),
   (40, 689476477450),
   (40, 549758435330),
   (40, 552442792450),
   (42, 2336495894562),
   (44, 9517681607330),
   (45, 19811141240850),
   (48, 149534160715810),
   (48, 142938701168770),
   (48, 140737530298370),
   (48, 140909329000450),
   (49, 292556668707138),
   (50, 565701419469314),
   (54, 9007371054088194),
   (56, 45176874053665290),
   (60, 586039697604741250),
   (63, 5476599660654297138),
   (64, 9404222468949967490),
   (69, 350898545785771878450),
   (72, 2508766913707867897890),
   (72, 2361183945122306326530),
   (72, 2364066249055622146050),
   (75, 18892348323203712630786),
   (96, 42090124404930260622375387170),
   (120, 675657769921799898374271368429701250),
   (128, 173477285096949020589171368494626931330),
   (144, 11163987217823633074517270441740937994446850),
   (192, 3334723216599418233623096719198645676893999803401626976290)]

theorem printed_eq : printed = printedLit := by decide +kernel

/-- Number of printed pairs at level `n`. -/
def printedAt (n : ℕ) : ℕ := (printed.filter (fun x => x.1 == n)).length

theorem printedAt_sum : ∑ n ∈ Finset.Icc 13 200, printedAt n = 87 := by
  unfold printedAt; rw [printed_eq]; decide +kernel

private theorem maskSub_congr {N : ℕ} [NeZero N] {m m' : ℕ} (hv : validB N m = true)
    (hv' : validB N m' = true) (h : m = m') : maskSub m hv = maskSub m' hv' := by
  subst h; rfl

theorem level_bound {n : ℕ} [NeZero n] (h1 : 13 ≤ n) (h2 : n ≤ 200) :
    genusTwoCount n ≤ countWith (fun N _ Δ => Prop41 N Δ) n + printedAt n := by
  classical
  let A := {Δ : Subgroup (ZMod n)ˣ // (-1 : (ZMod n)ˣ) ∈ Δ ∧
    (∃ _ : (gammaDelta n Δ).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n Δ)) ∧
      ∃ _ : NeZero n, Prop41 n Δ}
  let l := printed.filter (fun x => x.1 == n)
  let F : {Δ : Subgroup (ZMod n)ˣ // (-1 : (ZMod n)ˣ) ∈ Δ ∧
      ∃ _ : (gammaDelta n Δ).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n Δ)} →
      A ⊕ {x // x ∈ l} := fun Δ =>
    if h : ∃ m, ∃ hv : validB n m = true, (n, m) ∈ printed ∧ maskSub m hv = Δ.1 then
      Sum.inr ⟨(n, h.choose), List.mem_filter.mpr ⟨h.choose_spec.choose_spec.1, by simp⟩⟩
    else
      Sum.inl ⟨Δ.1, Δ.2.1, Δ.2.2, inferInstance,
        prop41_outside_printed h1 h2 Δ.1 Δ.2.1 Δ.2.2.choose_spec h⟩
  have hF : Function.Injective F := by
    intro x y hxy
    simp only [F] at hxy
    split_ifs at hxy with hx hy hy
    · have he : hx.choose = hy.choose := by
        have := congrArg (fun z => z.1.2) (Sum.inr_injective hxy)
        exact this
      apply Subtype.ext
      rw [← hx.choose_spec.choose_spec.2, ← hy.choose_spec.choose_spec.2]
      exact maskSub_congr _ _ he
    · have := Sum.inl.inj hxy
      apply Subtype.ext
      have h2 := congrArg Subtype.val this
      exact h2
  have hc := Nat.card_le_card_of_injective F hF
  rw [Nat.card_sum] at hc
  have hl : Nat.card {x // x ∈ l} ≤ printedAt n := by
    have : Nat.card {x // x ∈ l} = l.toFinset.card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => List.mem_toFinset.symm)
    rw [this]; exact List.toFinset_card_le l
  unfold genusTwoCount
  exact hc.trans (Nat.add_le_add_left hl _)

/-- **At least 1362 of the 1449 curves satisfy one of the conditions of Proposition 4.1**, namely
all those that are not among the 87 printed ones (`prop41_outside_printed`). -/
theorem count_1362 :
    1362 ≤ ∑ n ∈ Finset.Icc 13 200, countWith (fun N _ Δ => Prop41 N Δ) n := by
  have h : ∑ n ∈ Finset.Icc 13 200, genusTwoCount n ≤
      ∑ n ∈ Finset.Icc 13 200, (countWith (fun N _ Δ => Prop41 N Δ) n + printedAt n) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have h1 := (Finset.mem_Icc.mp hn).1
    haveI : NeZero n := ⟨by omega⟩
    exact level_bound h1 (Finset.mem_Icc.mp hn).2
  rw [Finset.sum_add_distrib, printedAt_sum, result] at h
  omega

#print axioms printed_eq
#print axioms level_bound
#print axioms count_1362

end Paper60.RMScan
