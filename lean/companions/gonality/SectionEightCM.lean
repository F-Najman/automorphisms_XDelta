import SectionEightExclusion
import CheckScanCriterion

/-! # The CM inequality on the explicit remaining list

These estimates leave the individual Hecke trace as a separate task.
The level 96 estimate counts old copies of the conductor-12 character.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open Paper60.SectionEight SectionSeven IndependentWork.GenusEnumeration
open FullScanWork FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Verdict69
open Kernel

def sharpen (n : ℕ) (fs : Rows) : Improvement := fun cs b =>
  if n = 96 ∧ fs = [(2,5),(3,1)] ∧ cs = [1,3] then min b 4 else improve n fs cs b

theorem sharpen_sound {n : ℕ} [NeZero n] (fs : Rows) : Sound n fs (sharpen n fs) := by
  intro χ he b hb
  unfold sharpen
  split
  · next h =>
    rcases h with ⟨rfl,rfl,h⟩
    exact le_min hb (cm_96_of_type χ he h)
  · exact improve_sound fs χ he b hb

def cmReadyB (x : ℕ × ℕ × ℕ) : Bool :=
  let n := x.1
  let fs := factorL n
  let t := (eightTrivial.lookup n).getD 0
  decide (n ∈ smallLevels ∨ n ∈ eightUniform) ||
    (facB n fs && decide ((discGen n fs).Nodup) && decide ((n,t) ∈ eightTrivial) &&
     consistent n (enumL n) && passesB true n fs t (sharpen n fs) x.2)

variable {n : ℕ} [NeZero n] {m s : ℕ}

theorem cm_of_ready (hm : (n,m,s) ∈ remainingPairs) (hb : cmReadyB (n,m,s) = true)
    (hv : validB n m = true) :
    2 * Module.finrank ℂ (cmSubspaceDelta n (maskSub m hv)) + 1 <
      Analytic.genus (gammaDelta n (maskSub m hv)) := by
  obtain ⟨h1,h2,_,hs,_⟩ := eligible_remaining hm
  simp only [cmReadyB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with (ha | ha) | ⟨hc,hp⟩
  · exact cm_small n ha _ hs
  · exact cm_eightUniform _ hs ha
  · let fs := factorL n
    let t := (eightTrivial.lookup n).getD 0
    let l := passed true n fs t (sharpen n fs)
    have h : certified true n fs t l.length (sharpen n fs) = true := by
      simp only [certified, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨hc,rfl⟩
    have he := (List.mem_filter.mp (mem_remainingPairs_iff.mp hm).2).1
    have hi : (m,s) ∈ l := List.mem_filter.mpr ⟨he,hp⟩
    obtain ⟨_,_,_,hl⟩ := passes_of_mem h1 h2 (sharpen_sound fs) h ⟨(m,s),hi⟩
    exact hl

/-- Modeled as a literal list to allow fast subsequent membership checks. -/
def noCMCertificate : List (ℕ × ℕ × ℕ) :=
  [(20, 524290, 2),
   (21, 1048578, 2),
   (24, 8388610, 2),
   (24, 8912930, 4),
   (28, 168296970, 6),
   (33, 7013073174, 10),
   (36, 34401691650, 6),
   (40, 549758435330, 4),
   (45, 19811141240850, 12),
   (48, 140737530298370, 4),
   (48, 140909329000450, 8),
   (48, 149534160715810, 8),
   (49, 292556668707138, 14),
   (54, 9722056338450594, 18),
   (56, 45176874053665290, 12),
   (60, 586039697604741250, 8),
   (64, 9404222468949967490, 16),
   (64, 12297829382473034410, 32),
   (69, 350898545785771878450, 22),
   (72, 2361183945122306326530, 6),
   (72, 2364066249055622146050, 12),
   (72, 2508766913707867897890, 12),
   (72, 2548578736786792655010, 24),
   (75, 18892348323203712630786, 10),
   (81, 2072444262196507156639158, 54),
   (96, 42090124404930260622375387170, 16),
   (120, 675657769921799898374271368429701250, 16),
   (128, 173477285096949020589171368494626931330, 32),
   (128, 226854911280625642308916404954512140970, 64),
   (144, 11150375922335499103475632973596676910481410, 12),
   (144, 11163987217823633074517270441740937994446850, 24),
   (192, 3334723216599418233623096719198645676893999803401626976290, 32)]

theorem checked_cm_filter :
    remainingPairs.filter (fun x => !cmReadyB x) = noCMCertificate := by decide +kernel

def withCM := remainingPairs.filter fun x => decide (x ∉ noCMCertificate)

theorem withCM_spec : withCM.Nodup ∧ withCM.length = 178 ∧ noCMCertificate.length = 32 := by
  decide +kernel

theorem cm_remaining (hm : (n,m,s) ∈ withCM) (hv : validB n m = true) :
    2 * Module.finrank ℂ (cmSubspaceDelta n (maskSub m hv)) + 1 <
      Analytic.genus (gammaDelta n (maskSub m hv)) := by
  obtain ⟨hr,hn⟩ := List.mem_filter.mp hm
  refine cm_of_ready hr ?_ hv
  have hh := of_decide_eq_true hn
  rw [← checked_cm_filter, List.mem_filter] at hh
  simpa [hr] using hh

#print axioms sharpen_sound
#print axioms cm_of_ready
#print axioms checked_cm_filter
#print axioms withCM_spec
#print axioms cm_remaining

end Paper60.OggPort.Scan
