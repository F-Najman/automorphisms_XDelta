import Paper60.FullScanWork.SmallSound

/-! # Soundness of the small-prime DFS `chkS` (exponent loop and recursion) -/

namespace Paper60.FullScanWork.SmallSound

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.Analytic
open Paper60.FullScanWork.FixedPoint Paper60.FullScanWork.NodeSound
open Paper60.FullScanWork.DFSSound Paper60.FullScanWork.CheckerS Paper60.FullScanWork.SmallEnt

theorem expS_sound {d : SEnt} {ds : List SEnt} {x : ℕ} {s : St}
    (IH : ∀ (c : St) (y : ℕ) (orc : Orc) (a : ℕ × ℕ) (o : Orc), chkS ds c orc = some (a, o) →
      StOK y c → Inv y (ds.map SEnt.p) → OrcSem orc → Summ (MSS y (ds.map SEnt.p)) a ∧ OrcSem o)
    (hd : SEntSem d) (hR : ∀ z ∈ ds, SEntSem z) (hch : ChainP (d.p :: ds.map SEnt.p))
    (hs : StOK x s) (hinv : Inv x (d.p :: ds.map SEnt.p)) :
    ∀ (rs : List SRec) (e : ℕ) (orc : Orc) (a : ℕ × ℕ) (o : Orc), 1 ≤ e → RecsSem d e rs →
      expS (fun c o => chkS ds c o) s d (sfOf ds) e rs orc = some (a, o) → OrcSem orc →
      Summ (US x d.p (ds.map SEnt.p) e) a ∧ OrcSem o
  | [], e, orc, a, o, he, hrs, h, horc => by rw [expS_nil_eq] at h; cases h
  | r :: rs, e, orc, a, o, he, hrs, h, horc => by
    obtain ⟨hr, hrs'⟩ := hrs
    have hch' := hch
    simp only [ChainP] at hch'
    obtain ⟨hp, hp11, hpP, hch2⟩ := hch'
    have hpx : ¬ d.p ∣ x := Inv_ndvd hinv hp
    have hsf := (Pr_sound ds hR).2
    have hc : StOK (x * d.p ^ e) (child s (toPEnt d) e (r.kLo, r.kHi)) :=
      child_ok_gen (d := toPEnt d) (k := (r.kLo, r.kHi)) hs hp hd.lg hpx he hr.k
    have hinv' : Inv (x * d.p ^ e) (ds.map SEnt.p) := Inv_mul_pow hinv hp hp11 hpP
    rw [expS_cons_eq] at h
    obtain ⟨acc, o1, hl, hf⟩ := expStep_cases h
    obtain ⟨hL, ho1⟩ := layerRes_sound (P := ds.map SEnt.p)
      (fun orc a o h ho => IH (child s (toPEnt d) e (r.kLo, r.kHi)) (x * d.p ^ e) orc a o h hc
        hinv' ho)
      hc hd.prime.pos (pruneB_sound hR hch2 hsf hc hinv') rfl hl horc
    rw [US_split]
    rcases finS_cases hf with ⟨hst, hres⟩ | ⟨hst, b, o2, hn, hres⟩
    · simp only [Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have hstop' : stopB s (sfOf ds) r < S := of_decide_eq_true hst
      have hE : US x d.p (ds.map SEnt.p) (e+1) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro m ⟨e', he', m', ⟨hm0, hadm, hg⟩, rfl⟩
        have h1 := stopB_sound hR hch hsf hs hinv hr e' (by omega) m' hm0 hadm
        have : (stopB s (sfOf ds) r : ℝ) / S < 1 := by
          rw [div_lt_one S_pos]; exact_mod_cast hstop'
        linarith
      rw [hE, Set.union_empty]; exact ⟨hL, ho1⟩
    · simp only [Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      obtain ⟨hb, ho2⟩ :=
        expS_sound IH hd hR hch hs hinv rs (e+1) o1 b _ (by omega) hrs' hn ho1
      exact ⟨Summ_union (US_disj hp hpP hp11) hL hb, ho2⟩

theorem chkS_sound : ∀ (R : List SEnt), (∀ d ∈ R, SEntSem d) → ChainP (R.map SEnt.p) →
    ∀ (s : St) (x : ℕ) (orc : Orc) (a : ℕ × ℕ) (o : Orc), chkS R s orc = some (a, o) →
    StOK x s → Inv x (R.map SEnt.p) → OrcSem orc → Summ (MSS x (R.map SEnt.p)) a ∧ OrcSem o
  | [], _, _, s, x, orc, a, o, h, hs, hinv, horc => by
    have hx11 : ∀ q, q.Prime → q ∣ x → q < 11 := fun q hq hqd => (hinv q hq hqd).1
    rw [List.map_nil, MSS_nil]
    rw [chkS_nil_eq] at h
    by_cases hg : gHi s < S
    · rw [if_pos hg] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, horc⟩
      have : MS x 11 = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro m ⟨hm1, hmp, hgm⟩
        have h1 := G_ext_le m (by omega) hmp x hs.pos (coprime_of_sep hx11 hmp)
        have h2 := (g_bounds hs).2
        have : (gHi s : ℝ) / S < 1 := by rw [div_lt_one S_pos]; exact_mod_cast hg
        linarith
      rw [this]; exact Summ_empty
    · rw [if_neg hg] at h
      obtain ⟨z, rfl, hz, rfl⟩ := popOrc_sound h
      refine ⟨horc z (List.mem_cons_self ..) x (by rw [hz]; exact hs) hx11, ?_⟩
      exact fun w hw => horc w (List.mem_cons_of_mem _ hw)
  | d :: ds, hR, hch, s, x, orc, a, o, h, hs, hinv, horc => by
    have hd := hR d (List.mem_cons_self ..)
    have hR' : ∀ z ∈ ds, SEntSem z := fun z hz => hR z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons] at hch hinv ⊢
    have hch' := hch
    simp only [ChainP] at hch'
    obtain ⟨hp, hp11, hpP, hch2⟩ := hch'
    have IH := chkS_sound ds hR' hch2
    rw [chkS_cons_eq] at h
    obtain ⟨a1, o1, b, hexp, hrest, rfl⟩ := chkStep_cases h
    obtain ⟨ha, ho1⟩ := expS_sound IH hd hR' hch hs hinv d.recs 1 orc a1 o1 le_rfl hd.recs
      hexp horc
    obtain ⟨hb, ho2⟩ := IH s x o1 b o hrest hs (Inv_tail hinv) ho1
    rw [MSS_split hp]
    exact ⟨Summ_union (MSS_disj hp hpP hp11) ha hb, ho2⟩

end Paper60.FullScanWork.SmallSound
