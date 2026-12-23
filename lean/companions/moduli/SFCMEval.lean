import SFCMSplit
import SFCMBase

/-! # SFCMEval: a computable refined CM score at levels `2^a 3^b` (s2)

`refScore n fs cs` is the halved score of `Scan.unitScore` (Prop. 6.3 with the extra-unit halving at
`D = 3, 4`), except that the `D = 3` term is replaced by the refined count of `six_dim_three`
(thirds at conductors divisible by `4`, nothing at conductors dividing `√-3`, halves otherwise).
`finrank_le_refScore`: for an even character `χ` with `χ⁻¹ = χ` modulo `N = 2^a 3^b` (`a, b ≥ 1`),
`dim S₂(N, χ)^CM ≤ refScore N fs (typesOf fs χ)`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Paper60.SFCM
open NumberField Ideal Paper60.CMBridgeWork Paper60.CMBridgeWork.IdealCharacters
open Paper60.CMBridgeWork.DimensionBridge TauCeti Paper60.OggPort Paper60.OggPort.Scan
open Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Check69 Paper60.FullScanWork.Disc69
open Paper60.FullScanSpec

/-- Computable filtered local factor. -/
def EQc (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (p e δ : ℕ) (t : LocalSplit)
    (s : ℕ) : ℤ :=
  ∑ f ∈ localIdeals e δ t, if Q p f then eLocal p t s f * ((e - δ - normExp t f + 1 : ℕ) : ℤ) else 0

/-- `v_p(3)` for `p ∈ {2, 3}`. -/
def delta3 (p : ℕ) : ℕ := if p = 3 then 1 else 0
/-- Splitting of `p ∈ {2, 3}` in `ℚ(√-3)`. -/
def split3 (p : ℕ) : LocalSplit := if p = 2 then .inert else .ram

def refEval (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (fs : List (ℕ × ℕ))
    (cs : List ℕ) : ℤ :=
  (List.zipWith (fun pe c => EQc Q pe.1 pe.2 (delta3 pe.1) (split3 pe.1)
    (conductorCutoff pe.1 3 c)) fs cs).prod

/-- The refined `D = 3` term. -/
def ref3 (fs : List (ℕ × ℕ)) (cs : List ℕ) : ℤ :=
  ((FullScanWork.ClassFast.hcl 3 : ℤ) *
    (2 * refEval QT fs cs + 3 * refEval QH fs cs - 3 * refEval QZ fs cs)) / 6

/-- The refined score: `ref3` at `D = 3`, the library's `unitTerm` at the other discriminants. -/
def refScore (n : ℕ) (fs : List (ℕ × ℕ)) (cs : List ℕ) : ℤ :=
  ((discGen n fs).map fun D => if D = 3 then ref3 fs cs else unitTerm fs cs D).sum

variable {N : ℕ} [NeZero N]

theorem EQ_eq (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (χ : (ZMod N)ˣ →* ℂˣ)
    (h3 : 3 ∈ EvenCharacterTypes.discSet N) {p : ℕ} (hp : p ∈ N.primeFactors)
    (h23 : p = 2 ∨ p = 3) :
    EQ Q N 3 χ p = EQc Q p (N.factorization p) (delta3 p) (split3 p)
      (conductorCutoff p 3 (EvenCharacterTypes.code N χ p)) := by
  have hc : condExp N 3 χ p = conductorCutoff p 3 (EvenCharacterTypes.code N χ p) := by
    rw [← BridgeAssembly.condExp_EC,
      EvenCharacterTypes.condExp_eq_sExp CharacterHeckeWork.ConductorLocal.result N 3 χ hp,
      CharacterHeckeWork.EpsLocalId.sExp_eq' N χ h3 hp]
  have hδ : (3 : ℕ).factorization p = delta3 p := by
    rcases h23 with rfl | rfl
    · simp only [delta3]
      exact Nat.factorization_eq_zero_of_not_dvd (by decide)
    · simp only [delta3, if_true]
      exact Nat.prime_three.factorization_self
  have ht : splitType 3 p = split3 p := by
    rcases h23 with rfl | rfl
    · exact splitType_three_two
    · exact splitType_three_three
  unfold EQ EQc
  rw [hc, hδ, ht]

theorem prod_EQ (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (χ : (ZMod N)ˣ →* ℂˣ)
    {fs : List (ℕ × ℕ)} (h : FacOK N fs) (hfs : ∀ pe ∈ fs, pe.1 = 2 ∨ pe.1 = 3)
    (h3 : 3 ∈ EvenCharacterTypes.discSet N) :
    ∏ p ∈ N.primeFactors, EQ Q N 3 χ p = refEval Q fs (typesOf fs χ) := by
  have h23 : ∀ p ∈ N.primeFactors, p = 2 ∨ p = 3 := by
    intro p hp
    rw [h.primeFactors, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pe, hpe, rfl⟩ := hp
    exact hfs pe hpe
  rw [Finset.prod_congr rfl fun p hp => EQ_eq Q χ h3 hp (h23 p hp)]
  rw [fac_prod h (fun p e => EQc Q p e (delta3 p) (split3 p)
    (conductorCutoff p 3 (EvenCharacterTypes.code N χ p)))]
  rw [refEval, typesOf, zipWith_map_self]

/-- **The refined bound** for a real even character modulo `N = 2^a 3^b`. -/
theorem finrank_le_refScore (χ : (ZMod N)ˣ →* ℂˣ) (he : IsEvenChar χ) (hχ : χ⁻¹ = χ)
    (hn : N ≤ 10^7) {fs : List (ℕ × ℕ)} (h : FacOK N fs) (hnd : (discGen N fs).Nodup)
    (hfs : ∀ pe ∈ fs, pe.1 = 2 ∨ pe.1 = 3) (h2N : 2 ∣ N) (h3g : 3 ∈ discGen N fs) :
    (Module.finrank ℂ (cmSubspace N χ) : ℤ) ≤ refScore N fs (typesOf fs χ) := by
  classical
  obtain ⟨h3d, hD3⟩ := (disc_mem h 3).mpr h3g
  have h3N : 3 ∣ N := Nat.dvd_of_mem_divisors h3d
  have h3s : 3 ∈ EvenCharacterTypes.discSet N := by
    rw [BridgeAssembly.discSet_EC, mem_discSet]
    exact ⟨⟨h3N, NeZero.ne N⟩, hD3⟩
  have hd : discSet N = (discGen N fs).toFinset := by
    ext D
    rw [mem_discSet, List.mem_toFinset, ← disc_mem h, Nat.mem_divisors]
  rw [refScore, ← List.sum_toFinset _ hnd, ← hd, finrank_cmSubspace]
  calc
    _ ≤ ∑ D ∈ discSet N, (Nat.card (cmIndexBy N χ D) : ℤ) := by
      exact_mod_cast card_cmIndex_le Ribet.count (N := N) (χ := χ) he
    _ ≤ _ := Finset.sum_le_sum fun D hD => by
      by_cases hD3' : D = 3
      · subst hD3'
        rw [if_pos rfl]
        have hs := six_dim_three h2N h3N hD3 χ hχ
        rw [prod_EQ QT χ h hfs h3s, prod_EQ QH χ h hfs h3s, prod_EQ QZ χ h hfs h3s,
          classNum, FullScanWork.ClassFast.primitive_card_eq_hcl 3 le_rfl (by norm_num) hD3] at hs
        rw [cmSubspaceBy, finrank_span_lrForm_image] at hs
        rw [ref3]
        exact Int.le_ediv_of_mul_le (by norm_num) (by linarith)
      · rw [if_neg hD3']
        have ha := unitTerm_bound χ he hn h hD
        rw [cmSubspaceBy, finrank_span_lrForm_image] at ha
        exact ha

#print axioms finrank_le_refScore

end Paper60.SFCM
