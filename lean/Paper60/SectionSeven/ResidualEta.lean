import Paper60.SectionSeven.TraceTransfer
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion

/-! Eta quotient cusp forms and checked Euler jets for the residual trace certificates. -/

namespace Paper60.SectionSeven.Residual

open CongruenceSubgroup UpperHalfPlane TauCeti
open TauCeti.ModularForm
open PowerSeries
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510

open scoped ModularForm

variable {N : ℕ} [NeZero N]

/-- The arithmetic conditions for an eta quotient of weight two with trivial character. -/
structure EtaData (N : ℕ) (r : ℕ → ℤ) (order : ℕ) : Prop where
  weight : (∑ d ∈ N.divisors, r d) = 2 * 2
  first : (∑ d ∈ N.divisors, (d : ℤ) * r d) = 24 * (order : ℤ)
  second : (24 : ℤ) ∣ ∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * r d
  positive : ∀ d ∈ N.divisors, 0 < etaQuotientOrder N r d
  character : ∀ d : Fin N, Nat.Coprime d N →
    (∏ δ ∈ N.divisors, kroneckerSym (δ : ℤ) (d.val : ℤ) ^ (r δ % 2).toNat) = 1

private theorem cast_kronecker_zpow {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hs : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hs
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by congr 1; omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hs, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

omit [NeZero N] in
private theorem eta_first {r : ℕ → ℤ} {order : ℕ} (h : EtaData N r order) :
    (24 : ℤ) ∣ ∑ d ∈ N.divisors, (d : ℤ) * r d := ⟨order, h.first⟩

private theorem eta_trivial {r : ℕ → ℤ} {order : ℕ} (h : EtaData N r order) :
    (⊤ : Subgroup (ZMod N)ˣ) ≤
      (etaQuotientChar N r 2 h.weight (eta_first h) h.second).ker := by
  intro u _
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  let d : Fin N := ⟨(u : ZMod N).val, ZMod.val_lt _⟩
  have hcop : Nat.Coprime d N := ZMod.val_coe_unit_coprime u
  have hcast : ((d.val : ℤ) : ZMod N) = (u : ZMod N) := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  rw [etaQuotientChar_apply h.weight (eta_first h) h.second u hcast, Units.val_one]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by simp), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (h.character d hcop)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hg : (δ : ℤ).gcd (d.val : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hδ) hcop.symm
  simpa only [Int.cast_pow] using cast_kronecker_zpow hg (r δ)

noncomputable def etaForm {r : ℕ → ℤ} {order : ℕ} (h : EtaData N r order) :
    SH (Gamma0 N) where
  toFun := fun τ ↦ etaQuotient N r τ
  slash_action_eq' A hA := by
    have hc := (etaQuotientCuspFormGammaDelta N ⊤ r 2 h.weight
      (eta_first h) h.second h.positive (eta_trivial h)).slash_action_eq'
    rw [← Paper60.IndependentWork.Eta105Assembly.gammaDelta_top N] at hA
    exact hc A hA
  holo' := mdifferentiable_etaQuotient N r
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (isZeroAtImInfty_etaQuotient_slash_iff N r h.weight γ).mpr
      ((forall_etaQuotientOrder_iff N r).mpr h.positive _)

theorem coeff_etaForm {r : ℕ → ℤ} {order : ℕ} (h : EtaData N r order) (n : ℕ) :
    coeffLin N n (etaForm h) = ((coeff n (etaEulerSeries N r order) : ℤ) : ℂ) := by
  rw [coeffLin_apply, show ⇑(etaForm h) = (fun τ : ℍ ↦ etaQuotient N r τ) from rfl,
    qExpansion_etaQuotient_eq_etaEulerSeries N _ _ h.first, coeff_map]
  rfl

/-- Numerator and denominator Euler factors for the listed divisors. -/
def stepsFor (ds : List ℕ) (r : ℕ → ℤ) : List (ℕ × Bool) :=
  ds.flatMap fun d ↦ List.replicate (r d).natAbs (d, decide (0 ≤ r d))

def etaJet (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ) : Jet :=
  run (stepsFor ds r) (mono order)

omit [NeZero N] in
theorem stepProduct_stepsFor (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup) :
    stepProduct (stepsFor ds r) (X ^ order) = etaEulerSeries N r order := by
  have hz : ∀ p ∈ ds.map (fun d ↦ (d, r d)), p.1 ≠ 0 := by
    intro p hp
    obtain ⟨d, hds, rfl⟩ := List.mem_map.mp hp
    have hm : d ∈ N.divisors := by rw [← hd]; exact List.mem_toFinset.mpr hds
    exact (Nat.pos_of_mem_divisors hm).ne'
  rw [stepProduct_eq_prod]
  rw [show stepsFor ds r = (ds.map fun d ↦ (d, r d)).flatMap
      (fun p ↦ List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2))) by
    simp [stepsFor, List.flatMap_map]]
  rw [flatMap_prod _ hz, List.map_map, ← List.prod_toFinset _ hn, hd, etaEulerSeries, mul_comm]
  rfl

omit [NeZero N] in
theorem represents_etaJet (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup)
    (hc : chk (stepsFor ds r) (mono order) = true) :
    represents (etaJet ds r order) (etaEulerSeries N r order) := by
  have h := represents_run (stepsFor ds r) (mono order) _ (represents_mono order) hc
  rw [stepProduct_stepsFor ds r order hd hn] at h
  exact h

end Paper60.SectionSeven.Residual
