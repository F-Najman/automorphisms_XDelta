import CheckRibetTraceField
import CheckRibetSplitTrace
import CheckRibetOrdinaryMatch
import Paper60.CMBridgeWork.TraceUnit

/-! # A split prime with a unit coefficient in its own residue characteristic

The prime obtained by density is constrained at a fixed place over two.
Use the coefficient field and the trace pairing to find a place over the
varying prime at which the same coefficient is a unit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort.Ribet
open NumberField CMBridgeWork CMBridgeWork.IdealCharacters
open HeckeRing.GL2 ModularFormClass CMThetaForms TauCeti
open scoped NumberField ModularForm
noncomputable section

variable {N D : ℕ} [NeZero N] {g : Newform N 2}

theorem exists_split_unit_prime (hd : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hg : HasCMBy g D) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p),
      B < p ∧ p.Coprime (N * D) ∧ kroneckerSym (-(D : ℤ)) p = 1 ∧
        ‖ι (qCoeff g.toCuspForm p)‖ = 1 := by
  obtain ⟨K,hK,hfin,σ,hσ⟩ := exists_trace_field g
  have : NeZero (-(D : ℤ)).natAbs := ⟨Int.natAbs_ne_zero.mpr hd.ne_zero⟩
  let κ := IsAlgClosed.lift (R := ℚ) (S := CyclotomicField (-(D : ℤ)).natAbs ℚ)
    (M := AlgebraicClosure ℚ)
  obtain ⟨i,p,hp,hB,hc,hne,hs,hq,h₂,_⟩ := exists_split_trace_two_adic hd κ hg
    (max B (max (NumberField.discr K).natAbs (2 ^ Module.finrank ℚ K)))
  obtain ⟨hb,hdp,hp'⟩ := (show B < p ∧ (NumberField.discr K).natAbs < p ∧
    2 ^ Module.finrank ℚ K < p by simpa only [max_lt_iff] using hB)
  have hc' : p.Coprime (NumberField.discr K).natAbs :=
    hp.coprime_iff_not_dvd.mpr fun h => hdp.not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) h)
  obtain ⟨a,ha,ha'⟩ := hσ p hp (hp.coprime_iff_not_dvd.mp (hc.of_dvd_right (dvd_mul_right _ _)))
  have ha0 : a ≠ 0 := fun h => hq (by rw [← ha,h]; simp)
  have : Fact p.Prime := ⟨hp⟩
  let τ : K →ₐ[ℚ] PadicAlgCl 2 := (i.toRingHom.comp σ).toRatAlgHom
  have ht : ‖τ (a : K)‖ < 1 := by
    change ‖i (σ (a : K))‖ < 1
    rw [ha,h₂]
    have h : ‖((2 : ℕ) : PadicAlgCl 2)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)), norm_algebraMap']
      exact Padic.norm_p_lt_one
    simpa using h
  obtain ⟨ρ,hρ⟩ := TraceUnit.exists_unit_embedding a ha0 hc' hne hp' ha' τ ht
  let : Countable K := Countable.of_moduleFinite (R := ℚ)
  let := ρ.toRingHom.toAlgebra
  obtain ⟨j,hj⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap p (PadicAlgCl p) σ
  refine ⟨p,inferInstance,j.symm,hb,hc,hs,?_⟩
  have he : j.symm (σ (a : K)) = ρ (a : K) := j.symm_apply_eq.mpr (hj a).symm
  rwa [← ha,he]

/-- The inertia condition concerns the same prime as the unit coefficient.
Only split primes of good reduction and CM forms are needed here. -/
def UnitInertia : Prop :=
  ∀ (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) →
    ∀ (N : ℕ+) (g : Newform N 2), HasCMBy g D →
    ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p),
      (N : ℕ)^2 < p → p.Coprime (N * D) → kroneckerSym (-(D : ℤ)) p = 1 →
      ‖ι (qCoeff g.toCuspForm p)‖ = 1 → OrdinaryTate g p ι.toRingHom

theorem UnitInertia.ordinary (h : UnitInertia) : OrdinaryInput := by
  intro D hd N g hg
  obtain ⟨p,hp,ι,hb,hc,hs,hu⟩ := exists_split_unit_prime hd hg ((N : ℕ)^2)
  exact ⟨p,hp,ι,hb,hc,hs,h D hd N g hg p ι hb hc hs hu⟩

#print axioms exists_split_unit_prime
#print axioms UnitInertia.ordinary

end
end Paper60.OggPort.Ribet
