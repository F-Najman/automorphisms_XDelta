import CheckRealTwistPeriod
import CheckRealTwistProjection
import CheckRealTwistResidues

/-! # No real quadratic self-twist for weight-two newforms

The plus periods of the projection to the two classes ±1 are conjugate
to those of the projection to ±r for an inert unit r. If all inert Hecke
operators outside a finite set killed the original form, the second
projection would vanish. The first retains its first coefficient.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.RealTwist

open CongruenceSubgroup ModularFormClass HeckeRing.GL2 ModularCurve TauCeti
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

variable {N w : ℕ} [NeZero N] [NeZero w]

/-- Galois conjugacy acts on the two residue classes together via the
cyclotomic character. No coefficientwise description of g is assumed. -/
theorem plus_selectPair {f g : CuspForm (Gamma1 N) 2}
    (σ : ℂ ≃+* ℂ) (hfg : ∀ γ : Gamma1 N, plus g γ = σ (plus f γ))
    (r : ZMod w) (hσ : ∀ a : ZMod w, σ (weight 1 a) = weight r a)
    (γ : Gamma1 (N * w ^ 2)) :
    plus (selectPair r g) γ = σ (plus (selectPair (1 : ZMod w) f) γ) := by
  choose T hT hp using fun a : ZMod w => exists_symmTranslate (N := N) w a.val
  have he (s : ZMod w) (u : CuspForm (Gamma1 N) 2) :
      selectPair s u = ∑ a, weight s a • T a u :=
    selectPair_sum s u (fun a => T a u) (fun a => hT a u)
  rw [he, he, plus_sum, plus_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨δ, δ', hδ⟩ := hp a γ
  rw [map_mul, hσ, hδ, hδ, map_add, hfg, hfg]

theorem false_of_normalized_inertKernel {d : ℤ} (hd : Int.IsFundamentalDiscr d)
    (hd₁ : 1 < d) {B : Finset ℕ} {f : CuspForm (Gamma1 N) 2}
    (hone : qCoeff f 1 = 1) (hf : InertKernel d B f) : False := by
  obtain ⟨w, hw, r, hr⟩ := exists_inert_pair N hd hd₁ B
  obtain ⟨σ, hσ⟩ := weight_galois r
  obtain ⟨g, hg, hfg⟩ := exists_conjugate hf σ
  have hgzero := selectPair_zero (r : ZMod w) g (hr g hg)
  have hz : plus (0 : CuspForm (Gamma1 (N * w ^ 2)) 2) = 0 := plusLinear.map_zero
  apply selectPair_one_ne_zero w hone
  apply plus_injective
  funext γ
  apply σ.injective
  rw [← plus_selectPair σ hfg _ hσ, hgzero, hz, Pi.zero_apply, map_zero]

/-- There are infinitely many nonzero inert coefficients for every
nontrivial real quadratic field, even after excluding bad primes. -/
theorem exists_inert_nonzero {ε : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) 2}
    (hf : CuspForm.IsEigenformWith ε f) {d : ℤ} (hd : Int.IsFundamentalDiscr d)
    (hd₁ : 1 < d) (B : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q.Coprime N ∧ q ∉ B ∧ kroneckerSym d (q : ℤ) = -1 ∧ qCoeff f q ≠ 0 := by
  by_contra! h
  apply false_of_normalized_inertKernel hd hd₁ (B := B) hf.qCoeff_one
  intro q hq hqN hqB hs
  rw [tauceti_heckeTCuspNat_eq_qCoeff_smul_of_flt_isEigenformWith hf hq hqN,
    h q hq hqN hqB hs, zero_smul]

#print axioms plus_selectPair
#print axioms false_of_normalized_inertKernel
#print axioms exists_inert_nonzero

end

end Paper60.OggPort.RealTwist

namespace Paper60.OggPort

/-- The positive-discriminant exclusion for every intermediate curve. -/
theorem excludeRealTwists {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    ExcludeRealTwists Δ := by
  intro L hL _ ε g hg _ d hd hd₁ B
  exact RealTwist.exists_inert_nonzero hg.isEigenformWith hd hd₁ B

#print axioms Paper60.OggPort.excludeRealTwists

end Paper60.OggPort
