import CheckClassicalCMTrace
import CheckFullNormStrong

/-! # The sum of the two classical norms

The arithmetic trace counts each old copy twice. Its two evaluations
give the sum over all primitive packets and the trace on cusp forms.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open IndependentWork.HeckeInclusion TauCeti Paper60.Hecke
open scoped Classical TensorProduct

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
local notation "K" => PadicAlgCl ℓ
local notation "I" => IntermediateTateEigencharacters N Δ ∅ ℓ K
local notation "t" => (Sum.inl ⟨ℓ, Fact.out, hg, Set.notMem_empty _⟩ : GoodHeckeGen N ∅)
local instance : Finite I := finite_intermediateTateEigencharacters
local instance : Fintype I := Fintype.ofFinite _

/-- At each prime away from the level the CM and non-CM sums partition
the full squared Hecke norm, including the oldform multiplicities. -/
theorem classicalNorms_sum :
    classicalNonCMNorm Δ ℓ + classicalCMNorm Δ ℓ =
      (LinearMap.trace ℂ (SH (gammaDelta N Δ))
        (sumSqOp (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ
          ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg))).re := by
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex ℓ K
  obtain ⟨P, hP⟩ := exists_packets_common_embedding Δ τ
  obtain ⟨hn, hc⟩ := classicalNorms_eq_packetNorms P hg ℓ hg τ hP
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : Σ a : I, Fin (P a).copies => (P i.1).HasQuadraticSelfTwist)
    (fun i => ‖τ (i.1.val t)‖ ^ 2)
  have he := heckeNorm_trace_eq_sumSqOp N Δ ℓ K ℓ hg τ.toRingHom
  rw [heckeNorm_trace_all P ℓ hg (Set.notMem_empty _)
    (continuous_padicInt_algebraMap_padicAlgCl ℓ) (fun a => (P a).irreducible hg),
    map_mul, map_ofNat, map_sum] at he
  have hr := congrArg Complex.re (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he)
  simp only [packetNorm_eq_norm_sq, Complex.re_sum, Complex.ofReal_re] at hr
  rw [← hn, ← hc, add_comm, hsplit]
  exact hr

#print axioms classicalNorms_sum

end
end Paper60.OggPort
