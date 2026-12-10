import Paper60.CMBridgeWork.DimensionBridge.Result
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient

/-! # Stage CMInertKernel (parent C09): CM forms are killed by inert good Hecke operators

For a newform `g` of level `M ∣ N` with CM by `ℚ(√-D)` (`HasCMBy g D`: `a_p(g) = 0` at good
inert primes), and a prime `q ∤ N` inert in `ℚ(√-D)`, every degeneracy image `V_d g` satisfies
`T_q (V_d g) = λ_q(g) V_d g = a_q(g) V_d g = 0`. Hence the whole CM-by-`D` span lies in
`ker T_q` on `S₂(Γ₁(N))`. See `HANDOFF.md`. -/

namespace Paper60.CharacterHeckeWork.CMInertKernel

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2 _root_.CuspForm
open Paper60.CMBridgeWork.DimensionBridge
open scoped MatrixGroups ModularForm

noncomputable section

/-- The eigenvalue of a CM newform at a good inert prime vanishes (eigenvalue = coefficient, by
normalisation, and `HasCMBy`). -/
theorem eigenvalue_eq_zero_of_hasCMBy {M : ℕ} [NeZero M] (g : Newform M 2) {D q : ℕ}
    (hcm : HasCMBy g D) (hq : q.Prime) (hqM : Nat.Coprime q M)
    (hinert : kroneckerSym (-(D : ℤ)) q = -1) :
    g.eigenvalue ⟨q, hq.pos⟩ hqM = 0 := by
  rw [← g.qExpansion_coeff_eq_eigenvalue ⟨q, hq.pos⟩ hqM]
  exact hcm q hq (fun h ↦ hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hqM h)) hinert

/-- Each degeneracy image `V_d g` of a newform with CM by `ℚ(√-D)` is killed by `T_q` for a
prime `q ∤ N` inert in `ℚ(√-D)`. Any character. -/
theorem lrForm_mem_ker (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D q : ℕ)
    (hq : q.Prime ∧ Nat.Coprime q N) (hinert : kroneckerSym (-(D : ℤ)) q = -1)
    (x : LRIndex N 2) (hx : x ∈ cmIndexBy N χ D) :
    lrForm N 2 x ∈ LinearMap.ker (lrEndFamily N 2 (Sum.inr ⟨q, hq⟩)) := by
  rw [LinearMap.mem_ker]
  show heckeTCuspNat 2 q (_hn := ⟨hq.1.ne_zero⟩) (lrForm N 2 x) = 0
  rw [lrForm, x.2.heckeTCuspNat_levelRaise_eq_eigenvalue_smul x.1.property hq.1 hq.2]
  exact smul_eq_zero.mpr (Or.inl (eigenvalue_eq_zero_of_hasCMBy x.2 hx.2 hq.1 _ hinert))

/-- **Fixed-field containment, any character**: `S₂(N, χ)^{CM by D} ⊆ ker T_q`. -/
theorem cmSubspaceBy_le_ker (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D q : ℕ)
    (hq : q.Prime ∧ Nat.Coprime q N) (hinert : kroneckerSym (-(D : ℤ)) q = -1) :
    cmSubspaceBy N χ D ≤ LinearMap.ker (lrEndFamily N 2 (Sum.inr ⟨q, hq⟩)) :=
  Submodule.span_le.mpr (by
    rintro _ ⟨x, hx, rfl⟩
    exact lrForm_mem_ker N χ D q hq hinert x hx)

/-- **Joint kernel version** for a finite set `Q` of good inert primes: the CM-by-`D` span lies in
the intersection of the kernels of the `T_q`, `q ∈ Q`. -/
theorem cmSubspaceBy_le_iInf_ker (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ)
    (Q : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q N})
    (hQ : ∀ q ∈ Q, kroneckerSym (-(D : ℤ)) q.val = -1) :
    cmSubspaceBy N χ D ≤ ⨅ q ∈ Q, LinearMap.ker (lrEndFamily N 2 (Sum.inr q)) := by
  refine le_iInf₂ fun q hq ↦ ?_
  exact cmSubspaceBy_le_ker N χ D q.val q.property (hQ q hq)

/-- Joint kernel version, intersected with the actual space `S₂(N, χ)`. -/
theorem cmSubspaceBy_le_actualSpace_inf_iInf_ker (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (D : ℕ) (Q : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q N})
    (hQ : ∀ q ∈ Q, kroneckerSym (-(D : ℤ)) q.val = -1) :
    cmSubspaceBy N χ D ≤
      actualSpace N χ ⊓ ⨅ q ∈ Q, LinearMap.ker (lrEndFamily N 2 (Sum.inr q)) :=
  le_inf (cmSubspaceBy_le_actualSpace χ D) (cmSubspaceBy_le_iInf_ker N χ D Q hQ)

/-- Dimension consequence: `dim S₂(N, χ)^{CM by D} ≤ dim (S₂(N, χ) ∩ ⋂_{q ∈ Q} ker T_q)`. -/
theorem finrank_cmSubspaceBy_le_finrank_ker (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (D : ℕ) (Q : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q N})
    (hQ : ∀ q ∈ Q, kroneckerSym (-(D : ℤ)) q.val = -1) :
    Module.finrank ℂ (cmSubspaceBy N χ D) ≤
      Module.finrank ℂ (actualSpace N χ ⊓
        ⨅ q ∈ Q, LinearMap.ker (lrEndFamily N 2 (Sum.inr q)) : Submodule ℂ _) :=
  Submodule.finrank_mono (cmSubspaceBy_le_actualSpace_inf_iInf_ker N χ D Q hQ)

/-- **Stage endpoint** (exact type from `stages.json`). -/
theorem result :
    ∀ (N : ℕ) [NeZero N] (D q : ℕ) (hq : q.Prime ∧ Nat.Coprime q N),
      TauCeti.kroneckerSym (-(D : ℤ)) q = -1 →
        Paper60.CMBridgeWork.DimensionBridge.cmSubspaceBy N 1 D ≤
          LinearMap.ker (Paper60.CMBridgeWork.DimensionBridge.lrEndFamily N 2
            (Sum.inr ⟨q, hq⟩)) :=
  fun N _ D q hq hinert ↦ cmSubspaceBy_le_ker N 1 D q hq hinert

end

end Paper60.CharacterHeckeWork.CMInertKernel
