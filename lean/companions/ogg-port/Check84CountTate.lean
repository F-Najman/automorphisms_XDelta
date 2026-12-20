import CheckReductionTateFrobenius
import CheckSpecialTateFaithful

/-! # Integral traces and torsion traces

Project a basis of the integral Tate module to each torsion group.
The coordinate map is onto, and cardinalities give injectivity, so
the action matrices agree after reduction modulo every prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Paper60.Specialization
open AlgebraicCurve ModularCurve

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
local notation "J" => Pic0 K F
local notation "M" => TateModule p J

theorem trace_mod_torsion {r : ℕ}
    (b : Module.Basis (Fin r) ℤ_[p] M)
    (n : ℕ) (hc : Nat.card (Pic0.torsion K F (p ^ n)) = (p ^ n) ^ r)
    (hs : ∀ z : J, ((p ^ n : ℕ) : ℤ) • z = 0 → ∃ x : M, (x : ℕ → J) n = z)
    (f : Module.End ℤ_[p] M) (g : Module.End (ZMod (p ^ n)) ↥(Pic0.torsion K F (p ^ n)))
    (hfg : ∀ x : M, (g ⟨(x : ℕ → J) n, TateModule.torsion x n⟩ : J) = (f x : ℕ → J) n) :
    PadicInt.toZModPow n (LinearMap.trace ℤ_[p] M f) =
      LinearMap.trace (ZMod (p ^ n)) _ g := by
  let V := Pic0.torsion K F (p ^ n)
  let π : M →+ V := (TateModule.proj p J n).codRestrict V (TateModule.proj_mem_torsionBy n)
  let w := fun i => π (b i)
  let L := Fintype.linearCombination (ZMod (p ^ n)) w
  let coords := fun x : M => fun i => PadicInt.toZModPow n (b.repr x i)
  have he (x : M) : L (coords x) = π x := by
    have hh (i : Fin r) : coords x i • w i = π (b.repr x i • b i) := by
      unfold coords
      rw [TateModule.toZModPow_eq_appr, Nat.cast_smul_eq_nsmul]
      apply Subtype.ext
      change ((b.repr x i).appr n) • ((b i : ℕ → J) n) = ((b.repr x i • b i : M) : ℕ → J) n
      rw [TateModule.smul_apply, natCast_zsmul]
    unfold L
    rw [Fintype.linearCombination_apply]
    simp_rw [hh]
    rw [← map_sum, b.sum_repr]
  have hb : Function.Bijective L := by
    refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
    · intro v
      obtain ⟨x, hx⟩ := hs v v.property
      exact ⟨coords x, (he x).trans (Subtype.ext hx)⟩
    · rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, hc]
  let e := LinearEquiv.ofBijective L hb
  let c := (Pi.basisFun (ZMod (p ^ n)) (Fin r)).map e
  have he' (i : Fin r) : c i = π (b i) := by
    change L ((Pi.basisFun _ _) i) = _
    simp [L, Fintype.linearCombination_apply, Pi.basisFun_apply, Pi.single_apply, w]
  have hrep (i : Fin r) : c.repr (g (c i)) i = coords (f (b i)) i := by
    rw [he', show g (π (b i)) = π (f (b i)) from Subtype.ext (hfg _), ← he]
    change (Pi.basisFun _ _).repr (e.symm (e (coords (f (b i))))) i = _
    rw [e.symm_apply_apply, Pi.basisFun_repr]
  rw [LinearMap.trace_eq_matrix_trace _ b, LinearMap.trace_eq_matrix_trace _ c]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, LinearMap.toMatrix_apply, hrep]
  rfl

end
end Paper60.Specialization
#print axioms Paper60.Specialization.trace_mod_torsion
