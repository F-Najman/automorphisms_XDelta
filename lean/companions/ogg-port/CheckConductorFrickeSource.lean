import CheckConductorFrickeMatrix
import CheckConductorLocalizePrimitive

/-! Fricke transform of a weight-two twist by a primitive character of prime-power
conductor larger than the corresponding prime part of the level. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.OggPort.Conductor

open TauCeti HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane Matrix.GeneralLinearGroup
open scoped ZMod ModularForm MatrixGroups TauCeti.ExactDivisor BigOperators

noncomputable section

variable {N Q m : ℕ} [NeZero N] [NeZero m]

private def gaussFactor (ψ : DirichletCharacter ℂ m) : ℂ :=
  (m : ℂ)⁻¹ * (ψ⁻¹ (-1) * gaussSum ψ ZMod.stdAddChar)

private lemma norm_gaussFactor (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) :
    ‖gaussFactor ψ‖ = (m : ℝ)⁻¹ * Real.sqrt m := by
  have hn : ‖ψ⁻¹ (-1)‖ = 1 := by
    simp
  rw [gaussFactor, norm_mul, norm_mul, hn, norm_inv, Complex.norm_natCast,
    DirichletCharacter.norm_gaussSum_stdAddChar hψ, one_mul]

omit [NeZero N] in
private theorem coe_twist_sum {L : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive)
    (hNm : N * m ∣ L) (hmm : m * m ∣ L) :
    ⇑(CuspForm.twist ψ hNm hmm f) =
      gaussFactor ψ • ∑ u : (ZMod m)ˣ, ψ⁻¹ u • (⇑f ∣[(2 : ℤ)] unitShift u) := by
  have hF (a : ZMod m) : 𝓕 ψ a = (ψ⁻¹ (-1) * gaussSum ψ ZMod.stdAddChar) * ψ⁻¹ a := by
    rw [hψ.fourierTransform_eq_inv_mul_gaussSum, ← neg_one_mul, map_mul]
    ring
  ext τ
  simp only [CuspForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    unitShift, gaussFactor, ModularForm.slash_upperRightHom_apply]
  simp_rw [hF, mul_assoc]
  simp_rw [← Finset.mul_sum]
  rw [(ψ⁻¹).sum_mul_eq_sum_units]

omit [NeZero N] in
private theorem fricke_reindex [NeZero Q]
    (f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (ψ θ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hρ : (ψ * θ).IsPrimitive)
    (hNm : N * m ∣ Q * m * m) (hmm : m * m ∣ Q * m * m)
    (v : (ZMod m)ˣ)
    (hg : ∀ u : (ZMod m)ˣ,
      ((⇑f ∣[(2 : ℤ)] unitShift u) ∣[(2 : ℤ)] frickeGL ℝ (Q * m * m)) =
        θ (↑(u⁻¹) : ZMod m) • (⇑g ∣[(2 : ℤ)] unitShift (v * u⁻¹))) :
    gaussFactor ((ψ * θ)⁻¹) • frickeOperatorCusp 2 (CuspForm.twist ψ hNm hmm f) =
      gaussFactor ψ • ((ψ * θ) (↑(v⁻¹) : ZMod m) • CuspForm.twist ((ψ * θ)⁻¹ : DirichletCharacter ℂ m) hNm hmm g) := by
  apply DFunLike.coe_injective
  let w := frickeGL ℝ (Q * m * m)
  have hsmul (c : ℂ) (G : ℍ → ℂ) : (c • G) ∣[(2 : ℤ)] w = c • (G ∣[(2 : ℤ)] w) :=
    ModularForm.smul_slash_of_det_pos 2 val_det_frickeGL_pos G c
  rw [FunLike.coe_smul, coe_frickeOperatorCusp, FunLike.coe_smul, FunLike.coe_smul,
    coe_twist_sum f ψ hψ, coe_twist_sum g _ hρ.inv, inv_inv, hsmul, SlashAction.sum_slash,
    smul_comm _ (gaussFactor (ψ * θ)⁻¹), smul_comm _ (gaussFactor (ψ * θ)⁻¹)]
  congr 2
  rw [Finset.smul_sum]
  let e : (ZMod m)ˣ ≃ (ZMod m)ˣ := (Equiv.inv _).trans (Equiv.mulLeft v)
  refine Fintype.sum_equiv e _ _ fun u ↦ ?_
  rw [hsmul, hg, smul_smul, smul_smul, show e u = v * u⁻¹ from rfl, ← map_mul,
      ← Units.val_mul, inv_mul_cancel_left, MulChar.mul_apply, MulChar.inv_apply, Ring.inverse_unit]

/-- The first coefficient of the Fricke transform of the coefficientwise twist
is nonzero when the primitive twisting conductor exceeds the prime part of the level.
For a twisting prime away from the level its absolute value is one. -/
theorem fricke_coeff_one_twist {q r : ℕ} [NeZero Q] (f : Newform N 2)
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hq : q.Prime) (hm : m = q ^ r)
    (hQ : Q ∥ N) (hQm : Q.Coprime m) (hs : N / Q ∣ m) (hne : N / Q ≠ m)
    (hN : N ∣ Q * m) :
    let hNm : N * m ∣ Q * m * m := Nat.mul_dvd_mul_right hN m
    let hmm : m * m ∣ Q * m * m := ⟨Q, by ring⟩
    let F := CuspForm.twist ψ hNm hmm f.toCuspForm
    let z := (qExpansion 1 (frickeOperatorCusp 2 F)).coeff 1
    z ≠ 0 ∧ (Q = N → ‖z‖ = 1) := by
  intro hNm hmm F z
  let θ := DirichletCharacter.changeLevel hs (complementCharacter f hQ)
  have hρ : (ψ * θ).IsPrimitive :=
    primitive_mul_changeLevel ψ (complementCharacter f hQ) hψ hq hm hs hne
  obtain ⟨g, v, hg, hgn, htrans⟩ := exists_fricke_translations f hQ hQm hs hN
  have he := fricke_reindex f.toCuspForm g ψ θ hψ hρ hNm hmm v htrans
  let ℓ := CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map (Q * m * m)) 2 1
  have hc := congrArg ℓ he
  rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hc
  change gaussFactor (ψ * θ)⁻¹ * z =
    gaussFactor ψ * ((ψ * θ) (↑(v⁻¹) : ZMod m) *
      (qExpansion 1 (CuspForm.twist ((ψ * θ)⁻¹ : DirichletCharacter ℂ m) hNm hmm g)).coeff 1) at hc
  rw [CuspForm.qExpansion_twist_coeff, Nat.cast_one, map_one, one_mul] at hc
  have hn := congrArg norm hc
  rw [norm_mul, norm_mul, norm_mul, norm_gaussFactor _ hρ.inv, norm_gaussFactor _ hψ,
    DirichletCharacter.unit_norm_eq_one, one_mul] at hn
  have hpos : 0 < (m : ℝ)⁻¹ * Real.sqrt m := by
    have := NeZero.pos m
    positivity
  have heq : ‖z‖ = ‖(qExpansion 1 g).coeff 1‖ := mul_left_cancel₀ hpos.ne' hn
  exact ⟨norm_ne_zero_iff.mp (heq ▸ norm_ne_zero_iff.mpr hg), fun h ↦ heq.trans (hgn h)⟩

#print axioms fricke_coeff_one_twist

end
end Paper60.OggPort.Conductor
