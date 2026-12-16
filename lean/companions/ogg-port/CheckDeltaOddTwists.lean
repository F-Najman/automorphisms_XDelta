import Paper60.SectionSeven.MediumTrace
import Paper60.SectionSeven.ResidualMatrix

/-! # Quadratic twists of the level-15 eta product at 11

The twists by 5, −3 and −15, together with the original form (D = 1),
give large eigenspaces even when several twists have the same eigenvalue.
We check independence of the degeneracy images on a few coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

namespace Paper60.OggPort.Scan.DeltaOdd

open CongruenceSubgroup UpperHalfPlane TauCeti HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork
open Hecke510 (coeffLin coeffLin_apply)
open Hecke720
open Paper60.SectionSeven.Residual
open scoped ModularForm Matrix

variable {N : ℕ} [NeZero N]

def twistQ (D : ℤ) (n : ℕ) : ℤ := kroneckerSym D n * CM540.jet15.getD n 0

private theorem twist15 (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) (hne : D ≠ 0)
    (hNL : 15 * D.natAbs ∣ N) (hML : D.natAbs * D.natAbs ∣ N) (hp : Nat.Coprime 11 N) :
    ∃ f : SH (Gamma0 N),
      heckeGamma0 N 11 f = (((kroneckerSym D 11 * (-4) : ℤ) : ℂ)) • f ∧
      ∀ n < 117, coeffLin N n f = (twistQ D n : ℂ) := by
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hne⟩
  let χ := kroneckerChar ℂ D hD hne
  have hχ (n : ℕ) : χ (n : ZMod D.natAbs) = (kroneckerSym D n : ℂ) :=
    kroneckerChar_natCast _ _ n
  let E := resH (Gamma1_le_Gamma0 15) CM540.E15
  have hE : E ∈ cuspFormCharSpace 2 1 := by
    apply (mem_cuspFormCharSpace_one_iff_diamondOpCusp E).mpr
    intro d
    exact Hecke510.diamond_gamma0 d CM540.E15
  let F : S1 N := CuspForm.twist χ hNL hML E
  have hF : F ∈ cuspFormCharSpace 2 1 := by
    have hsquare : (χ.toUnitHom.comp (ZMod.unitsMap (dvd_of_mul_left_dvd hML))) ^ 2 = 1 := by
      ext u
      let v := ZMod.unitsMap (dvd_of_mul_left_dvd hML) u
      have h : χ (v : ZMod _) ^ 2 = 1 := by
        rcases kroneckerChar_isQuadratic (R := ℂ) hD hne (v : ZMod _) with h | h | h
        · exact absurd h (v.isUnit.map χ).ne_zero
        · rw [show χ _ = 1 from h, one_pow]
        · rw [show χ _ = -1 from h]
          norm_num
      simpa only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
        Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom, v] using h
    have h := CuspForm.twist_mem_cuspFormCharSpace χ hNL hML hE
    have hone : (1 : (ZMod N)ˣ →* ℂˣ) * 1 = 1 := by
      ext u
      simp
    rw [MonoidHom.one_comp, hsquare, hone] at h
    exact h
  obtain ⟨f, hf⟩ := (mem_range_resH_iff (Gamma1_le_Gamma0 N) le_rfl F).mpr
    (fun b _ ↦ (mem_cuspFormCharSpace_one_iff_diamondOpCusp F).mp hF _)
  refine ⟨f, ?_, ?_⟩
  · have hTE : heckeTCuspNat 2 11 E = (-4 : ℂ) • E := by
      change heckeTCuspNat 2 11 (resH (Gamma1_le_Gamma0 15) CM540.E15) = _
      rw [← resH_heckeH (Gamma1_le_Gamma0 15) le_rfl 11 CM540.E15]
      change resH (Gamma1_le_Gamma0 15) (heckeGamma0 15 11 CM540.E15) = _
      rw [CM540.T11_E15, map_smul]
    have hTF := CuspForm.heckeTCuspNat_twist_eq_smul χ hNL hML hE
      (p := 11) (by decide) hp hTE
    rw [hχ] at hTF
    apply resH_injective (Gamma1_le_Gamma0 N)
    rw [resH_heckeH, map_smul, hf]
    push_cast
    exact hTF
  · intro n hn
    rw [coeffLin_apply, ← coe_resH (Gamma1_le_Gamma0 N) f, hf]
    dsimp only [F]
    rw [CuspForm.qExpansion_twist_coeff, hχ, twistQ, Int.cast_mul]
    exact congrArg (_ * ·) (CM540.coeff_E15 hn)

def good (N : ℕ) (a D : ℤ) (d : ℕ) : Prop :=
  (D % 4 = 0 ∨ D % 4 = 1) ∧ D ≠ 0 ∧ D.natAbs ∣ 15 ∧ d ≠ 0 ∧
    d * (15 * D.natAbs) ∣ N ∧ kroneckerSym D 11 * (-4) = a

instance (N : ℕ) (a D : ℤ) (d : ℕ) : Decidable (good N a D d) := by
  unfold good
  infer_instance

def raisedQ (D : ℤ) (d n : ℕ) : ℤ := if d ∣ n then twistQ D (n / d) else 0

private theorem raised15 (hp : Nat.Coprime 11 N) (a D : ℤ) (d : ℕ) (hg : good N a D d) :
    ∃ f : SH (Gamma0 N), f ∈ eigenW N 11 (a : ℂ) ∧
      ∀ n < 117, coeffLin N n f = (raisedQ D d n : ℂ) := by
  obtain ⟨hD, hne, h15, hd, hdiv, rfl⟩ := hg
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hne⟩
  let : NeZero d := ⟨hd⟩
  obtain ⟨f, hf, hq⟩ := twist15 D hD hne (dvd_refl _)
    (mul_dvd_mul_right h15 _) (hp.coprime_dvd_right (dvd_of_mul_left_dvd hdiv))
  refine ⟨V d hdiv f, ?_, ?_⟩
  · rw [mem_eigenW, hecke_V _ _ (by decide) hp, hf, map_smul]
  · intro n hn
    exact coeff_V_of hdiv f (twistQ D) (hq _ ((Nat.div_le_self n d).trans_lt hn))

theorem rank {s : ℕ} (a : ℤ) (hp : Nat.Coprime 11 N)
    (params : Fin s → ℤ × ℕ) (hg : ∀ i, good N a (params i).1 (params i).2)
    (degrees : Fin s → ℕ) (hd : ∀ i, degrees i < 117)
    (W : Matrix (Fin s) (Fin s) ℤ)
    (hw : ∀ i j, (∑ k, W i k * raisedQ (params j).1 (params j).2 (degrees k)) =
      if i = j then 2 else 0) :
    s ≤ Module.finrank ℂ (eigenW N 11 (a : ℂ)) := by
  choose f hf hq using fun i ↦ raised15 hp a _ _ (hg i)
  have he := independent_of_coeff f degrees
    (fun j k ↦ raisedQ (params j).1 (params j).2 (degrees k))
    (fun i k ↦ hq i _ (hd k)) W (c := 2) (by decide) hw
  let w : Fin s → eigenW N 11 (a : ℂ) := fun i ↦ ⟨_, hf i⟩
  have hi : LinearIndependent ℂ w := LinearIndependent.of_comp (v := w)
    (eigenW N 11 (a : ℂ)).subtype he
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  simpa using hi.fintype_card_le_finrank

#print axioms rank

end Paper60.OggPort.Scan.DeltaOdd
