import Paper60.CharacterHeckeWork.CMNext.SquarefreeTwist
import Paper60.CMBridgeWork.DimensionBridge.Result
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character

/-! The CM subspace of weight-two cusp forms with trivial nebentypus vanishes at
each squarefree level. -/

namespace Paper60.CharacterHeckeWork.CMNext

open UpperHalfPlane HeckeRing.GL2 TauCeti TauCeti.Multiquadratic
open Paper60.CMBridgeWork.DimensionBridge

/-- A trivial-nebentypus weight-two newform of squarefree level has no CM by any
negative fundamental discriminant. -/
theorem not_hasCMBy_of_squarefree {N D : ℕ} [NeZero N]
    (f : Newform N 2) (hχ : f.χ = 1) (hN : Squarefree N)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) : ¬ HasCMBy f D := by
  intro hcm
  let m := (-(D : ℤ)).natAbs
  have hmD : m = D := by simp [m]
  have hm : 1 < m := by
    have hD₀ := hD.ne_zero
    have hD₁ : D ≠ 1 := by
      rintro rfl
      have h := hD.1
      norm_num at h
    rw [hmD]
    omega
  letI : NeZero m := ⟨by omega⟩
  let χ := fundamentalDiscriminantChar (-(D : ℤ)) hD
  let ψ : DirichletCharacter ℂ m := χ.ringHomComp (Int.castRingHom ℂ)
  have hψ : ψ.IsPrimitive :=
    (DirichletCharacter.isPrimitive_ringHomComp_iff χ (Int.castRingHom ℂ) Int.cast_injective).mpr
      (isPrimitive_fundamentalDiscriminantChar hD)
  have hψsq : ψ ^ 2 = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply u.isUnit]
    change ((χ (u : ZMod m) : ℤ) : ℂ) ^ 2 = 1
    have h := DFunLike.congr_fun (fundamentalDiscriminantChar_isQuadratic hD).sq_eq_one
      (u : ZMod m)
    rw [MulChar.pow_apply_coe, MulChar.one_apply u.isUnit] at h
    exact_mod_cast h
  refine not_forall_good_prime_eq_quadratic_twist f hχ hN hm ψ hψ hψsq
    (fun p hp hpN hpm ↦ ?_)
  have hchar_eq : χ (p : ZMod m) = kroneckerSym (-(D : ℤ)) p := by
    simpa [χ] using fundamentalDiscriminantChar_intCast hD (p : ℤ)
  rcases fundamentalDiscriminantChar_isQuadratic hD (p : ZMod m) with he | he | he
  · have hnot := (ZMod.unitOfCoprime p hpm).isUnit.map χ
    exact (hnot.ne_zero he).elim
  · have hp1 : ψ (p : ZMod m) = 1 := by
      change ((χ (p : ZMod m) : ℤ) : ℂ) = 1
      rw [he, Int.cast_one]
    rw [hp1, one_mul]
  · have hz := hcm p hp (hp.coprime_iff_not_dvd.mp hpN) (hchar_eq.symm.trans he)
    have hcoeff : (qExpansion 1 f.toCuspForm).coeff p = f.eigenvalue ⟨p, hp.pos⟩ hpN :=
      f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN
    rw [← hcoeff, hz, mul_zero]

theorem cmIndex_eq_empty_of_squarefree (N : ℕ) [NeZero N] (hN : Squarefree N) :
    cmIndex N 1 = ∅ := by
  ext ⟨⟨⟨M, d⟩, hdM⟩, g⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hind, D, hD, hcm⟩
  have hMN : (M : ℕ) ∣ N := dvd_of_mul_left_dvd hdM
  have hχ : g.χ = 1 := by
    apply (MonoidHom.cancel_right (ZMod.unitsMap_surjective hMN)).mp
    rw [MonoidHom.one_comp]
    exact hind
  exact not_hasCMBy_of_squarefree g hχ (hN.squarefree_of_dvd hMN) hD hcm

theorem cmSubspace_eq_bot_of_squarefree (N : ℕ) [NeZero N] (hN : Squarefree N) :
    cmSubspace N 1 = ⊥ := by
  rw [cmSubspace, cmIndex_eq_empty_of_squarefree N hN, Set.image_empty, Submodule.span_empty]

theorem finrank_cmSubspace_eq_zero_of_squarefree (N : ℕ) [NeZero N] (hN : Squarefree N) :
    Module.finrank ℂ (cmSubspace N 1) = 0 := by
  rw [cmSubspace_eq_bot_of_squarefree N hN, finrank_bot]

theorem finrank_cmSubspace_510 : Module.finrank ℂ (cmSubspace 510 1) = 0 :=
  finrank_cmSubspace_eq_zero_of_squarefree 510 (by decide +kernel)

theorem finrank_cmSubspace_570 : Module.finrank ℂ (cmSubspace 570 1) = 0 :=
  finrank_cmSubspace_eq_zero_of_squarefree 570 (by decide +kernel)

end Paper60.CharacterHeckeWork.CMNext
