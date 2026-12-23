import Check84CountBase
import Check84CountTate
import Theorems.Thm_TateModule_nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow
import Theorems.Thm_AlgebraicCurve_Pic0_trace_pow_torsion_eq_of_pushforwardAlong

/-! # A point count from the good-prime Galois action

Use the finite-field model of the Laurent field and the trace formula on
all prime-power torsion groups. The reduction equivalence identifies the
resulting rational trace with that on the characteristic-zero Jacobian. -/

namespace Paper60.Specialization
open AlgebraicCurve ModularCurve IsLocalRing
open scoped MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

section Special
variable (K : Type) [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    (Γ : Subgroup SL(2, ℤ))
local notation "X" => qExpFunctionFieldC K Γ
local notation "J" => Pic0 K X
local notation "Fr" => qExpArithFrobC ℓ K Γ
local notation "G" => SemilinearAut K X

theorem special_frobenius_point_count (hF : TauCeti.IsFunctionField K X)
    (p : ℕ) [Fact p.Prime] (hp : (p : K) ≠ 0) :
    LinearMap.trace ℚ_[p] _ (rationalGaloisRep p J G Fr) =
      (ℓ : ℚ_[p]) + 1 - (Nat.card {v : Place K X // Fr • v = v} : ℚ_[p]) := by
  let V := TateModule p J
  let T := TateModule.rep p J G Fr
  have hc := abelJacobiCard_genusFF_qExpFunctionFieldC K Γ hF p hp
  have hcard (n : ℕ) :
      Nat.card (Submodule.torsionBy ℤ J ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ (2 * genusFF K X) := by
    rw [← pow_mul, Nat.mul_comm n]
    exact hc n
  obtain ⟨⟨b⟩, hs⟩ :=
    TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow p J _ hcard
  have : Module.Free ℤ_[p] V := Module.Free.of_basis b
  have : Module.Finite ℤ_[p] V := Module.Finite.of_basis b
  change LinearMap.trace ℚ_[p] _ (T.baseChange ℚ_[p]) = _
  rw [LinearMap.trace_baseChange]
  suffices hh : LinearMap.trace ℤ_[p] V T =
      (ℓ : ℤ_[p]) + 1 - (Nat.card {v : Place K X // Fr • v = v} : ℤ_[p]) by
    rw [hh, map_sub, map_add, map_one, map_natCast, map_natCast]
  have : IsCurveOver K X := by
    obtain ⟨x, ht, _⟩ := hF
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  let F₀ := qExpFunctionFieldC (ZMod ℓ) Γ
  let : Algebra F₀ X := (Count.baseChange (Count.cst K ℓ) Γ).toAlgebra
  obtain ⟨h0,hfg,hgen,hφ⟩ := Count.finite_model (p := ℓ) K Γ hF
  obtain ⟨⟨_,hfin,hFI,hN⟩,_⟩ :=
    qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental (ℓ := ℓ) K Γ hF
  let φ := qExpFrobeniusModL K Γ ℓ
  have hφi := qExpFrobeniusModL_isIntegral K Γ ℓ
  have he : Place.restrictAlong φ hφi = fun v => Fr • v :=
    funext (qExpFrobeniusPlaceModL_eq_qExpArithFrobC_smul ℓ K Γ)
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  by_cases hn : n = 0
  · subst n
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  let W := Pic0.torsion K X (p ^ n)
  let t := qExpFrobeniusPushforwardModL K Γ ℓ
  let g : Module.End (ZMod (p ^ n)) ↥W := AddMonoidHom.toZModLinearMap _
    ((t.comp W.subtype).codRestrict W (fun z => Pic0.mem_torsion.mpr (by
      change ((p ^ n : ℕ) : ℤ) • t z = 0
      rw [← map_zsmul, Pic0.mem_torsion.mp z.property, map_zero])))
  have ht (x : V) :
      (g ⟨(x : ℕ → J) n, TateModule.torsion x n⟩ : J) = (T x : ℕ → J) n :=
    qExpFrobeniusPushforwardModL_eq_qExpArithFrobC_smul K ℓ Γ hF _
  have h := Pic0.trace_pow_torsion_eq_of_pushforwardAlong
    (ZMod ℓ) K F₀ X hfg hgen φ hφi hφ p hp n (Nat.pos_of_ne_zero hn)
    g (fun D _ => qExpFrobeniusPushforwardModL_mk hfin hFI hN D) 1 (by decide)
  rw [pow_one, pow_one, Function.iterate_one, he, Nat.card_zmod] at h
  rw [trace_mod_torsion p b n (hcard n) (hs n) T g ht, h, map_sub, map_add, map_natCast,
    map_one, map_natCast]
  rfl

end Special

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => ℚbar ≃ₐ[ℚ] ℚbar
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N)
  (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
  [CharP (ResidueField A) ℓ] [IsAlgClosed (ResidueField A)]
  (p : ℕ) [Fact p.Prime] (hpℓ : p ≠ ℓ)
  (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ)
local notation "Γ" => CohCarrier.GammaH N Δ
local notation "k" => ResidueField A
local notation "Fs" => qExpFunctionFieldC k Γ
local notation "Fr" => qExpArithFrobC ℓ k Γ

include hℓ hA hpℓ hσ in
theorem frobenius_point_count :
    LinearMap.trace ℚ_[p] _ (rationalGaloisRep p (JH N Δ) Gal σ) =
      (ℓ : ℚ_[p]) + 1 - (Nat.card {v : Place k Fs // Fr • v = v} : ℚ_[p]) := by
  let e := reductionRationalTateEquiv N Δ hℓ A hA p hpℓ
  have he : e.conj (rationalGaloisRep p (JH N Δ) Gal σ) =
      rationalGaloisRep p (Pic0 k Fs) (SemilinearAut k Fs) Fr := by
    refine LinearMap.ext fun x => ?_
    change e (rationalGaloisRep p (JH N Δ) Gal σ (e.symm x)) = _
    rw [show e = reductionRationalTateEquiv N Δ hℓ A hA p hpℓ from rfl,
      reductionRationalTateEquiv_frobenius N Δ hℓ A hA p hpℓ σ hσ, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.trace_conj' _ e, he]
  obtain ⟨hx,_⟩ := exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd N Δ hℓ A hA
  exact special_frobenius_point_count k Γ hx p
    (mt (CharP.cast_eq_zero_iff k ℓ p).mp
      (fun h => hpℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mp h).symm))

end
end Paper60.Specialization

#print axioms Paper60.Specialization.frobenius_point_count
