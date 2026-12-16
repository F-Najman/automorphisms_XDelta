import CheckDeltaAdjusted
import Paper60.CharacterHeckeWork.ConductorLocal.Result

/-! # Local type codes from the conductors of χ and χ² -/

set_option autoImplicit false
namespace Paper60.OggPort.Scan
open CMBridgeWork.EvenCharacterTypes

private theorem code_two {e : ℕ} (ψ : DirichletCharacter ℂ (2 ^ e)) :
    localCode 2 e ψ / 2 = cexp 2 ψ - 2 ∧
    (cexp 2 ψ = 0 → localCode 2 e ψ = 0) ∧
    (cexp 2 ψ = 2 → localCode 2 e ψ = 1) := by
  have hu := uOf_le ψ
  have h := cexp_condTwo _ (twisted_even ψ) _ hu (two_le_of_uOf ψ)
  rw [← eq_twisted_mul] at h
  rw [localCode_two]
  unfold CMScanSpec.condTwo at h
  split at h <;> omega

/-- At prime level the value on one generator determines the character. -/
private theorem unique_quad {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (φ : DirichletCharacter ℂ p) (hne : φ ≠ 1) (hs : φ * φ = 1) : φ = quad0 p := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have he (χ η : DirichletCharacter ℂ p) (h : χ g = η g) : χ = η := by
    ext x
    obtain ⟨k, rfl⟩ := hg x
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow, h]
  have hv (χ : DirichletCharacter ℂ p) (hn : χ ≠ 1) (hh : χ * χ = 1) : χ g = -1 := by
    have h := congrArg (fun η : DirichletCharacter ℂ p => η (g : ZMod p)) hh
    simp only [MulChar.mul_apply, MulChar.one_apply_coe] at h
    exact (mul_self_eq_one_iff.mp h).resolve_left fun h' =>
      hn (he _ _ (by rw [h', MulChar.one_apply_coe]))
  exact he _ _ ((hv φ hne hs).trans (hv _ (quad0_ne_one hp2) quad0_mul_self).symm)

private theorem local_quad {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ψ : DirichletCharacter ℂ (p ^ e)) (h : cexp p ψ = 1) :
    ψ = quadLocal p e ↔ cexp p (ψ * ψ) = 0 := by
  have := Fact.mk hp
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he : 1 ≤ e := h ▸ (conductor_eq_pow hp ψ).2
  rw [cexp_eq_zero_iff hp]
  constructor
  · rintro rfl
    exact quadLocal_mul_self hp he
  · intro hs
    have hf := factorsThrough_p hp he ψ h.le
    have hne : hf.χ₀ ≠ 1 := by
      intro h₀
      have hh := hf.eq_changeLevel
      rw [h₀, map_one] at hh
      have := (cexp_eq_zero_iff hp ψ).mpr hh
      omega
    rw [hf.eq_changeLevel, ← map_mul, DirichletCharacter.changeLevel_eq_one_iff] at hs
    rw [hf.eq_changeLevel, unique_quad hp2 hf.χ₀ hne hs, quadLocal_eq he]

private theorem local_conductor {N p : ℕ} [NeZero N]
    (χ : (ZMod N)ˣ →* ℂˣ) (hp : p ∈ N.primeFactors) :
    (DirichletCharacter.conductor (MulChar.ofUnitHom χ)).factorization p = cexp p (localChar N χ p) := by
  rw [CharacterHeckeWork.ConductorLocal.result N _ p hp, MulChar.toUnitHom_eq,
    MulChar.ofUnitHom_eq, Equiv.apply_symm_apply]

/-- At odd primes, the extra bit detects the quadratic character among
those of conductor p. At 2, the conductor fixes the parity bit through
exponent two and determines the quotient by two at all exponents. -/
theorem code_of_conductors {N p : ℕ} [NeZero N]
    (χ : (ZMod N)ˣ →* ℂˣ) (hp : p ∈ N.primeFactors) :
    let d := (DirichletCharacter.conductor (MulChar.ofUnitHom χ)).factorization p
    let s := (DirichletCharacter.conductor (MulChar.ofUnitHom (χ ^ 2))).factorization p
    let c := CMBridgeWork.EvenCharacterTypes.code N χ p
    if p = 2 then c / 2 = d - 2 ∧ (d = 0 → c = 0) ∧ (d = 2 → c = 1)
    else c = 2 * d + (if d = 1 ∧ s = 0 then 1 else 0) := by
  dsimp only [CMBridgeWork.EvenCharacterTypes.code]
  rw [local_conductor χ hp, local_conductor (χ ^ 2) hp]
  split
  · subst p
    exact code_two _
  · rename_i hp2
    have hs : localChar N (χ ^ 2) p = localChar N χ p * localChar N χ p := by
      unfold localChar
      rw [dite_eq_left hp, dite_eq_left hp, pow_two]
      ext x
      simp
    rw [hs, localCode, ite_eq_right hp2]
    by_cases h : cexp p (localChar N χ p) = 1
    · simp only [local_quad (Nat.prime_of_mem_primeFactors hp) hp2 _ h]
    · simp [h]

#print axioms code_of_conductors
end Paper60.OggPort.Scan
