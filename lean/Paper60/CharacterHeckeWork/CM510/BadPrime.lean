import Paper60.CharacterHeckeWork.CM510.Result
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner

namespace Paper60.CharacterHeckeWork.CM510

/-- Atkin–Lehner nonvanishing supplies the third input of the squarefree CM argument. -/
theorem badPrimeNonvanishing : BadPrimeNonvanishing := by
  intro M _ g hχ p hp hpM hs
  exact g.qExpansion_coeff_prime_ne_zero_of_isExactDivisor hp
    (TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hpM hs) (χ₀ := 1) (by simpa using hχ)
/-- Discriminant support and ramified coefficient vanishing suffice at a squarefree level. -/
theorem cmSubspace_eq_bot_of_support_and_vanishing (hS : CMSupport) (hV : CMRamifiedVanishing)
    (N : ℕ) [NeZero N] (hN : Squarefree N) :
    CMBridgeWork.DimensionBridge.cmSubspace N 1 = ⊥ :=
  cmSubspace_eq_bot_of_squarefree (sq_dvd_of_routeB hS hV badPrimeNonvanishing) N hN

end Paper60.CharacterHeckeWork.CM510
