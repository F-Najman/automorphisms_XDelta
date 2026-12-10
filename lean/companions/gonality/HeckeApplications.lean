import HeckeReturns
import LargeLevelGonality

/-! Application of the §7 gonality estimate to the Picard and cusp arguments of §§4–5. -/

namespace Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface GonalityBridge Levels
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups Manifold

noncomputable section
variable {N p : ℕ} [NeZero N] [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Cusps" => Set.range (ofCusp (Γ := Analytic.projectiveGroup (gammaDelta N Δ)))
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The arithmetic application uses σ acting on points and v the biholomorphism
induced by its conjugate of u. Only Hecke equivariance of σ is needed on points. -/
theorem bijOn_cusps_of_twisted_picard (hg : ¬ p ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (u v : Analytic.Aut (gammaDelta N Δ)) (σ : Equiv.Perm X)
    (hv : conjugateIterate σ u.toEquiv 1 = v.toEquiv)
    (hσ : ∀ P, pointDivisor N p Δ hg (σ P) =
      WeilDivisor.pushforward σ (pointDivisor N p Δ hg P))
    (hPic : (picardAction N p Δ hg).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero v).comp (picardAction N p Δ hg))
    (hgon : 2 * (p+1) < gonality ℂ (MeromorphicFunction X)) :
    Set.BijOn u Cusps Cusps := by
  have hm := mapsTo_cusps_of_twisted_identity N p Δ hg σ u.toEquiv hσ (fun P => by
    rw [hv]
    exact correspondence_identity N p Δ hg hs u v hPic hgon P)
  exact ((Set.finite_range _).injOn_iff_bijOn_of_mapsTo hm).mp u.injective.injOn

/-- Any biholomorphism centralizing the good-prime correspondence on Pic⁰
permutes the cusps under the same gonality threshold. -/
theorem bijOn_cusps_of_commuting_picard (hg : ¬ p ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (u : Analytic.Aut (gammaDelta N Δ))
    (hPic : (picardAction N p Δ hg).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero u).comp (picardAction N p Δ hg))
    (hgon : 2 * (p+1) < gonality ℂ (MeromorphicFunction X)) :
    Set.BijOn u Cusps Cusps := by
  apply bijOn_cusps_of_twisted_picard Δ hg hs u u (Equiv.refl _) _ _ hPic hgon
  · ext; rfl
  · intro P
    change pointDivisor N p Δ hg P = WeilDivisor.pushforward id _
    rw [WeilDivisor.pushforward_id]
    rfl

/-- On the 107 scanned levels passing the good-prime test, the threshold is
automatic on every signed intermediate curve. -/
theorem scan_strict_gammaDelta (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : N ∈ scanX0Levels) (hx : N ∉ goodPrimeGonalityExceptions) :
    2 * (leastMissingPrime N + 1) < gonality ℂ (MeromorphicFunction X) := by
  obtain ⟨q,hq,hqN,hcount⟩ := (exists_goodPrimeGonalityBound_iff hn).mpr hx
  let : Fact q.Prime := ⟨hq⟩
  have hi : psi N ≤ Δ.index * psi N := Nat.le_mul_of_pos_left _ Δ.index_pos
  exact strict_of_pointCount hq (hcount.trans_le (Nat.mul_le_mul_right (q-1) hi))
    (goodPrime_gammaDelta N q Δ hs hqN)

/-- On the 107 passing scan levels, commutation on Pic⁰ alone suffices for a
biholomorphism of any signed intermediate curve to permute the cusps. -/
theorem scan_bijOn_cusps_of_commuting_picard (hg : ¬ p ∣ N)
    (hp : p = leastMissingPrime N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : N ∈ scanX0Levels) (hx : N ∉ goodPrimeGonalityExceptions)
    (u : Analytic.Aut (gammaDelta N Δ))
    (hPic : (picardAction N p Δ hg).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero u).comp (picardAction N p Δ hg)) :
    Set.BijOn u Cusps Cusps :=
  bijOn_cusps_of_commuting_picard Δ hg hs u hPic (by rw [hp]; exact scan_strict_gammaDelta Δ hs hn hx)

end
end Paper60.Hecke
