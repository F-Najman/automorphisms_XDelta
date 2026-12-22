import S3Strong
import S3Diamond

/-! Proposition 3.2 at arbitrary good auxiliary primes, on the image
of the same endomorphism that cuts out the geometric factor. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SectionThree

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison
open AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped TensorProduct Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "J" => JH N Δ
local notation "EndJ" => AddMonoid.End (JH N Δ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "Ev" => extendedAction Δ p K
local notation "act" => intermediateJacobianAutTate N Δ p K
local notation "D" => arithmeticDiamond N Δ

variable (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) (A : CMOperator Δ)
local notation "c" => cyclotomicDiamondConj N Δ κ
local notation "Idx" => IntermediateTateEigencharacters N Δ ∅ p K
local notation "U" => Ev (complement A.scale A.op)

theorem tate32 (hp : ¬ p ∣ N) (a : Ga) (x : W) (hx : x ∈ LinearMap.range U) :
    (∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → act (c s a) x = act a x) ∧
    (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
      act (D d * a * (D d)⁻¹) x = act (c s a) x) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N), ℓ ≠ p → ∀ s : Gal,
      levelCyclotomicCharacter N κ s = primeDiamond hg →
      let T := intermediateHeckeTate N Δ p K ⟨ℓ, Fact.out⟩
      T (act a x) = act (c s a) (T x) := by
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p K
  obtain ⟨P,hP,hF⟩ := exists_packets_strongTwistsFactor Δ τ
  let : Finite Idx := finite_intermediateTateEigencharacters
  let : Fintype Idx := Fintype.ofFinite _
  let : ∀ i : StrongCopies P, FiniteDimensional K (StrongSpace P i) := fun i =>
    Module.finite_of_finrank_pos (show 0 < Module.finrank K (P i.val.1).Space by
      rw [(P i.val.1).finrank_space]; decide)
  obtain ⟨B,hB⟩ := geometric_strong_range P hp τ hP A κ (hF κ)
  rw [hB] at hx
  refine ⟨?_, fun d s hs => square_on_strong κ B a d s hs x hx,
    fun ℓ _ hg hn s hs => intermediateHeckeTate_proposition32c N Δ p K ℓ κ B hg hn s hs a x hx⟩
  intro s hs
  obtain ⟨y,rfl⟩ := hx
  rw [cyclotomicDiamondConj_of_character_eq_one N Δ κ s a hs]
  exact (tate_invariance_and_diamond_on_nonCM N Δ p K κ B a).1 s hs y

#print axioms tate32

end
end Paper60.SectionThree

