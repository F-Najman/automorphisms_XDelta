import Paper60.FullScanWork.Genus69
import Paper60.CharacterHeckeWork.CMInertKernel.Result
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-! # Stage CM510 (parent C09): the CM inequality at level 510

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * finrank ℂ (cmSubspace 510 1) + 1 < Analytic.genus (Gamma0 510)`.

**This module does NOT state `result`**: the unconditional endpoint is not proved. What is proved
here (all on the actual objects, standard axioms only):

* `genus_510 : Analytic.genus (Gamma0 510) = 101` (Riemann–Hurwitz via `Genus69.twelve_genus`).
* `endpoint_iff`: the endpoint is equivalent to `finrank ℂ (cmSubspace 510 1) ≤ 49`.
* `trivChar_of_induces`: a newform whose nebentypus induces the trivial character is of trivial
  nebentypus.
* The squarefree **local-type exclusion**: at a squarefree level `N`, `cmIndex N 1 = ∅`, hence
  `cmSubspace N 1 = ⊥`, from either of two named local inputs:
  - route A, `CMRamifiedSquare` (a CM newform of trivial nebentypus has `p² ∣ M` at every prime
    `p` ramified in its CM field);
  - route B, `CMSupport` (`D ∣ M`, Atkin–Li) + `CMRamifiedVanishing` (`a_p = 0` at ramified
    `p`) + `BadPrimeNonvanishing` (`a_p ≠ 0` at `p ∥ M` for trivial nebentypus; this one is
    Tau Ceti's proved `Newform.qExpansion_coeff_prime_ne_zero_of_isExactDivisor`, whose olean is
    not built in this checkout).
* `endpoint_of_ramifiedSquare`, `endpoint_of_localType`: the endpoint at 510 from those inputs.
* `finrank_actualSpace_one_eq`: the Γ₁-trivial-character space `actualSpace N 1` has the
  dimension of `S₂(Γ₀(N))` (Tau Ceti's `cuspFormCharSpaceOneEquiv`).

The conditional Ribet specialization (`RibetHeckeCount → endpoint`) is in `Ribet.lean`, kept
apart so that building this module never touches the sharded `Global69Bound` scan. -/

namespace Paper60.CharacterHeckeWork.CM510

open CongruenceSubgroup TauCeti HeckeRing.GL2 UpperHalfPlane
open Paper60.CMBridgeWork

noncomputable section

/-! ## 1. The genus of `X₀(510)` -/

theorem threshold12_510 : Paper60.FullScanSpec.threshold12 510 = 1200 := by decide +kernel

/-- **`g(X₀(510)) = 101`** for the actual compact analytic curve (`Analytic.genus`). -/
theorem genus_510 : Analytic.genus (Gamma0 510) = 101 := by
  have h := Paper60.FullScanWork.Genus69.twelve_genus 510
  rw [threshold12_510] at h
  omega

/-- The endpoint is equivalent to `dim S₂(510, 1)^CM ≤ 49`. -/
theorem endpoint_iff :
    2 * Module.finrank ℂ (DimensionBridge.cmSubspace 510 1) + 1 <
        Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 510) ↔
      Module.finrank ℂ (DimensionBridge.cmSubspace 510 1) ≤ 49 := by
  rw [genus_510]
  omega

theorem endpoint_of_finrank_le (h : Module.finrank ℂ (DimensionBridge.cmSubspace 510 1) ≤ 49) :
    2 * Module.finrank ℂ (DimensionBridge.cmSubspace 510 1) + 1 <
      Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 510) :=
  endpoint_iff.mpr h

/-! ## 2. Comparison of the trivial-character space with `S₂(Γ₀(N))` -/

/-- `S₂(Γ₁(N))^{⟨·⟩ = 1} ≅ S₂(Γ₀(N))`, so the trivial-nebentypus actual space has the dimension of
the `Γ₀(N)` cusp space (Tau Ceti `cuspFormCharSpaceOneEquiv`). -/
theorem finrank_actualSpace_one_eq (N : ℕ) [NeZero N] :
    Module.finrank ℂ (DimensionBridge.actualSpace N 1) =
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :=
  (cuspFormCharSpaceOneEquiv N 2).finrank_eq

/-! ## 3. Elementary facts on fundamental discriminants and squarefree levels -/

/-- If `-D` is a fundamental discriminant (`D : ℕ`), then `D` has a prime factor. -/
theorem exists_prime_dvd_of_fundamental {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    ∃ p, p.Prime ∧ p ∣ D := by
  refine Nat.exists_prime_and_dvd ?_
  rintro rfl
  have h := hD.1
  norm_num at h

/-- A newform whose nebentypus induces the trivial character has trivial nebentypus. -/
theorem trivChar_of_induces {N M : ℕ} [NeZero N] [NeZero M] (g : Newform M 2) (hM : M ∣ N)
    (h : DimensionBridge.Induces g hM (1 : (ZMod N)ˣ →* ℂˣ)) : g.χ = 1 :=
  (MonoidHom.cancel_right (ZMod.unitsMap_surjective hM)).mp (by
    rw [DimensionBridge.Induces] at h
    rw [h, MonoidHom.one_comp])

theorem not_sq_dvd_of_squarefree {N M p : ℕ} (hN : Squarefree N) (hMN : M ∣ N) (hp : p.Prime) :
    ¬ p ^ 2 ∣ M := fun h ↦
  Nat.squarefree_iff_prime_squarefree.mp hN p hp (by rw [← sq]; exact h.trans hMN)

theorem squarefree_510 : Squarefree (510 : ℕ) := by decide +kernel

/-! ## 4. Named local inputs (NOT proved here) -/

/-- **Route A input.** A newform of trivial nebentypus with CM by `ℚ(√-D)` (`-D` fundamental)
has `p² ∣ M` at every prime `p ∣ D` (local conductor of a dihedral representation induced from a
ramified quadratic extension with trivial central character is at least 2). Not proved: needs
Atkin–Li / local Langlands at ramified primes. -/
def CMRamifiedSquare : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2) (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) →
    g.χ = 1 → DimensionBridge.HasCMBy g D → ∀ p : ℕ, p.Prime → p ∣ D → p ^ 2 ∣ M

/-- **Route B input 1 (support, Atkin–Li).** A CM-by-`D` newform of trivial nebentypus has
`D ∣ M`. (Same mathematical content as stage CMResidualSupport's missing `AtkinLiRamified`.) -/
def CMSupport : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2) (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) →
    g.χ = 1 → DimensionBridge.HasCMBy g D → D ∣ M

/-- **Route B input 2.** A CM-by-`D` newform of trivial nebentypus has `a_p = 0` at every prime
`p ∣ D` (true: such `p` satisfy `p² ∣ M`, where newform coefficients vanish). -/
def CMRamifiedVanishing : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2) (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) →
    g.χ = 1 → DimensionBridge.HasCMBy g D → ∀ p : ℕ, p.Prime → p ∣ D →
      (qExpansion 1 g.toCuspForm).coeff p = 0

/-- **Route B input 3 (the bad-prime local type).** `a_p(g) ≠ 0` at `p ∥ M` for trivial
nebentypus. This is PROVED in Tau Ceti at the pin, as
`HeckeRing.GL2.Newform.qExpansion_coeff_prime_ne_zero_of_isExactDivisor` (with `χ₀ = 1`;
`a_p² = 1`), in `TauCeti/NumberTheory/ModularForms/Newforms/BadPrime/AtkinLehner.lean`.
The `CM510.BadPrime` module supplies this input. -/
def BadPrimeNonvanishing : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2), g.χ = 1 → ∀ p : ℕ, p.Prime → p ∣ M → ¬ p ^ 2 ∣ M →
    (qExpansion 1 g.toCuspForm).coeff p ≠ 0

/-- Route B implies route A's conclusion at squarefree-at-`p` levels: the three route-B inputs
exclude CM newforms with a ramified prime `p ∥ M`. -/
theorem sq_dvd_of_routeB (hS : CMSupport) (hV : CMRamifiedVanishing) (hB : BadPrimeNonvanishing) :
    CMRamifiedSquare := by
  intro M _ g D hD hχ hcm p hp hpD
  by_contra hsq
  exact hB M g hχ p hp (hpD.trans (hS M g D hD hχ hcm)) hsq (hV M g D hD hχ hcm p hp hpD)

/-! ## 5. Exclusion of CM newforms at squarefree trivial-character levels -/

/-- **No CM indices at a squarefree level** for the trivial character, given route A. -/
theorem cmIndex_eq_empty_of_squarefree (hA : CMRamifiedSquare) (N : ℕ) [NeZero N]
    (hN : Squarefree N) : DimensionBridge.cmIndex N 1 = ∅ := by
  ext ⟨⟨⟨M, d⟩, hdM⟩, g⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hind, D, hD, hcm⟩
  have hMN : (M : ℕ) ∣ N := dvd_of_mul_left_dvd hdM
  have hχ := trivChar_of_induces g hMN hind
  obtain ⟨p, hp, hpD⟩ := exists_prime_dvd_of_fundamental hD
  exact not_sq_dvd_of_squarefree hN hMN hp (hA (M : ℕ) g D hD hχ hcm p hp hpD)

theorem cmSubspace_eq_bot_of_squarefree (hA : CMRamifiedSquare) (N : ℕ) [NeZero N]
    (hN : Squarefree N) : DimensionBridge.cmSubspace N 1 = ⊥ := by
  rw [DimensionBridge.cmSubspace, cmIndex_eq_empty_of_squarefree hA N hN, Set.image_empty,
    Submodule.span_empty]

theorem finrank_cmSubspace_eq_zero_of_squarefree (hA : CMRamifiedSquare) (N : ℕ) [NeZero N]
    (hN : Squarefree N) : Module.finrank ℂ (DimensionBridge.cmSubspace N 1) = 0 := by
  rw [cmSubspace_eq_bot_of_squarefree hA N hN, finrank_bot]

/-! ## 6. The endpoint at 510 from the named local inputs -/

/-- **Endpoint at 510 from route A** (`CMRamifiedSquare`), with `dim = 0 ≤ 49`. -/
theorem endpoint_of_ramifiedSquare (hA : CMRamifiedSquare) :
    2 * Module.finrank ℂ (DimensionBridge.cmSubspace 510 1) + 1 <
      Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 510) := by
  rw [finrank_cmSubspace_eq_zero_of_squarefree hA 510 squarefree_510, genus_510]
  norm_num

/-- **Endpoint at 510 from route B** (support + ramified vanishing + the bad-prime local type). -/
theorem endpoint_of_localType (hS : CMSupport) (hV : CMRamifiedVanishing)
    (hB : BadPrimeNonvanishing) :
    2 * Module.finrank ℂ (DimensionBridge.cmSubspace 510 1) + 1 <
      Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 510) :=
  endpoint_of_ramifiedSquare (sq_dvd_of_routeB hS hV hB)

end

end Paper60.CharacterHeckeWork.CM510
