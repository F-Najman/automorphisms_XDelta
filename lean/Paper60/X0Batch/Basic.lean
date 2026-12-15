import Paper60.X0Batch.Starter

/-! # Common steps for the full automorphism groups of `X₀(N)`

For the compact analytic curve of `gammaDelta N ⊤ = Γ₀(N)` of genus at least two:

* `finite_aut`, `card_aut_eq_card_fieldAut`: the automorphism group is finite and has the order of
  the automorphism group of the meromorphic function field;
* `card_aut_le_hurwitz`: Hurwitz's bound `84 (g - 1)`;
* `card_aut_mul_le_of_fixed`: the fixed-point bound of `Paper60.FullLevel.fixed_point_bound`;
* `modular_dvd_card_aut`: the modular subgroup has order dividing the full order;
* `full_of_card_eq`, `full_of_le`: if the full order is the modular count, or is at most a bound
  below twice the modular count, then every automorphism is modular. -/

namespace Paper60.X0Batch

open TauCeti TauCeti.RiemannSurface MeromorphicFunction CongruenceSubgroup
open scoped Manifold MatrixGroups

noncomputable section

variable (N : ℕ) [NeZero N]

/-- The compact analytic `X₀(N)`. -/
abbrev X0 := Analytic.Curve (gammaDelta N ⊤)

instance compactX0 : CompactSpace (X0 N) :=
  (gammaDelta N ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

instance finiteCWX0 : FiniteCWType (X0 N) :=
  (gammaDelta N ⊤).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X₀(N)`. -/
abbrev K0 := MeromorphicFunction (X0 N)

variable {N}

theorem k_genus {g : ℕ} (hg : Analytic.genus (gammaDelta N ⊤) = g) :
    TauCeti.genus ℂ (K0 N) = g :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X0 N)).trans hg)

theorem finite_fieldAut {g : ℕ} (hg : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g) :
    Finite (K0 N ≃ₐ[ℂ] K0 N) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [k_genus hg]; exact h2)

theorem finite_aut {g : ℕ} (hg : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g) :
    Finite (Analytic.Aut (gammaDelta N ⊤)) :=
  have := finite_fieldAut hg h2
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X0 N) (Y := X0 N)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut (gammaDelta N ⊤)) = Nat.card (K0 N ≃ₐ[ℂ] K0 N) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X0 N) (Y := X0 N))

/-- **Hurwitz**: `#Aut(X₀(N)) ≤ 84 (g - 1)`. -/
theorem card_aut_le_hurwitz {g : ℕ} (hg : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g) :
    Nat.card (Analytic.Aut (gammaDelta N ⊤)) ≤ 84 * (g - 1) := by
  have := finite_fieldAut hg h2
  rw [card_aut_eq_card_fieldAut]
  have h := card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero
    (F := K0 N) MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k_genus hg]; exact h2)
  simpa only [k_genus hg] using h

/-- **Fixed points**: an automorphism of order `m` with a fixed point gives
`#Aut · (1/6 - 1/m) ≤ 2g - 2`. -/
theorem card_aut_mul_le_of_fixed {g : ℕ} (hg : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g)
    (u : Analytic.Aut (gammaDelta N ⊤)) (x : X0 N) (hx : u x = x) (hu : 1 < orderOf u) :
    (Nat.card (Analytic.Aut (gammaDelta N ⊤)) : ℚ) * (1 / 6 - 1 / (orderOf u : ℚ)) ≤
      2 * (g : ℚ) - 2 := by
  have := finite_fieldAut hg h2
  have h := Paper60.FullLevel.fixed_point_bound (X := X0 N) (by rw [k_genus hg]; exact h2) u x hx hu
  rwa [k_genus hg, ← card_aut_eq_card_fieldAut] at h

omit [NeZero N] in
theorem modular_dvd_card_aut :
    Nat.card {u : Analytic.Aut (gammaDelta N ⊤) // Analytic.IsModular u} ∣
      Nat.card (Analytic.Aut (gammaDelta N ⊤)) :=
  (Analytic.modularAutSubgroup (gammaDelta N ⊤)).card_subgroup_dvd_card

/-- If the full order equals the modular count, every automorphism is modular. -/
theorem full_of_card_eq {g m : ℕ} (hg : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g)
    (hmod : Nat.card {u : Analytic.Aut (gammaDelta N ⊤) // Analytic.IsModular u} = m)
    (hcard : Nat.card (Analytic.Aut (gammaDelta N ⊤)) = m) : Full N g m := by
  have := finite_aut hg h2
  refine ⟨hg, hcard, fun u ↦ ?_⟩
  by_contra hu
  have hlt := Finite.card_subtype_lt (p := Analytic.IsModular) hu
  omega

/-- The full order is a positive multiple of the modular count `m`, so a bound below `2m`
forces it to equal `m`. -/
theorem card_eq_of_le {g m B : ℕ} (hg : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g)
    (hmod : Nat.card {u : Analytic.Aut (gammaDelta N ⊤) // Analytic.IsModular u} = m)
    (hle : Nat.card (Analytic.Aut (gammaDelta N ⊤)) ≤ B) (hB : B < 2 * m) :
    Nat.card (Analytic.Aut (gammaDelta N ⊤)) = m := by
  have := finite_aut hg h2
  have hge : m ≤ Nat.card (Analytic.Aut (gammaDelta N ⊤)) := by
    rw [← hmod]
    exact Finite.card_subtype_le _
  obtain ⟨k, hk⟩ := (hmod ▸ modular_dvd_card_aut :
    m ∣ Nat.card (Analytic.Aut (gammaDelta N ⊤)))
  rw [hk] at hle hge ⊢
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · omega
    · rw [mul_one]
  · have : 2 * m ≤ m * k := by nlinarith
    omega

theorem full_of_le {g m B : ℕ} (hg : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g)
    (hmod : Nat.card {u : Analytic.Aut (gammaDelta N ⊤) // Analytic.IsModular u} = m)
    (hle : Nat.card (Analytic.Aut (gammaDelta N ⊤)) ≤ B) (hB : B < 2 * m) : Full N g m :=
  full_of_card_eq hg h2 hmod (card_eq_of_le hg h2 hmod hle hB)

end

end Paper60.X0Batch
