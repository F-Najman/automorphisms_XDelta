import Paper60.IndependentWork.HeckeInclusion.Result
import Paper60.Congruence

/-! # Diamond operators on S₂(Γ_Δ(N)) for an index-two subgroup Δ

For `Δ ≤ (ℤ/N)ˣ` the diamond operators `⟨u⟩ = diamondH … u` on `SH (gammaDelta N Δ)` satisfy

* `diamondH_of_mem`: `⟨u⟩ = 1` for `u ∈ Δ`;
* `diamondH_mul`: `⟨uv⟩ = ⟨u⟩⟨v⟩`;
* `diamondH_eq_of_mul_inv_mem`: `⟨u⟩ = ⟨v⟩` when `u v⁻¹ ∈ Δ`.

If `Δ` has index two and `δ ∉ Δ`, then every `⟨u⟩` is `1` or `⟨δ⟩` (`diamondH_eq_one_or`), and
`⟨δ⟩² = 1` (`diamondH_sq`). In particular for a good prime `p`, `⟨p⟩ = 1` if `p ∈ Δ` and
`⟨p⟩ = ⟨δ⟩` otherwise. The projectors `(1 ± ⟨δ⟩)/2` (`plusProj`, `minusProj`) are complementary
idempotents onto the `±1` eigenspaces (`plusProj_add_minusProj`, `delta_plusProj`,
`delta_minusProj`, `plusProj_idem`, `minusProj_idem`). -/

namespace Paper60.OpusFour.DiamondParity

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

/-- The diamond operator `⟨u⟩` on `S₂(Γ_Δ(N))`. -/
abbrev dia (u : (ZMod N)ˣ) : Module.End ℂ (SH (gammaDelta N Δ)) :=
  diamondH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) u

theorem diamondH_of_mem {u : (ZMod N)ˣ} (hu : u ∈ Δ) : dia Δ u = 1 := by
  apply LinearMap.ext
  intro f
  apply resH_injective (gamma1_le_gammaDelta N Δ)
  rw [resH_diamondH]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := N) u
  have hmemD : (Gamma0Map N).toHomUnits b ∈ Δ := by
    rw [hb]
    exact hu
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta N Δ := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) _).mp
    ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

theorem diamondH_mul (u v : (ZMod N)ˣ) : dia Δ (u * v) = dia Δ u * dia Δ v := by
  apply LinearMap.ext
  intro f
  apply resH_injective (gamma1_le_gammaDelta N Δ)
  rw [mul_apply_eq_comp, resH_diamondH, resH_diamondH, resH_diamondH,
    TauCeti.diamondOpCusp_mul]
  rfl

theorem diamondH_eq_of_mul_inv_mem {u v : (ZMod N)ˣ} (h : u * v⁻¹ ∈ Δ) : dia Δ u = dia Δ v := by
  rw [show u = u * v⁻¹ * v by group, diamondH_mul, diamondH_of_mem Δ h, one_mul]

variable {Δ}

/-- **For index two, every diamond is `1` or `⟨δ⟩`.** -/
theorem diamondH_eq_one_or (hΔ : Δ.index = 2) {δ : (ZMod N)ˣ} (hδ : δ ∉ Δ) (u : (ZMod N)ˣ) :
    (u ∈ Δ ∧ dia Δ u = 1) ∨ (u ∉ Δ ∧ dia Δ u = dia Δ δ) := by
  by_cases hu : u ∈ Δ
  · exact Or.inl ⟨hu, diamondH_of_mem Δ hu⟩
  · refine Or.inr ⟨hu, diamondH_eq_of_mul_inv_mem Δ ?_⟩
    have := (Subgroup.mul_mem_iff_of_index_two hΔ (a := u) (b := δ⁻¹)).mpr
      (iff_of_false hu (fun h ↦ hδ (by simpa using Δ.inv_mem h)))
    exact this

/-- **`⟨δ⟩² = 1` for index two.** -/
theorem diamondH_sq (hΔ : Δ.index = 2) (δ : (ZMod N)ˣ) : dia Δ δ ^ 2 = 1 := by
  rw [sq, ← diamondH_mul, diamondH_of_mem Δ (Subgroup.mul_self_mem_of_index_two hΔ δ)]

/-! ### The eigenspace projectors -/

variable (Δ)

/-- `(1 + ⟨δ⟩)/2`. -/
def plusProj (δ : (ZMod N)ˣ) : Module.End ℂ (SH (gammaDelta N Δ)) :=
  (2 : ℂ)⁻¹ • (1 + dia Δ δ)

/-- `(1 − ⟨δ⟩)/2`. -/
def minusProj (δ : (ZMod N)ˣ) : Module.End ℂ (SH (gammaDelta N Δ)) :=
  (2 : ℂ)⁻¹ • (1 - dia Δ δ)

variable {Δ}

theorem plusProj_add_minusProj (δ : (ZMod N)ˣ) : plusProj Δ δ + minusProj Δ δ = 1 := by
  rw [plusProj, minusProj, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : Module.End ℂ _),
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem delta_plusProj (hΔ : Δ.index = 2) (δ : (ZMod N)ˣ) :
    dia Δ δ * plusProj Δ δ = plusProj Δ δ := by
  have h2 := diamondH_sq hΔ δ
  rw [plusProj, mul_smul_comm, mul_add, mul_one, ← sq, h2, add_comm]

theorem delta_minusProj (hΔ : Δ.index = 2) (δ : (ZMod N)ˣ) :
    dia Δ δ * minusProj Δ δ = -minusProj Δ δ := by
  have h2 := diamondH_sq hΔ δ
  rw [minusProj, mul_smul_comm, mul_sub, mul_one, ← sq, h2, ← smul_neg, neg_sub]

theorem plusProj_idem (hΔ : Δ.index = 2) (δ : (ZMod N)ˣ) :
    plusProj Δ δ * plusProj Δ δ = plusProj Δ δ := by
  have hdd : dia Δ δ * dia Δ δ = 1 := by rw [← sq]; exact diamondH_sq hΔ δ
  have h : (1 + dia Δ δ) * (1 + dia Δ δ) = (2 : ℂ) • (1 + dia Δ δ) := by
    rw [add_mul, mul_add, mul_add, hdd]
    simp only [one_mul, mul_one]
    rw [two_smul]
    abel
  rw [plusProj, smul_mul_smul_comm, h, smul_smul]
  congr 1
  norm_num

theorem minusProj_idem (hΔ : Δ.index = 2) (δ : (ZMod N)ˣ) :
    minusProj Δ δ * minusProj Δ δ = minusProj Δ δ := by
  have hdd : dia Δ δ * dia Δ δ = 1 := by rw [← sq]; exact diamondH_sq hΔ δ
  have h : (1 - dia Δ δ) * (1 - dia Δ δ) = (2 : ℂ) • (1 - dia Δ δ) := by
    rw [sub_mul, mul_sub, mul_sub, hdd]
    simp only [one_mul, mul_one]
    rw [two_smul]
    abel
  rw [minusProj, smul_mul_smul_comm, h, smul_smul]
  congr 1
  norm_num

end

end Paper60.OpusFour.DiamondParity

#print axioms Paper60.OpusFour.DiamondParity.diamondH_eq_one_or
#print axioms Paper60.OpusFour.DiamondParity.diamondH_sq
#print axioms Paper60.OpusFour.DiamondParity.plusProj_add_minusProj
#print axioms Paper60.OpusFour.DiamondParity.delta_plusProj
#print axioms Paper60.OpusFour.DiamondParity.delta_minusProj
#print axioms Paper60.OpusFour.DiamondParity.plusProj_idem
#print axioms Paper60.OpusFour.DiamondParity.minusProj_idem
