import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Paper60.NormalizerAction

/-! The congruence subgroup of the intermediate modular curve in §2. -/

namespace Paper60

open scoped MatrixGroups UpperHalfPlane
open CongruenceSubgroup

/-- The lower right entry of a matrix in `Gamma0 N`, as a unit modulo `N`. -/
def gamma0UnitMap (N : ℕ) : Gamma0 N →* (ZMod N)ˣ :=
  (Gamma0Map N).toHomUnits

@[simp]
theorem coe_gamma0UnitMap (N : ℕ) (g : Gamma0 N) :
    (gamma0UnitMap N g : ZMod N) = ((g : SL(2, ℤ)) 1 1 : ZMod N) :=
  rfl

/-- The subgroup `Γ_Δ(N)` in `SL₂(ℤ)` associated to `Δ ≤ (ℤ/Nℤ)ˣ`. -/
def gammaDelta (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) : Subgroup SL(2, ℤ) :=
  (Δ.comap (gamma0UnitMap N)).map (Gamma0 N).subtype

/-- The same membership predicate as `NormalizerLean.GammaDelta`. -/
theorem mem_gammaDelta_iff {N : ℕ} {Δ : Subgroup (ZMod N)ˣ} {g : SL(2, ℤ)} :
    g ∈ gammaDelta N Δ ↔
      g ∈ Gamma0 N ∧ ∃ u ∈ Δ, (u : ZMod N) = (g 1 1 : ZMod N) := by
  constructor
  · intro hg
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨x.property, gamma0UnitMap N x, hx, rfl⟩
  · rintro ⟨hg, u, hu, he⟩
    let x : Gamma0 N := ⟨g, hg⟩
    have hu' : gamma0UnitMap N x = u := Units.ext he.symm
    exact Subgroup.mem_map.mpr ⟨x, show gamma0UnitMap N x ∈ Δ by rwa [hu'], rfl⟩

/-- Entrywise membership in `Γ_Δ(N)`. -/
theorem mem_gammaDelta_entries_iff {N : ℕ} {Δ : Subgroup (ZMod N)ˣ} {g : SL(2, ℤ)} :
    g ∈ gammaDelta N Δ ↔
      (g 1 0 : ZMod N) = 0 ∧ ∃ u ∈ Δ, (u : ZMod N) = (g 1 1 : ZMod N) := by
  rw [mem_gammaDelta_iff, Gamma0_mem]

theorem gammaDelta_le_gamma0 (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    gammaDelta N Δ ≤ Gamma0 N :=
  fun _ hg => (mem_gammaDelta_iff.mp hg).1

theorem gamma1_le_gammaDelta (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    Gamma1 N ≤ gammaDelta N Δ := by
  intro g hg
  exact mem_gammaDelta_iff.mpr
    ⟨Gamma1_le_Gamma0 N hg, 1, Δ.one_mem, (Gamma1_mem N g |>.mp hg).2.1.symm⟩

theorem gammaDelta_isCongruence (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    IsCongruenceSubgroup (gammaDelta N Δ) :=
  ⟨N, NeZero.ne _, (Gamma_le_Gamma1 N).trans (gamma1_le_gammaDelta N Δ)⟩

instance gammaDelta_finiteIndex (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    (gammaDelta N Δ).FiniteIndex :=
  (gammaDelta_isCongruence N Δ).finiteIndex

/-- The minus identity belongs to `Γ_Δ(N)` exactly when `-1 ∈ Δ`. -/
theorem neg_one_mem_gammaDelta_iff (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    (-1 : SL(2, ℤ)) ∈ gammaDelta N Δ ↔ (-1 : (ZMod N)ˣ) ∈ Δ := by
  rw [mem_gammaDelta_entries_iff]
  have h00 : (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ZMod N) = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_neg]
  have h11 : (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod N) = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_neg]
  simp only [h00, h11, true_and]
  constructor
  · rintro ⟨u, hu, he⟩
    have : u = -1 := Units.ext (by simpa using he)
    rwa [this] at hu
  · intro hu
    exact ⟨-1, hu, by simp⟩

/-- The image of `Γ_Δ(N)` in `SL₂(ℝ)`. -/
def gammaDeltaReal (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) : Subgroup SL(2, ℝ) :=
  (gammaDelta N Δ).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))

instance gammaDeltaReal_countable (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    Countable (gammaDeltaReal N Δ) := by
  let : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by
    change Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  let : Countable SL(2, ℤ) :=
    (Subtype.coe_injective :
      Function.Injective (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))).countable
  let f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)
  let toImage : gammaDelta N Δ → gammaDeltaReal N Δ :=
    fun g => ⟨f g, Subgroup.mem_map_of_mem f g.property⟩
  apply Function.Surjective.countable (f := toImage)
  intro x
  obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp x.property
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

theorem neg_one_mem_gammaDeltaReal (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (h : (-1 : (ZMod N)ˣ) ∈ Δ) : (-1 : SL(2, ℝ)) ∈ gammaDeltaReal N Δ := by
  apply Subgroup.mem_map.mpr
  refine ⟨-1, (neg_one_mem_gammaDelta_iff N Δ).mpr h, ?_⟩
  apply Subtype.ext
  ext i j
  simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.one_apply]

/-- Normalizer classes act faithfully on the upper-half-plane orbits of `Γ_Δ(N)`. -/
theorem gammaDeltaReal_quotientPerm_injective (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (h : (-1 : (ZMod N)ˣ) ∈ Δ) :
    Function.Injective (NormalizerAction.quotientPerm (X := ℍ) (gammaDeltaReal N Δ)) :=
  NormalizerAction.quotientPerm_injective _ (neg_one_mem_gammaDeltaReal N Δ h)

end Paper60
