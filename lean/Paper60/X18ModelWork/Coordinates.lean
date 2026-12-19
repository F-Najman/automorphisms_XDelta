import Paper60.IndependentWork.GeneralizedEta

/-! Yang's two level-18 eta coordinates descend to the actual compact analytic modular curve. -/

namespace Paper60.X18ModelWork.Coordinates

open Asymptotics CongruenceSubgroup Matrix UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti TauCeti.ModularForm TauCeti.RiemannSurface
open Paper60.IndependentWork.X13Hyperelliptic
open Paper60.X13ModelWork.CompactDescent
open scoped Manifold MatrixGroups Real

noncomputable section

def etaIndex (i : Fin 9) : ℤ := i.val + 1
def xExponents : Fin 9 → ℤ := ![-1, -1, -1, 1, 1, 0, 0, 0, 1]
def wExponents : Fin 9 → ℤ := ![-1, -1, -1, -1, 1, 1, 1, 1, 0]

/-- Yang's (X) in the level-18 row of §4.2 (doi:10.1016/j.aim.2005.05.019). -/
def xCoord : ℍ → ℂ := etaProd 18 Finset.univ etaIndex xExponents

/-- Yang's (Y) in the same normalization. -/
def yCoord (τ : ℍ) : ℂ := etaProd 18 Finset.univ etaIndex wExponents τ - 1

theorem x_invariant (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 18) (τ : ℍ) :
    xCoord (γ • τ) = xCoord τ :=
  etaProd_smul_of_mem_Gamma1 18 Finset.univ etaIndex xExponents (by decide) (by decide) hγ τ

theorem y_invariant (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 18) (τ : ℍ) :
    yCoord (γ • τ) = yCoord τ := by
  unfold yCoord
  rw [etaProd_smul_of_mem_Gamma1 18 Finset.univ etaIndex wExponents (by decide) (by decide) hγ τ]

theorem mdiff_etaProd (m : Fin 9 → ℤ) : MDiff (etaProd 18 Finset.univ etaIndex m) :=
  IndependentWork.GeneralizedEta.mdiff_etaProd 18 m

def cuspBernoulliSum (m : Fin 9 → ℤ) (a : ℤ) : ℝ :=
  IndependentWork.GeneralizedEta.cuspBernoulliSum 18 m a

theorem etaProd_growth_at_cusp (m : Fin 9 → ℤ) (γ : SL(2, ℤ)) :
    ∃ (n k : ℤ), 0 < n ∧ 0 < k ∧ n * k = 18 ∧ k ∣ γ 1 0 ∧ IsCoprime (γ 0 0) k ∧
      (fun τ : ℍ ↦ etaProd 18 Finset.univ etaIndex m (γ • τ)) =O[atImInfty]
        fun τ ↦ Real.exp (-(π * cuspBernoulliSum m (n * γ 0 0)) * ((k : ℝ) / n) * τ.im) :=
  IndependentWork.GeneralizedEta.etaProd_growth_at_cusp 18 m γ

theorem cuspGrowth_etaProd (m : Fin 9 → ℤ) : CuspGrowth (etaProd 18 Finset.univ etaIndex m) :=
  IndependentWork.GeneralizedEta.cuspGrowth_etaProd 18 m

abbrev X18 := Paper60.Analytic.Curve (Gamma1 18)

/-- The two analytic eta coordinates extend meromorphically to the compact curve. -/
theorem exists_coordinates :
    ∃ x y : MeromorphicFunction X18, ∀ τ : ℍ,
      x (ofQuotient (Quotient.mk _ τ)) = (xCoord τ : OnePoint ℂ) ∧
      y (ofQuotient (Quotient.mk _ τ)) = (yCoord τ : OnePoint ℂ) := by
  have hx : MDiff xCoord := mdiff_etaProd xExponents
  have hy : MDiff yCoord := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h := mdiff_etaProd wExponents
    rw [UpperHalfPlane.mdifferentiable_iff] at h
    exact h.sub (differentiableOn_const 1)
  have gx : CuspGrowth xCoord := cuspGrowth_etaProd xExponents
  have gy : CuspGrowth yCoord :=
    (cuspGrowth_etaProd wExponents).sub (cuspGrowth_const 1)
  refine ⟨meromorphicOfInvariant (Gamma1 18) xCoord hx x_invariant gx,
    meromorphicOfInvariant (Gamma1 18) yCoord hy y_invariant gy, fun τ ↦ ?_⟩
  exact ⟨meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ,
    meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ⟩

end

end Paper60.X18ModelWork.Coordinates
