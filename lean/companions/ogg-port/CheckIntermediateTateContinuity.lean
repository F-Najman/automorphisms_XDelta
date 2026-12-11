import CheckIntermediateTateEigenforms
import Theorems.Thm_ModularCurve_JH_exists_finiteDimensional_smul_eq_self_of_torsion

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct Topology

noncomputable section

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (p : ℕ) [Fact p.Prime]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "V" => (_root_.TateModule p (JH M H))
local notation "ρ₀" => JH.tateGaloisRep M H p

/-- An integral matrix coefficient of the native Tate action is continuous for the
Krull topology on the absolute Galois group. -/
theorem continuous_intermediateTateIntegralCoefficient (f : V →ₗ[ℤ_[p]] ℤ_[p]) (x : V) :
    Continuous (fun g : Gal => f (ρ₀ g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖(p : ℤ_[p])‖ ^ n < ε :=
    exists_pow_lt_of_lt_one hε (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ hp)
  obtain ⟨L, hL, hfix⟩ :=
    JH.exists_finiteDimensional_smul_eq_self_of_torsion M H (p ^ n) (pow_pos (Fact.out : p.Prime).pos n)
  let : FiniteDimensional ℚ L := hL
  have hopen : IsOpen ((fun s : Gal => g⁻¹ * s) ⁻¹' (L.fixingSubgroup : Set Gal)) :=
    L.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  have hevent : ∀ᶠ s in 𝓝 g, g⁻¹ * s ∈ L.fixingSubgroup :=
    hopen.mem_nhds (by simp)
  filter_upwards [hevent] with s hs
  have hfixed := hfix (g⁻¹ * s) ((L.mem_fixingSubgroup_iff _).mp hs)
    _ (_root_.TateModule.torsion x n)
  have heq : s • (x : ℕ → JH M H) n = g • (x : ℕ → JH M H) n := by
    simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (g • ·) hfixed
  let z := ρ₀ s x - ρ₀ g x
  have hz : _root_.TateModule.proj p (JH M H) n z = 0 := sub_eq_zero.mpr heq
  have hdiff := congrArg f (_root_.TateModule.pow_smul_shiftOfProjEqZero n z hz)
  rw [map_smul] at hdiff
  rw [dist_eq_norm, ← map_sub, ← hdiff]
  calc
    _ ≤ ‖(p : ℤ_[p])‖ ^ n * 1 := by
      rw [smul_eq_mul, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
    _ < ε := by simpa using hn

variable (k : Type) [Field k] [Algebra ℤ_[p] k] [TopologicalSpace k] [IsTopologicalRing k]
variable (hcont : Continuous (algebraMap ℤ_[p] k))
include hcont
local notation "W" => k ⊗[ℤ_[p]] V
local notation "ρ" => intermediateTateRepresentation M H p k

/-- Every matrix coefficient stays continuous after extension of scalars. -/
theorem continuous_intermediateTateCoefficient (f : W →ₗ[k] k) (v : W) :
    Continuous (fun g : Gal => f (ρ g v)) := by
  classical
  let : Module.Free ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH M p H).2
  let : Module.Finite ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  let b := Module.Free.chooseBasis ℤ_[p] V
  induction v using TensorProduct.inductionOn with
  | add v w hv hw =>
    simp only [map_add]
    exact hv.add hw
  | tmul t x =>
    have hexp (g : Gal) : f (ρ g (t ⊗ₜ[ℤ_[p]] x)) =
        ∑ i, algebraMap ℤ_[p] k (b.coord i (ρ₀ g x)) * f (t ⊗ₜ[ℤ_[p]] b i) := by
      change f (t ⊗ₜ[ℤ_[p]] (ρ₀ g x)) = _
      conv_lhs => rw [← b.sum_repr (ρ₀ g x)]
      simp only [TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [TensorProduct.tmul_smul, ← algebraMap_smul k, map_smul, smul_eq_mul]
      rfl
    simp_rw [hexp]
    exact continuous_finsetSum _ fun i _ =>
      (hcont.comp (continuous_intermediateTateIntegralCoefficient M H p (b.coord i) x)).mul
        continuous_const

/-- Continuity of the full Galois action in arbitrary Tate coordinates. -/
theorem continuous_intermediateTateMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k W) :
    Continuous (fun g : Gal => LinearMap.toMatrix b b (ρ g)) :=
  continuous_matrix fun i j => by
    simp only [LinearMap.toMatrix_apply]
    exact continuous_intermediateTateCoefficient M H p k hcont (b.coord i) (b j)

variable (S : Set ℕ)
local notation "T" => intermediateGoodTateOperator M H S p k
local notation "I" => IntermediateTateEigencharacters M H S p k

/-- In any basis of an actual simultaneous good-Hecke eigenspace, the native
Galois representation has continuous matrix entries. -/
theorem continuous_intermediateTateEigenmatrix (a : I) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (heckeEigenspace T a.val)) :
    Continuous (fun g : Gal => LinearMap.toMatrix b b
      (intermediateTateEigenrepresentation M H S p k a g)) := by
  apply continuous_matrix
  intro i j
  obtain ⟨F, hF⟩ := (b.coord i).exists_extend
  have h := continuous_intermediateTateCoefficient M H p k hcont F (b j : W)
  apply h.congr
  intro g
  rw [LinearMap.toMatrix_apply]
  exact LinearMap.congr_fun hF (intermediateTateEigenrepresentation M H S p k a g (b j))

omit hcont in
/-- The canonical coefficient map into the algebraic closure of the p-adics is continuous. -/
theorem continuous_padicInt_algebraMap_padicAlgCl :
    Continuous (algebraMap ℤ_[p] (PadicAlgCl p)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p)]
  exact (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtypeVal

#print axioms continuous_padicInt_algebraMap_padicAlgCl
#print axioms continuous_intermediateTateIntegralCoefficient
#print axioms continuous_intermediateTateCoefficient
#print axioms continuous_intermediateTateMatrix
#print axioms continuous_intermediateTateEigenmatrix

end
end Paper60.OggPort
