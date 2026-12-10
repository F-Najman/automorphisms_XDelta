import HeckeCusps
import HeckeSupportGrowth

/-! A uniform return length for the good-prime correspondence on the interior. -/

namespace Paper60.Hecke

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup NormalizerLean
open TauCeti.AlgebraicGeometry Subgroup.CompactifiedQuotient
open Function MulAction Set Paper60.GonalityBridge
open scoped MatrixGroups Pointwise UpperHalfPlane

noncomputable section

private theorem exists_return_matrix (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (hp : 0 < p) (hcop : p.Coprime N) :
    ∃ γ ∈ gammaDelta N Δ, ∃ h ∈ Gamma0 N,
      diagonalScale p * sl2zToPSL2R γ * diagonalScale p = sl2zToPSL2R h := by
  have hcp : IsCoprime (N : ℤ) (p : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop.symm
  obtain ⟨u, k, hk⟩ := hcp
  let c : ℤ := -(u * N)
  have hc : (N : ℤ) ∣ c := ⟨-u, by dsimp [c]; ring⟩
  have hdet : (p : ℤ) * k - c = 1 := by dsimp [c]; linear_combination hk
  let γ := mkSL 1 1 c ((p : ℤ) * k) (by simpa using hdet)
  let h := mkSL p 1 c k (by simpa using hdet)
  have hγ : γ ∈ gammaDelta N Δ := by
    refine mem_gammaDelta_iff.mpr ⟨CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr hc, 1, Δ.one_mem, ?_⟩
    change ((1 : (ZMod N)ˣ) : ZMod N) = ((((p : ℤ) * k) : ℤ) : ZMod N)
    have hc' : (c : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mpr hc
    have hh := congrArg (fun x : ℤ ↦ (x : ZMod N)) hdet
    push_cast at hh
    simpa [hc'] using hh.symm
  have hh : h ∈ Gamma0 N := CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr hc
  refine ⟨γ, hγ, h, hh, ?_⟩
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hs : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR).ne'
  have hss := Real.mul_self_sqrt hpR.le
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  change π (Dm p) * π (ofZ γ) * π (Dm p) = π (ofZ h)
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change (((Dm p * ofZ γ * Dm p : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    NormalizerLean.coe_Dm hp, coe_ofZ_mkSL, coe_ofZ_mkSL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecHead, mul_assoc, hs]
  · field_simp
  · field_simp
    linear_combination -(k : ℝ) * hss

private theorem pow_mem_gammaDelta (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    {h : SL(2, ℤ)} (hh : h ∈ Gamma0 N) :
    h ^ Nat.card (ZMod N)ˣ ∈ gammaDelta N Δ := by
  let a : Gamma0 N := ⟨h, hh⟩
  have hpow : gamma0UnitMap N (a ^ Nat.card (ZMod N)ˣ) = 1 := by
    rw [map_pow, pow_card_eq_one']
  refine Subgroup.mem_map.mpr ⟨a ^ Nat.card (ZMod N)ˣ, ?_, rfl⟩
  change gamma0UnitMap N (a ^ Nat.card (ZMod N)ˣ) ∈ Δ
  rw [hpow]
  exact Δ.one_mem


variable (N p : ℕ) [NeZero N] [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)
  (hg : ¬ p ∣ N)

local notation "G₀" => Analytic.projectiveGroup (gammaDelta N Δ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "T" => divisorOperator N p Δ hg
local notation "q" => (fun z : ℍ ↦ ofQuotient (Γ := G₀) (Quotient.mk'' z))

omit [NeZero N] in
private theorem mem_divisorOperator_step (z : ℍ) (γ : G₀) :
    q (diagonalScale p • (γ • z)) ∈ (T (WeilDivisor.ofPoint (q z))).support := by
  rw [divisorOperator_ofPoint]
  exact (mem_support_doubleCosetPointDivisor_ofQuotient
    (projective_source_le N p Δ) (projective_target_le N p Δ)
    (projective_scale N p Δ (Fact.out : p.Prime).pos
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg)) z _).mpr ⟨γ, rfl⟩

/-- All interior points return to themselves in the same positive number of Hecke steps.
The length is twice the cardinality of the group of units modulo the level. -/
theorem mem_support_iterate_divisorOperator_return (P : X)
    (hP : P ∉ range (ofCusp (Γ := G₀))) :
    P ∈ ((T^[2 * Nat.card (ZMod N)ˣ]) (WeilDivisor.ofPoint P)).support := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨γ, hγ, h, hh, he⟩ :=
    exists_return_matrix N p Δ hp.pos (hp.coprime_iff_not_dvd.mpr hg)
  let γ₀ : G₀ := ⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ hγ⟩
  let f := sl2zToPSL2R h
  obtain ⟨z, rfl⟩ : P ∈ range q := by
    rw [← compl_range_ofQuotient, mem_compl_iff, Classical.not_not] at hP
    obtain ⟨z, rfl⟩ := hP
    induction z using Quotient.inductionOn' with | h z => exact ⟨z, rfl⟩
  let D : ℕ → WeilDivisor X := fun k ↦ (T^[k]) (WeilDivisor.ofPoint (q z))
  have heff (P : X) : 0 ≤ T (WeilDivisor.ofPoint P) :=
    divisorOperator_nonneg N p Δ hg (WeilDivisor.ofPoint_nonneg P)
  have hpath (k : ℕ) : q (f ^ k • z) ∈ (D (2 * k)).support := by
    induction k with
    | zero => simp [D, WeilDivisor.support_ofPoint]
    | succ k ih =>
      have h₁ : q (diagonalScale p • (f ^ k • z)) ∈
          ((T^[1]) (WeilDivisor.ofPoint (q (f ^ k • z)))).support := by
        simpa using mem_divisorOperator_step N p Δ hg (f ^ k • z) 1
      have h₁' := mem_support_iterate_add T heff (m := 2 * k) (n := 1) ih h₁
      have h₂ : q (diagonalScale p • (γ₀ • (diagonalScale p • (f ^ k • z)))) ∈
          ((T^[1]) (WeilDivisor.ofPoint (q (diagonalScale p • (f ^ k • z))))).support := by
        simpa using mem_divisorOperator_step N p Δ hg (diagonalScale p • (f ^ k • z)) γ₀
      have h₂' := mem_support_iterate_add T heff (m := 2 * k + 1) (n := 1) h₁' h₂
      have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hpow : f ^ (k + 1) • z = diagonalScale p • (γ₀ •
          (diagonalScale p • (f ^ k • z))) := calc
        _ = f • (f ^ k • z) := by rw [pow_succ', mul_smul]
        _ = _ := by
          change sl2zToPSL2R h • (f ^ k • z) = diagonalScale p • (sl2zToPSL2R γ •
            (diagonalScale p • (f ^ k • z)))
          nth_rw 1 [← he]
          simp only [mul_smul]
      rw [hpow, hlen]
      exact h₂'
  let k := Nat.card (ZMod N)ˣ
  have hf : f ^ k ∈ G₀ := by
    change sl2zToPSL2R h ^ k ∈ (gammaDelta N Δ).map sl2zToPSL2R
    rw [← map_pow]
    exact Subgroup.mem_map_of_mem _ (pow_mem_gammaDelta N Δ hh)
  have hq : q (f ^ k • z) = q z := by
    exact congrArg ofQuotient (Quotient.sound (orbitRel_apply.mpr (mem_orbit z (⟨f ^ k, hf⟩ : G₀))))
  have hret := hpath k
  change q (f ^ k • z) ∈ ((T^[2 * k]) (WeilDivisor.ofPoint (q z))).support at hret
  rwa [hq] at hret

/-- The uniform return period is positive. -/
theorem divisorOperator_return_period_pos (N : ℕ) [NeZero N] :
    0 < 2 * Nat.card (ZMod N)ˣ := by
  have := Nat.card_pos (α := (ZMod N)ˣ)
  omega


/-- For an interior point, the support cardinalities of the iterated Hecke
divisors are unbounded. -/
theorem exists_lt_support_card_iterate_divisorOperator (P : X)
    (hP : P ∉ range (ofCusp (Γ := G₀))) (B : ℕ) :
    ∃ n, B < ((T^[n]) (WeilDivisor.ofPoint P)).support.card :=
  exists_lt_support_card_of_infinite_forwardDivisorOrbit T
    (fun P ↦ divisorOperator_nonneg N p Δ hg (WeilDivisor.ofPoint_nonneg P))
    (divisorOperator_return_period_pos N)
    (mem_support_iterate_divisorOperator_return N p Δ hg P hP)
    (fun h ↦ hP ((finite_forwardDivisorOrbit_iff_cusp N p Δ hg P).mp h)) B

/-- Equivariance and the twisted Hecke identity imply cusp preservation on the
complex modular curve. -/
theorem mapsTo_cusps_of_twisted_identity (σ u : Equiv.Perm X)
    (hσ : ∀ P, pointDivisor N p Δ hg (σ P) =
      WeilDivisor.pushforward σ (pointDivisor N p Δ hg P))
    (hu : ∀ P, pointDivisor N p Δ hg (u P) =
      WeilDivisor.pushforward (conjugateIterate σ u 1) (pointDivisor N p Δ hg P)) :
    MapsTo u (range (ofCusp (Γ := G₀))) (range (ofCusp (Γ := G₀))) := by
  apply mapsTo_of_return_of_infinite_forwardDivisorOrbit T
    (fun P ↦ divisorOperator_nonneg N p Δ hg (WeilDivisor.ofPoint_nonneg P))
    σ u hσ hu (finite_range _)
  · rintro _ ⟨C, rfl⟩
    exact pointDivisor_cusp_support N p Δ hg C
  · intro P hP
    exact ⟨_, divisorOperator_return_period_pos N,
      mem_support_iterate_divisorOperator_return N p Δ hg P hP⟩
  · intro P hP h
    exact hP ((finite_forwardDivisorOrbit_iff_cusp N p Δ hg P).mp h)

end

end Paper60.Hecke
