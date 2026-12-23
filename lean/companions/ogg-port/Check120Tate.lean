import Check120Hecke
import Paper60.OpusFour.Unramified120
import Check84Count
import CheckHecke127Special
import CheckIntersectionWeil
import CheckFullNormTrace
import CheckDiamondRealization

/-! # Two tame-prime counts for X₀(120)

The traces of T₁₂₇ and T₁₄₉ on S₂ are −16 and 38. Transfer the annihilating
polynomials and traces to the rational 2-adic Tate module, then use the
Frobenius similitude pairing to recover the two Frobenius traces. The
good-prime point-count theorem gives 144 and 112 rational places, respectively. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.X120
open ModularCurve AlgebraicCurve IsLocalRing Paper60.OggHecke Paper60.OggPort
open IndependentWork.HeckeInclusion TateRealization Paper60.Specialization
open scoped TensorProduct
noncomputable section

-- The following two linear-algebra helpers also occur privately in Check84Tate.
private theorem trace_integer_matrix {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (e : V ≃ₗ[K] (Fin n → K)) (A : Matrix (Fin n) (Fin n) ℤ) (F : Module.End K V)
    (h : ∀ x, e (F x) = (A.map (Int.castRingHom K)).mulVec (e x)) :
    LinearMap.trace K V F = (A.trace : K) := by
  have he : e.conj F = Matrix.toLin' (A.map (Int.castRingHom K)) := by
    refine LinearMap.ext fun x => ?_
    change e (F (e.symm x)) = (A.map (Int.castRingHom K)).mulVec x
    rw [h, e.apply_symm_apply]
  rw [← LinearMap.trace_conj' F e, he, Matrix.trace_toLin'_eq,
    ← AddMonoidHom.map_trace]
  rfl

private theorem trace_eq_of_adjoint {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (e : LinearMap.BilinForm K X) (he : e.SeparatingLeft)
    (F G : Module.End K X) (ha : ∀ x y, e (F x) y = e x (G y)) :
    LinearMap.trace K X F = LinearMap.trace K X G := by
  let φ := e.toDual (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft he)
  have hc : φ.conj F = Module.Dual.transpose G := by
    refine LinearMap.ext fun l ↦ LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := φ.surjective l
    change φ (F (φ.symm (φ x))) y = φ x (G y)
    rw [φ.symm_apply_apply]
    exact ha x y
  rw [← LinearMap.trace_conj' F φ, hc, LinearMap.trace_transpose']

local notation "Qb" => AlgebraicClosure ℚ
local notation "Δ" => (⊤ : Subgroup (ZMod 120)ˣ)
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH 120 Δ)
local notation "S" => SH (gammaDelta 120 Δ)
local notation "Γ" => CohCarrier.GammaH 120 Δ

private theorem finite_tate : FiniteDimensional ℚ_[2] V :=
  Module.finite_of_finrank_pos (by
    rw [finrank_arithmeticJacobianTate_eq_twice_analyticGenus, OpusFour.Unramified120.base_genus]
    decide)

private theorem dia (d : (ZMod 120)ˣ) : op 120 Δ 2 (.dia d) = 1 := by
  obtain ⟨r, _, hd, hk⟩ := exists_eval 120 Δ 2 (by decide : Nat.Prime 127) (by decide)
  have hc := (DiamondCompare.eval_diamond 120 Δ d).trans
    (DiamondCompare.diamond_trivial 120 Δ d (Subgroup.mem_top _))
  have he := hk (MvPolynomial.X (.inr d) - 1)
    (DiamondCompare.eval_kernel 120 Δ _ (by rw [map_sub, map_one, hc, sub_self]))
  rwa [map_sub, hd, map_one, sub_eq_zero] at he

section Comparison
variable {p : ℕ} [NeZero p] (hp : p.Prime) (hg : ¬ p ∣ 120) (hne : p ≠ 2)
local notation "Tp" => X120Hecke.T p
local notation "Hp" => op 120 Δ 2 (CohCarrier.Gen.T p hp (by simp : p ∉ (∅ : Set ℕ)) hg)

private theorem hecke_trace (n : ℤ) (ht : LinearMap.trace ℂ S Tp = (n : ℂ)) :
    LinearMap.trace ℚ_[2] V Hp = ((n+n : ℤ) : ℚ_[2]) := by
  let j : GoodHeckeGen 120 ∅ := .inl ⟨p,hp,hg,by simp⟩
  let U := CuspForm (CohCarrier.GammaH 120 Δ) 2
  let C := cuspHeckeGenerator 120 Δ ∅ j
  let e := DiamondCompare.identify 120 Δ
  have he : e.conj C = Tp := by
    change e.conjRingEquiv (cuspHeckeGenerator 120 Δ ∅ j) = _
    rw [← cuspHeckeEval_X]
    exact DiamondCompare.eval_hecke 120 Δ hp hg
  have ht' : LinearMap.trace ℂ U C = (n : ℂ) := by rw [← LinearMap.trace_conj' _ e, he, ht]
  obtain ⟨m, A, eC, eT, hC, hT⟩ := exists_integral_goodOperator_matrices 120 Δ ∅ 2 ℚ_[2]
  let : FiniteDimensional ℂ U := finiteDimensional_intermediateCuspForms 120 Δ
  have h := trace_integer_matrix eC (A j) (LinearMap.prodMap C C) (hC j)
  rw [LinearMap.trace_prodMap', ht'] at h
  have hz : (A j).trace = n+n := by
    apply Int.cast_injective (α := ℂ)
    rw [← h, Int.cast_add]
  rw [trace_integer_matrix eT (A j).transpose Hp (hT j), Matrix.trace_transpose, hz]

variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime p)
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ p)
local notation "F" => frob 120 Δ 2 σ

omit [NeZero p] in
include hne hA hσ in
private theorem frob_quadratic : F ^ 2 - Hp * F + (p : Module.End ℚ_[2] V) = 0 := by
  have h := quadratic 120 Δ 2 σ hp hg hne A hA hσ
  rw [dia, one_mul] at h
  exact h

include hp hg hne hA hσ in
private theorem frob_trace (n : ℤ) (ht : LinearMap.trace ℂ S Tp = (n : ℂ)) :
    LinearMap.trace ℚ_[2] V F = (n : ℚ_[2]) := by
  let : FiniteDimensional ℚ_[2] V := finite_tate
  obtain ⟨e, _, _, _, he, hf, _⟩ :=
    exists_diamondCyclotomicSimilitudePairing_rationalTateModule_jH 120 2 Δ
      (heckeDiamondInputsHAll 120 Δ)
  have hsim := hf p hp hg hne A hA σ hσ
  let d := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hg)
  change ∀ x y, e (op 120 Δ 2 (.dia d) (F x)) (F y) = (p : ℚ_[2]) * e x y at hsim
  rw [dia] at hsim
  have hu : IsUnit F :=
    (Group.isUnit σ).map (rationalGaloisRep 2 (JH 120 Δ) (Qb ≃ₐ[ℚ] Qb))
  have htr : LinearMap.trace ℚ_[2] V F = LinearMap.trace ℚ_[2] V (Hp - F) := by
    refine trace_eq_of_adjoint e he _ _ ?_
    intro x z
    obtain ⟨y, rfl⟩ := ((Module.End.isUnit_iff F).mp hu).2 z
    have h : (Hp - F) * F = (p : Module.End ℚ_[2] V) := by
      rw [sub_mul, ← pow_two]
      rw [← sub_eq_zero, ← neg_eq_zero, ← frob_quadratic hp hg hne A hA σ hσ]
      abel
    change e (F x) (F y) = e x (((Hp - F) * F) y)
    rw [h, natCast_apply_eq_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2]]
    exact hsim x y
  rw [map_sub, hecke_trace hp hg n ht, Int.cast_add] at htr
  linear_combination htr / 2

end Comparison

namespace P127

local instance : Fact (Nat.Prime 127) := ⟨by decide⟩
local notation "T" => X120Hecke.T 127
private theorem hp : Nat.Prime 127 := by decide
private theorem hg : ¬ 127 ∣ 120 := by decide
abbrev H : Module.End ℚ_[2] V := op 120 Δ 2 (.T 127 hp (by simp) hg)

theorem genus_ge : 2 ≤ Analytic.genus (gammaDelta 120 Δ) := by
  rw [OpusFour.Unramified120.base_genus]
  decide

theorem finiteV : FiniteDimensional ℚ_[2] V := finite_tate

theorem quintic (ha : (T - 20) * (T - 2) * (T + 4) * (T + 8) * (T + 12) = 0) :
    (H - 20) * (H - 2) * (H + 4) * (H + 8) * (H + 12) = 0 := by
  obtain ⟨r, ht, _, hk⟩ := exists_eval 120 Δ 2 hp hg
  let t : MvPolynomial (GoodHeckeGen 120 ∅) ℤ := MvPolynomial.X (.inl ⟨127,hp,hg,by simp⟩)
  have he : DiamondCompare.eval 120 Δ t = T := DiamondCompare.eval_hecke 120 Δ hp hg
  have h := hk ((t - 20) * (t - 2) * (t + 4) * (t + 8) * (t + 12))
    (DiamondCompare.eval_kernel 120 Δ _ (by
      simp only [map_mul, map_add, map_sub, map_ofNat, he, ha]))
  have hrt : r t = H := ht
  simpa only [map_mul, map_add, map_sub, map_ofNat, hrt] using h

theorem frob_quad (A : ValuationSubring Qb) (hA : A.LiesOverPrime 127)
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 127) :
    frob 120 Δ 2 σ ^ 2 - H * frob 120 Δ 2 σ + 127 = 0 :=
  frob_quadratic hp hg (by decide) A hA σ hσ

theorem rational_places (A : ValuationSubring Qb) (hA : A.LiesOverPrime 127)
    [CharP (ResidueField A) 127] [IsAlgClosed (ResidueField A)]
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 127) :
    Nat.card {v : Place (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) //
      qExpArithFrobC 127 (ResidueField A) Γ • v = v} = 144 := by
  have hh := (frob_trace hp hg (by decide) A hA σ hσ (-16)
    (by simpa using X120Hecke.trace_T127)).symm.trans
      (frobenius_point_count 120 Δ hg A hA 2 (by decide) σ hσ)
  apply Nat.cast_injective (R := ℚ_[2])
  push_cast at hh ⊢
  linear_combination hh

end P127

namespace P149

local instance : Fact (Nat.Prime 149) := ⟨by decide⟩
local notation "T" => X120Hecke.T 149
private theorem hp : Nat.Prime 149 := by decide
private theorem hg : ¬ 149 ∣ 120 := by decide
abbrev H : Module.End ℚ_[2] V := op 120 Δ 2 (.T 149 hp (by simp) hg)

theorem genus_ge : 2 ≤ Analytic.genus (gammaDelta 120 Δ) := by
  rw [OpusFour.Unramified120.base_genus]
  decide

theorem finiteV : FiniteDimensional ℚ_[2] V := finite_tate

theorem quartic (ha : (T - 22) * (T - 14) * (T + 6) * (T + 10) = 0) :
    (H - 22) * (H - 14) * (H + 6) * (H + 10) = 0 := by
  obtain ⟨r, ht, _, hk⟩ := exists_eval 120 Δ 2 hp hg
  let t : MvPolynomial (GoodHeckeGen 120 ∅) ℤ := MvPolynomial.X (.inl ⟨149,hp,hg,by simp⟩)
  have he : DiamondCompare.eval 120 Δ t = T := DiamondCompare.eval_hecke 120 Δ hp hg
  have h := hk ((t - 22) * (t - 14) * (t + 6) * (t + 10))
    (DiamondCompare.eval_kernel 120 Δ _ (by
      simp only [map_mul, map_add, map_sub, map_ofNat, he, ha]))
  have hrt : r t = H := ht
  simpa only [map_mul, map_add, map_sub, map_ofNat, hrt] using h

theorem frob_quad (A : ValuationSubring Qb) (hA : A.LiesOverPrime 149)
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 149) :
    frob 120 Δ 2 σ ^ 2 - H * frob 120 Δ 2 σ + 149 = 0 :=
  frob_quadratic hp hg (by decide) A hA σ hσ

theorem rational_places (A : ValuationSubring Qb) (hA : A.LiesOverPrime 149)
    [CharP (ResidueField A) 149] [IsAlgClosed (ResidueField A)]
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 149) :
    Nat.card {v : Place (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) //
      qExpArithFrobC 149 (ResidueField A) Γ • v = v} = 112 := by
  have hh := (frob_trace hp hg (by decide) A hA σ hσ 38
    (by simpa using X120Hecke.trace_T149)).symm.trans
      (frobenius_point_count 120 Δ hg A hA 2 (by decide) σ hσ)
  apply Nat.cast_injective (R := ℚ_[2])
  push_cast at hh ⊢
  linear_combination hh

end P149

end
end Paper60.X120

#print axioms Paper60.X120.P127.quintic
#print axioms Paper60.X120.P149.quartic
#print axioms Paper60.X120.P127.rational_places
#print axioms Paper60.X120.P149.rational_places
#print axioms Paper60.X120.P127.frob_quad
#print axioms Paper60.X120.P149.frob_quad
#print axioms Paper60.X120.P127.finiteV
#print axioms Paper60.X120.P149.finiteV
#print axioms Paper60.X120.P127.genus_ge
#print axioms Paper60.X120.P149.genus_ge
