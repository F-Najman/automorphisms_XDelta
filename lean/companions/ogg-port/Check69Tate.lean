import Check69Hecke
import Check84Count
import CheckHecke127Special
import CheckIntersectionWeil
import CheckFullNormTrace
import CheckDiamondRealization

/-! # Two tame-prime counts for X₀(69)

The classical traces on S₂ are 6 and 2. Transfer the polynomials and
traces to the rational 2-adic Tate module, then use the Frobenius
similitude pairing to recover the two Frobenius traces. The good-prime
point-count theorem gives 12 and 40 rational places, respectively. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.X69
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
local notation "Δ" => (⊤ : Subgroup (ZMod 69)ˣ)
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH 69 Δ)
local notation "S" => SH (gammaDelta 69 Δ)
local notation "Γ" => CohCarrier.GammaH 69 Δ

private theorem finite_tate : FiniteDimensional ℚ_[2] V :=
  Module.finite_of_finrank_pos (by
    rw [finrank_arithmeticJacobianTate_eq_twice_analyticGenus, X0Batch.Cover69.base_genus]
    decide)

private theorem dia (d : (ZMod 69)ˣ) : op 69 Δ 2 (.dia d) = 1 := by
  obtain ⟨r, _, hd, hk⟩ := exists_eval 69 Δ 2 (by decide : Nat.Prime 17) (by decide)
  have hc := (DiamondCompare.eval_diamond 69 Δ d).trans
    (DiamondCompare.diamond_trivial 69 Δ d (Subgroup.mem_top _))
  have he := hk (MvPolynomial.X (.inr d) - 1)
    (DiamondCompare.eval_kernel 69 Δ _ (by rw [map_sub, map_one, hc, sub_self]))
  rwa [map_sub, hd, map_one, sub_eq_zero] at he

section Comparison
variable {p : ℕ} [NeZero p] (hp : p.Prime) (hg : ¬ p ∣ 69) (hne : p ≠ 2)
local notation "Tp" => X69Hecke.T p
local notation "Hp" => op 69 Δ 2 (CohCarrier.Gen.T p hp (by simp : p ∉ (∅ : Set ℕ)) hg)

private theorem hecke_trace (n : ℤ) (ht : LinearMap.trace ℂ S Tp = (n : ℂ)) :
    LinearMap.trace ℚ_[2] V Hp = ((n+n : ℤ) : ℚ_[2]) := by
  let j : GoodHeckeGen 69 ∅ := .inl ⟨p,hp,hg,by simp⟩
  let U := CuspForm (CohCarrier.GammaH 69 Δ) 2
  let C := cuspHeckeGenerator 69 Δ ∅ j
  let e := DiamondCompare.identify 69 Δ
  have he : e.conj C = Tp := by
    change e.conjRingEquiv (cuspHeckeGenerator 69 Δ ∅ j) = _
    rw [← cuspHeckeEval_X]
    exact DiamondCompare.eval_hecke 69 Δ hp hg
  have ht' : LinearMap.trace ℂ U C = (n : ℂ) := by rw [← LinearMap.trace_conj' _ e, he, ht]
  obtain ⟨m, A, eC, eT, hC, hT⟩ := exists_integral_goodOperator_matrices 69 Δ ∅ 2 ℚ_[2]
  let : FiniteDimensional ℂ U := finiteDimensional_intermediateCuspForms 69 Δ
  have h := trace_integer_matrix eC (A j) (LinearMap.prodMap C C) (hC j)
  rw [LinearMap.trace_prodMap', ht'] at h
  have hz : (A j).trace = n+n := by
    apply Int.cast_injective (α := ℂ)
    rw [← h, Int.cast_add]
  rw [trace_integer_matrix eT (A j).transpose Hp (hT j), Matrix.trace_transpose, hz]

variable (A : ValuationSubring Qb) (hA : A.LiesOverPrime p)
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ p)
local notation "F" => frob 69 Δ 2 σ

omit [NeZero p] in
include hne hA hσ in
private theorem frob_quadratic : F ^ 2 - Hp * F + (p : Module.End ℚ_[2] V) = 0 := by
  have h := quadratic 69 Δ 2 σ hp hg hne A hA hσ
  rw [dia, one_mul] at h
  exact h

include hp hg hne hA hσ in
private theorem frob_trace (n : ℤ) (ht : LinearMap.trace ℂ S Tp = (n : ℂ)) :
    LinearMap.trace ℚ_[2] V F = (n : ℚ_[2]) := by
  let : FiniteDimensional ℚ_[2] V := finite_tate
  obtain ⟨e, _, _, _, he, hf, _⟩ :=
    exists_diamondCyclotomicSimilitudePairing_rationalTateModule_jH 69 2 Δ
      (heckeDiamondInputsHAll 69 Δ)
  have hsim := hf p hp hg hne A hA σ hσ
  let d := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hg)
  change ∀ x y, e (op 69 Δ 2 (.dia d) (F x)) (F y) = (p : ℚ_[2]) * e x y at hsim
  rw [dia] at hsim
  have hu : IsUnit F :=
    (Group.isUnit σ).map (rationalGaloisRep 2 (JH 69 Δ) (Qb ≃ₐ[ℚ] Qb))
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

namespace P17

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local notation "T" => X69Hecke.T 17
private theorem hp : Nat.Prime 17 := by decide
private theorem hg : ¬ 17 ∣ 69 := by decide
abbrev H : Module.End ℚ_[2] V := op 69 Δ 2 (.T 17 hp (by simp) hg)

theorem genus_ge : 2 ≤ Analytic.genus (gammaDelta 69 Δ) := by
  rw [X0Batch.Cover69.base_genus]
  decide

theorem finiteV : FiniteDimensional ℚ_[2] V := finite_tate

theorem quintic (ha : (T - 4) * (T^2 - 6*T + 4) * (T^2 + 10*T + 20) = 0) :
    (H - 4) * (H^2 - 6*H + 4) * (H^2 + 10*H + 20) = 0 := by
  obtain ⟨r, ht, _, hk⟩ := exists_eval 69 Δ 2 hp hg
  let t : MvPolynomial (GoodHeckeGen 69 ∅) ℤ := MvPolynomial.X (.inl ⟨17,hp,hg,by simp⟩)
  have he : DiamondCompare.eval 69 Δ t = T := DiamondCompare.eval_hecke 69 Δ hp hg
  have h := hk ((t - 4) * (t^2 - 6*t + 4) * (t^2 + 10*t + 20)) (DiamondCompare.eval_kernel 69 Δ _ (by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, he, ha]))
  have hrt : r t = H := ht
  simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, hrt] using h

theorem frob_quad (A : ValuationSubring Qb) (hA : A.LiesOverPrime 17)
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 17) :
    frob 69 Δ 2 σ ^ 2 - H * frob 69 Δ 2 σ + 17 = 0 :=
  frob_quadratic hp hg (by decide) A hA σ hσ

theorem rational_places (A : ValuationSubring Qb) (hA : A.LiesOverPrime 17)
    [CharP (ResidueField A) 17] [IsAlgClosed (ResidueField A)]
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 17) :
    Nat.card {v : Place (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) //
      qExpArithFrobC 17 (ResidueField A) Γ • v = v} = 12 := by
  have hh := (frob_trace hp hg (by decide) A hA σ hσ 6
    (by simpa using X69Hecke.trace_T17)).symm.trans
      (frobenius_point_count 69 Δ hg A hA 2 (by decide) σ hσ)
  apply Nat.cast_injective (R := ℚ_[2])
  push_cast at hh ⊢
  linear_combination hh

end P17

namespace P41

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩
local notation "T" => X69Hecke.T 41
private theorem hp : Nat.Prime 41 := by decide
private theorem hg : ¬ 41 ∣ 69 := by decide
abbrev H : Module.End ℚ_[2] V := op 69 Δ 2 (.T 41 hp (by simp) hg)

theorem genus_ge : 2 ≤ Analytic.genus (gammaDelta 69 Δ) := by
  rw [X0Batch.Cover69.base_genus]
  decide

theorem finiteV : FiniteDimensional ℚ_[2] V := finite_tate

theorem quintic (ha : (T - 2) * (T^2 - 2*T - 19) * (T^2 + 4*T - 76) = 0) :
    (H - 2) * (H^2 - 2*H - 19) * (H^2 + 4*H - 76) = 0 := by
  obtain ⟨r, ht, _, hk⟩ := exists_eval 69 Δ 2 hp hg
  let t : MvPolynomial (GoodHeckeGen 69 ∅) ℤ := MvPolynomial.X (.inl ⟨41,hp,hg,by simp⟩)
  have he : DiamondCompare.eval 69 Δ t = T := DiamondCompare.eval_hecke 69 Δ hp hg
  have h := hk ((t - 2) * (t^2 - 2*t - 19) * (t^2 + 4*t - 76)) (DiamondCompare.eval_kernel 69 Δ _ (by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, he, ha]))
  have hrt : r t = H := ht
  simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, hrt] using h

theorem frob_quad (A : ValuationSubring Qb) (hA : A.LiesOverPrime 41)
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 41) :
    frob 69 Δ 2 σ ^ 2 - H * frob 69 Δ 2 σ + 41 = 0 :=
  frob_quadratic hp hg (by decide) A hA σ hσ

theorem rational_places (A : ValuationSubring Qb) (hA : A.LiesOverPrime 41)
    [CharP (ResidueField A) 41] [IsAlgClosed (ResidueField A)]
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 41) :
    Nat.card {v : Place (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ) //
      qExpArithFrobC 41 (ResidueField A) Γ • v = v} = 40 := by
  have hh := (frob_trace hp hg (by decide) A hA σ hσ 2
    (by simpa using X69Hecke.trace_T41)).symm.trans
      (frobenius_point_count 69 Δ hg A hA 2 (by decide) σ hσ)
  apply Nat.cast_injective (R := ℚ_[2])
  push_cast at hh ⊢
  linear_combination hh

end P41

end
end Paper60.X69

#print axioms Paper60.X69.P17.quintic
#print axioms Paper60.X69.P41.quintic
#print axioms Paper60.X69.P17.rational_places
#print axioms Paper60.X69.P41.rational_places
#print axioms Paper60.X69.P17.frob_quad
#print axioms Paper60.X69.P41.frob_quad
#print axioms Paper60.X69.P17.finiteV
#print axioms Paper60.X69.P41.finiteV
#print axioms Paper60.X69.P17.genus_ge
#print axioms Paper60.X69.P41.genus_ge
