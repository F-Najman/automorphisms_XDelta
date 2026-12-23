import CheckHeckeMixedTrace

/-! # The two mixed trace identities on the arithmetic Tate module

Use the bare correspondence here. Its operator is the inverse diamond
times the standard Hecke operator. Its transpose is the standard operator.
Consequently the second automorphism is the ordinary Galois conjugate.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ
local notation "F" => fun s : Gal => (JH.tateGaloisRep N Δ p s).baseChange k
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "conj" => arithmeticAutGaloisConj N Δ


variable (hg : ¬ ℓ ∣ N)
local notation "B" => act (D (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace k W

omit [NeZero N] in
theorem tateAut_mul_inv (a : Fa ≃ₐ[ℚbar] Fa) :
    act a * act a⁻¹ = 1 := by
  rw [← act_mul_rev, inv_mul_cancel]
  let f := (Module.End.baseChangeHom ℤ_[p] k (TateModule p (JH N Δ))).toMonoidHom.comp
    (TateModule.rep p (JH N Δ) (Fa ≃ₐ[ℚbar] Fa))
  change f ((1 : Fa ≃ₐ[ℚbar] Fa)⁻¹) = 1
  rw [inv_one, map_one]

variable [IsAlgClosed k]
variable {I C : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
variable (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
local notation "S" => LinearMap.range R.embedding

omit [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)] in
/-- All arithmetic automorphisms preserve the strong subspace, even when
the complementary part is too large for automorphism detection. -/
theorem tateAut_mem_strong (a : Fa ≃ₐ[ℚbar] Fa) (x : W) (hx : x ∈ S) :
    act a x ∈ S := by
  obtain ⟨L, _, ha⟩ := exists_finiteGalois_fourierAut_definition N Δ κ a
  obtain ⟨L', hLL', χ, hP⟩ := R.cm_characters L
  let H := L'.toIntermediateField.fixingSubgroup
  have : H.Normal := inferInstanceAs L'.toIntermediateField.fixingSubgroup.Normal
  have : ∀ i, Representation.IsIrreducible ((R.representations i).comp H.subtype) :=
    R.irreducible_restriction L'
  have ha' (t : H) : arithmeticAutGaloisConj N Δ t a = a := ha t (hLL' t.property)
  have hstable := intermediateJacobianAutTate_preserves_range_of_character_quotient
    N Δ p k R.representations H R.dimension_two R.embedding (fun t => R.map_galois t)
    R.cmProjection R.ker_cmProjection χ hP a ha'

  obtain ⟨y, rfl⟩ := hx
  exact hstable y

variable (hne : ℓ ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hs : A.IsFrobeniusAt s ℓ)

include hg R hne hA hs in
/-- Proposition 4.1(b), before applying positivity and the intersection
formula. E may be any projection onto the strong part. -/
theorem tateMixedTrace_identity (E : Module.End k W)
    (hE : ∀ x, E x ∈ S) (hfix : ∀ x ∈ S, E x = x) (a : Fa ≃ₐ[ℚbar] Fa) :
    let b := conj s a
    mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹) + 2 * tr (T * B) =
      4 * tr (T * B * E) +
        tr ((act a⁻¹ * T + T * act b⁻¹) * (B * act a + act b * B) * (1 - E)) := by
  let hb := inverseDiamondHecke_mem_strong_range N Δ p k ℓ κ R hg hne A hA s hs
  have ht (x : W) (hx : x ∈ S) : T x ∈ S := by
    have h := tateAut_mem_strong N Δ p k κ R (D (primeDiamond hg))⁻¹ _ (hb x hx)
    change (act ((D (primeDiamond hg))⁻¹) * act (D (primeDiamond hg))) (T x) ∈ S at h
    rw [show act ((D (primeDiamond hg))⁻¹) * act (D (primeDiamond hg)) = 1 from
      by simpa only [inv_inv] using tateAut_mul_inv N Δ p k ((D (primeDiamond hg))⁻¹)] at h
    exact h
  exact mixedHeckeTrace_identity S E B T _ _ _ _ (tateAut_mul_inv N Δ p k a)
    (by simpa only [inv_inv] using tateAut_mul_inv N Δ p k (conj s a)⁻¹)
    hE hfix (tateAut_mem_strong N Δ p k κ R a) (tateAut_mem_strong N Δ p k κ R a⁻¹)
    (fun x hx => ht _ (hb x hx))
    (inverseDiamondHecke_on_strong_range N Δ p k ℓ κ R hg hne A hA s hs a)

variable [CharZero k] [Fintype C]
local notation "g" => Paper60.Analytic.genus (gammaDelta N Δ)

include hg R hne hA hs in
/-- With the numerical bound the identity holds on the entire Tate module. -/
theorem bareHeckeTate_of_small (hsmall : Fintype.card C < g - 1)
    (a : Fa ≃ₐ[ℚbar] Fa) : B * act a = act (conj s a) * B := by
  let d := primeDiamond hg
  let c := conj s⁻¹ a
  have hd := fourierAut_diamond_square N Δ p k κ R hsmall c s
  dsimp only [cyclotomicDiamondConj] at hd
  rw [map_mul, levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA s hs, map_mul] at hd
  have he : conj (s * s) c = (D d)⁻¹ * c * D d := by
    calc
      _ = (D d * D d)⁻¹ * (D d * D d * conj (s * s) c * (D d * D d)⁻¹) * (D d * D d) := by group
      _ = _ := by rw [show D d * D d * conj (s * s) c * (D d * D d)⁻¹ = D d * c * (D d)⁻¹ from hd]; group
  have inv : D d * conj s a = c * D d := by
    rw [show conj s a = (D d)⁻¹ * c * D d from by
      simpa only [c, arithmeticAutGaloisConj_comp, mul_inv_cancel_right] using he]
    group
  have hact : act (D d) * act c = act (conj s a) * act (D d) := by
    rw [← act_mul_rev, ← act_mul_rev, inv]
  rw [inverseDiamond_mul_heckeTate_eq N Δ p k ℓ hg hne A hA s hs]
  apply LinearMap.ext
  intro x
  have hcov (t : Gal) : F t (act a x) = act (conj t a) (F t x) :=
    LinearMap.congr_fun (intermediateJacobianAutTate_galois_covariance N Δ p k t a) x
  change F s (act a x) + ℓ • act (D d) (F s⁻¹ (act a x)) =
    act (conj s a) (F s x + ℓ • act (D d) (F s⁻¹ x))
  rw [hcov, hcov, map_add, map_nsmul]
  exact congrArg (fun y => act (conj s a) (F s x) + ℓ • y) (LinearMap.congr_fun hact (F s⁻¹ x))

include hg R hne hA hs in
theorem tateMixedTrace_of_small (hsmall : Fintype.card C < g - 1) (a : Fa ≃ₐ[ℚbar] Fa) :
    let b := conj s a
    mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹) = 2 * tr (T * B) :=
  mixedHeckeTrace_of_eq B T _ _ _ _ (tateAut_mul_inv N Δ p k a)
    (by simpa only [inv_inv] using tateAut_mul_inv N Δ p k (conj s a)⁻¹)
    (bareHeckeTate_of_small N Δ p k ℓ hg κ R hne A hA s hs hsmall a)

#print axioms tateAut_mem_strong
#print axioms tateMixedTrace_identity
#print axioms bareHeckeTate_of_small
#print axioms tateMixedTrace_of_small

end
end Paper60.OggPort
