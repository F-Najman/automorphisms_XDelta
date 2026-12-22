import S3Tate

/-! Compare endomorphisms of the arithmetic Picard group on precisely
the subgroup of points of the complementary factor. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SectionThree

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison
open AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped TensorProduct Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "J" => JH N Δ
local notation "EndJ" => AddMonoid.End (JH N Δ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "Ev" => extendedAction Δ p K
local notation "act" => intermediateJacobianAutTate N Δ p K
local notation "D" => arithmeticDiamond N Δ

/-- Pushforward by the automorphism whose pullback on functions is a. -/
def move (a : Ga) : EndJ :=
  DistribSMul.toAddMonoidHom (JH N Δ) (SemilinearAut.ofAlgAut a⁻¹)

theorem move_algebraic (I : PicModel ↥(xHFunctionFieldBar N Δ)) (a : Ga) :
    I.fourier.Algebraic (move a) := I.automorphism _

omit [NeZero N] in
theorem move_mul (a b : Ga) : move (a * b) = move b * move a := by
  ext x
  change SemilinearAut.ofAlgAut (a*b)⁻¹ • x =
    SemilinearAut.ofAlgAut b⁻¹ • SemilinearAut.ofAlgAut a⁻¹ • x
  rw [mul_inv_rev, map_mul, mul_smul]

omit [NeZero N] in
theorem tate_move (a : Ga) : Ev (move a) = act a := by
  rfl

variable (A : CMOperator Δ)

local notation "U" => complement A.scale A.op

theorem complement_stable {v : EndJ}
    (halg : ∀ I : PicModel ↥(xHFunctionFieldBar N Δ), I.fourier.Algebraic v)
    (x : J) (hx : x ∈ (U).range) : v x ∈ (U).range := by
  obtain ⟨I,hI⟩ := exists_fourier_model N Δ
  have hc := I.fourier.central hI A
    (I.fourier.eval_algebraic I.all_generators A.evaluation) (halg I)
  obtain ⟨y,rfl⟩ := hx
  refine ⟨v y, ?_⟩
  have h : A.op (v y) = v (A.op y) := DFunLike.congr_fun hc.eq y
  change A.scale • (v y) - A.op (v y) = v (A.scale • y - A.op y)
  rw [map_sub, map_zsmul, h]

theorem extended_faithful (I : PicModel ↥(xHFunctionFieldBar N Δ)) {u v : EndJ}
    (hu : I.fourier.Algebraic u) (hv : I.fourier.Algebraic v) (h : Ev u = Ev v) : u = v := by
  let V := TateModule p (JH N Δ)
  let : Module.Free ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  let : FaithfulSMul ℤ_[p] K := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
    exact (algebraMap ℚ_[p] K).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])
  let : Module.Flat ℤ_[p] K := Module.Flat.trans ℤ_[p] ℚ_[p] K
  exact I.fourier.tate_faithful p hu hv (LinearMap.baseChangeHom_injective ℤ_[p] V K h)

/-- The Tate equality is required only on the indicated range. -/
theorem eq_on_nonCM (I : PicModel ↥(xHFunctionFieldBar N Δ)) {u v : EndJ}
    (hu : I.fourier.Algebraic u) (hv : I.fourier.Algebraic v)
    (h : ∀ x ∈ LinearMap.range (Ev U), Ev u x = Ev v x)
    (x : J) (hx : x ∈ (U).range) : u x = v x := by
  have hU := I.fourier.eval_algebraic I.all_generators A.other_evaluation
  have eq : u * U = v * U := by
    apply extended_faithful (p := p) I (hu.mul hU) (hv.mul hU)
    rw [map_mul,map_mul]
    exact LinearMap.ext (fun y => h _ ⟨y,rfl⟩)
  obtain ⟨y,rfl⟩ := hx
  exact DFunLike.congr_fun eq y

variable (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
local notation "c" => cyclotomicDiamondConj N Δ κ

/-- All three statements on the actual divisor classes. No numerical CM
bound, no auxiliary prime and no field of definition of a are assumed. -/
theorem picard32 (a : Ga) (x : J) (hx : x ∈ (U).range) :
    (∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → move (c s a) x = move a x) ∧
    (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
      move (D d * a * (D d)⁻¹) x = move (c s a) x) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N), ∀ s : Gal,
      levelCyclotomicCharacter N κ s = primeDiamond hg →
      heckeOperatorHAlong Qbar N Δ ℓ (move a x) = move (c s a) (heckeOperatorHAlong Qbar N Δ ℓ x) := by
  obtain ⟨I,-⟩ := exists_fourier_model N Δ
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (N + 1)
  let : Fact p.Prime := ⟨hpr⟩
  have hn : ¬ p ∣ N := fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos _) h)) hp
  refine ⟨fun s hs => eq_on_nonCM (p := p) A I (move_algebraic _ _) (move_algebraic _ _)
      (fun y hy => (tate32 κ A hn a y hy).1 s hs) x hx,
    fun d s hs => eq_on_nonCM (p := p) A I (move_algebraic _ _) (move_algebraic _ _)
      (fun y hy => (tate32 κ A hn a y hy).2.1 d s hs) x hx, ?_⟩
  intro ℓ hl hg s hs
  obtain ⟨r,hr,hrr⟩ := Nat.exists_infinite_primes (N + ℓ + 1)
  let : Fact r.Prime := ⟨hrr⟩
  have hnr : ¬ r ∣ N := fun hd => by have := Nat.le_of_dvd (NeZero.pos _) hd; omega
  refine eq_on_nonCM (p := r) A I ((I.heckeAlong ℓ).mul (move_algebraic _ a))
    ((move_algebraic _ (c s a)).mul (I.heckeAlong ℓ)) ?_ x hx
  intro y hy
  rw [map_mul, map_mul, tate_move, tate_move]
  exact (tate32 κ A hnr a y hy).2.2 ℓ hg (by omega) s hs

#print axioms picard32
#print axioms complement_stable

end
end Paper60.SectionThree

