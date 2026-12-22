import CMSeparation

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison
open Paper60.OggPort Paper60.OggHecke AlgebraicCurve ModularCurve
open scoped TensorProduct Classical
noncomputable section

/-! An integral Hecke operator on the arithmetic Fourier Jacobian.
No coefficient identification is an input to the final result. -/

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

abbrev PolynomialAt (N : ℕ) := MvPolynomial (GoodHeckeGen N ∅) ℤ

/-- Arithmetic generator on the actual Picard group. -/
def generator (j : GoodHeckeGen N ∅) : AddMonoid.End (JH N Δ) :=
  genOpH N Δ ∅ (TateComparison.toGen N ∅ j)

/-- Evaluation by addition and composition of actual Hecke and diamond correspondences.
The order of composition agrees with the dual action on periods. -/
inductive Evaluates : PolynomialAt N → AddMonoid.End (JH N Δ) → Prop
  | constant (m : ℤ) : Evaluates (MvPolynomial.C m) (m • (1 : AddMonoid.End (JH N Δ)))
  | add {A B u v} : Evaluates A u → Evaluates B v → Evaluates (A + B) (u + v)
  | step {A u} (j : GoodHeckeGen N ∅) : Evaluates A u →
      Evaluates (A * MvPolynomial.X j) (generator Δ j * u)

omit [NeZero N] in
theorem exists_evaluation (A : PolynomialAt N) :
    ∃ u, Evaluates Δ A u := by
  induction A using MvPolynomial.induction_on with
  | C m => exact ⟨_, .constant m⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨_, .add hu hv⟩
  | mul_X a j ha =>
    obtain ⟨u, hu⟩ := ha
    exact ⟨_, .step j hu⟩

section Tate
variable (p : ℕ) [Fact p.Prime]

def tateAction : AddMonoid.End (JH N Δ) →+* Module.End ℤ_[p] (TateModule p (JH N Δ)) where
  toFun := JH.tateEnd N Δ p
  map_zero' := by apply LinearMap.ext; intro x; exact Subtype.ext (funext fun _ => rfl)
  map_one' := map_one _
  map_mul' := map_mul _
  map_add' u v := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun _ => rfl)

def extendedAction (K : Type) [Field K] [Algebra ℤ_[p] K] :
    AddMonoid.End (JH N Δ) →+* Module.End K (K ⊗[ℤ_[p]] TateModule p (JH N Δ)) :=
  (Module.End.baseChangeHom ℤ_[p] K _).toRingHom.comp (tateAction Δ p)

omit [NeZero N] in
theorem extendedAction_apply (K : Type) [Field K] [Algebra ℤ_[p] K]
    (u : AddMonoid.End (JH N Δ)) :
    extendedAction Δ p K u = (JH.tateEnd N Δ p u).baseChange K := rfl
end Tate

variable {Δ}

omit [NeZero N] in
/-- An integral polynomial acts by its evaluated scalar on each simultaneous coordinate. -/
theorem Evaluates.coordinate {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [Algebra ℤ_[p] L] [Algebra ℚ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    {V : Type} [AddCommGroup V] [Module L V]
    (f : (L ⊗[ℤ_[p]] TateModule p (JH N Δ)) →ₗ[L] V)
    (a : GoodHeckeGen N ∅ → L)
    (hf : ∀ j x, f (intermediateGoodTateOperator N Δ ∅ p L j x) = a j • f x)
    {A : PolynomialAt N} {u} (h : Evaluates Δ A u)
    (x : L ⊗[ℤ_[p]] TateModule p (JH N Δ)) :
    f (extendedAction Δ p L u x) = MvPolynomial.eval₂Hom (Int.castRingHom L) a A • f x := by
  induction h with
  | constant m =>
    rw [map_zsmul, map_one, LinearMap.smul_apply, map_zsmul, MvPolynomial.eval₂Hom_C]
    simp [Int.cast_smul_eq_zsmul L]
  | add _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, add_smul]
  | step j _ ih =>
    rw [map_mul, mul_apply_eq_comp, map_mul, MvPolynomial.eval₂Hom_X', mul_comm, mul_smul]
    exact (hf j _).trans (congrArg (fun z => a j • z) ih)

/-- Image rank of a scalar diagonal family, counting two dimensions for each surviving copy. -/
theorem diagonal_rank {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
    {ι : Type} [Finite ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (e : W ≃ₗ[K] (∀ i, V i)) (T : Module.End K W) (a : ι → K)
    (hd : ∀ x i, e (T x) i = a i • e x i) (hV : ∀ i, Module.finrank K (V i) = 2) :
    Module.finrank K (LinearMap.range T) = 2 * Nat.card {i // a i ≠ 0} := by
  let I := {i // a i ≠ 0}
  let π : LinearMap.range T →ₗ[K] (∀ i : I, V i.val) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp (e.toLinearMap.comp (LinearMap.range T).subtype)
  have he (x : LinearMap.range T) (i : I) : π x i = e x.val i.val := rfl
  have inj : Function.Injective π := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    funext i
    by_cases ha : a i = 0
    · obtain ⟨v, hv⟩ := x.property
      obtain ⟨w, hw⟩ := y.property
      rw [← hv, ← hw, hd, hd, ha, zero_smul, zero_smul]
    · exact congrFun h (⟨i, ha⟩ : I)
  have sur : Function.Surjective π := by
    intro y
    let z : ∀ i, V i := fun i => if h : a i ≠ 0 then (a i)⁻¹ • y ⟨i, h⟩ else 0
    refine ⟨⟨T (e.symm z), LinearMap.mem_range_self T _⟩, ?_⟩
    funext i
    rw [he]
    change e (T (e.symm z)) i.val = _
    rw [hd, e.apply_symm_apply, show z i.val = _ from dite_eq_left i.property,
      smul_inv_smul₀ i.property]
  let : Fintype I := Fintype.ofFinite _
  let : ∀ i : I, Module.Finite K (V i.val) := fun i =>
    Module.finite_of_finrank_pos (by rw [hV]; decide)
  rw [(LinearEquiv.ofBijective π ⟨inj, sur⟩).finrank_eq, Module.finrank_pi_fintype]
  change _ = 2 * Nat.card I
  simp [hV, Nat.card_eq_fintype_card, mul_comm]

/-- The selected polynomial carries the CM condition on all simultaneous characters,
including the old multiplicities in its count. -/
def SelectsCM (Δ : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime] (m : ℤ)
    (Q : PolynomialAt N) : Prop :=
  ∃ (P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
        IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p) (k := PadicAlgCl p)
          Set.finite_empty a),
        (∀ a, MvPolynomial.eval₂Hom (Int.castRingHom (PadicAlgCl p)) a.val Q =
          if (P a).HasQuadraticSelfTwist then (m : PadicAlgCl p) else 0) ∧
        Nat.card {i : (Σ a, Fin (P a).copies) //
          MvPolynomial.eval₂Hom (Int.castRingHom (PadicAlgCl p)) i.1.val Q ≠ 0} =
            Module.finrank ℂ (Paper60.SectionSeven.cmSubspaceDelta N Δ)

theorem exists_selection (Δ : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ N) :
    ∃ (m : ℤ) (Q : PolynomialAt N), m ≠ 0 ∧ SelectsCM Δ p m Q := by
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  obtain ⟨P, m, Q, hm, he, hc⟩ := Audit.exists_cm_polynomial_with_count Δ hp τ
  exact ⟨m, Q, hm, P, he, hc⟩

section Rank
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "I" => IntermediateTateEigencharacters N Δ ∅ p K

theorem SelectsCM.extended_rank {m : ℤ} {Q : PolynomialAt N} {u}
    (h : SelectsCM Δ p m Q) (hp : ¬ p ∣ N) (hu : Evaluates Δ Q u) :
    let T := extendedAction Δ p K u
    T * T = m • T ∧
    Module.finrank K (LinearMap.range T) = 2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) := by
  obtain ⟨P, heval, hc⟩ := h
  let : Finite I := finite_intermediateTateEigencharacters
  obtain ⟨e, _, he⟩ := primitiveCoordinates_of_irreducible P
    (continuous_padicInt_algebraMap_padicAlgCl p) (fun a => (P a).irreducible hp)
  let J := Σ a : I, Fin (P a).copies
  let value (i : J) := MvPolynomial.eval₂Hom (Int.castRingHom K) i.1.val Q
  let T := extendedAction Δ p K u
  let f (i : J) : W →ₗ[K] (P i.1).Space :=
    (LinearMap.proj i).comp e.toLinearMap
  have act (x : W) (i : J) : e (T x) i = value i • e x i :=
    Evaluates.coordinate (Δ := Δ) (p := p) (L := K) (V := (P i.1).Space) (f i) i.1.val (fun j y => he j y i) hu x
  constructor
  · apply LinearMap.ext
    intro x
    apply e.injective
    funext i
    change e (T (T x)) i = e (m • T x) i
    rw [act, map_zsmul, Pi.smul_apply, act]
    unfold value
    rw [heval]
    split
    · exact Int.cast_smul_eq_zsmul K m ((m : K) • e x i)
    · rw [zero_smul, zero_smul, smul_zero]
  · exact (diagonal_rank e T value act (fun i => (P i.1).finrank_space)).trans (congrArg (2 * ·) hc)
end Rank

section Descent
/-- Rank is unchanged on passing from a finite free module over a PID to a flat PID. -/
theorem rank_baseChange {R V : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (k : Type) [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] [Algebra R k] [Module.Flat R k] (f : Module.End R V) :
    Module.finrank k (LinearMap.range (f.baseChange k)) = Module.finrank R (LinearMap.range f) := by
  have hk : Module.finrank k (LinearMap.ker (f.baseChange k)) = Module.finrank R (LinearMap.ker f) := by
    exact (LinearMap.tensorKerEquiv k k f).finrank_eq.symm.trans Module.finrank_baseChange
  have h := (f.baseChange k).finrank_range_add_finrank_ker
  rw [hk, Module.finrank_baseChange, ← f.finrank_range_add_finrank_ker] at h
  exact Nat.add_right_cancel h

theorem SelectsCM.integral_rank {p : ℕ} [Fact p.Prime] {m : ℤ} {Q : PolynomialAt N} {u}
    (h : SelectsCM Δ p m Q) (hp : ¬ p ∣ N) (hu : Evaluates Δ Q u) :
    let T := JH.tateEnd N Δ p u
    T * T = m • T ∧
    Module.finrank ℤ_[p] (LinearMap.range T) = 2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) := by
  let V := TateModule p (JH N Δ)
  let : Module.Finite ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).1
  let : Module.Free ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  obtain ⟨hid, hr⟩ := h.extended_rank hp hu
  let F := Module.End.baseChangeHom ℤ_[p] (PadicAlgCl p) V
  let : FaithfulSMul ℤ_[p] (PadicAlgCl p) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p)]
    exact (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])
  let : Module.Flat ℤ_[p] (PadicAlgCl p) := Module.Flat.trans ℤ_[p] ℚ_[p] (PadicAlgCl p)
  have hf : Function.Injective F := LinearMap.baseChangeHom_injective ℤ_[p] V (PadicAlgCl p)
  constructor
  · apply hf
    rw [map_mul, map_zsmul]
    exact hid
  · exact (rank_baseChange (PadicAlgCl p) (JH.tateEnd N Δ p u)).symm.trans hr

end Descent

section Rational

variable {p : ℕ} [Fact p.Prime]

def projector (Δ : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime] (m : ℤ)
    (u : AddMonoid.End (JH N Δ)) :
    Module.End ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] TateModule p (JH N Δ)) :=
  (m : ℚ_[p])⁻¹ • extendedAction Δ p ℚ_[p] u

omit [NeZero N] in
theorem Evaluates.mem_hecke {Q : PolynomialAt N} {u} (h : Evaluates Δ Q u) (p : ℕ) [Fact p.Prime] :
    extendedAction Δ p ℚ_[p] u ∈ TateComparison.TateHeckeAlgebra N Δ ∅ p := by
  induction h with
  | constant m =>
    rw [map_zsmul, map_one]
    rw [← Int.cast_smul_eq_zsmul ℚ_[p]]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | add _ _ h₁ h₂ =>
    rw [map_add]
    exact Subalgebra.add_mem _ h₁ h₂
  | step j _ ih =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ (TateComparison.tateHeckeGenerator N Δ ∅ p j).property ih

omit [NeZero N] in
theorem projector_of_integral {m : ℤ} (hm : m ≠ 0) {u : AddMonoid.End (JH N Δ)}
    (hid : JH.tateEnd N Δ p u * JH.tateEnd N Δ p u = m • JH.tateEnd N Δ p u) :
    IsIdempotentElem (projector Δ p m u) ∧
    LinearMap.range (projector Δ p m u) = LinearMap.range ((JH.tateEnd N Δ p u).baseChange ℚ_[p]) := by
  let T := extendedAction Δ p ℚ_[p] u
  have hn : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm
  have ht : T * T = (m : ℚ_[p]) • T := by
    have h := congrArg (Module.End.baseChangeHom ℤ_[p] ℚ_[p] (TateModule p (JH N Δ))) hid
    rw [map_mul, map_zsmul] at h
    exact h.trans (Int.cast_smul_eq_zsmul ℚ_[p] m T).symm
  constructor
  · change ((m : ℚ_[p])⁻¹ • T) * ((m : ℚ_[p])⁻¹ • T) = _
    rw [smul_mul_assoc, mul_smul_comm, ht, inv_smul_smul₀ hn]
    rfl
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(m : ℚ_[p])⁻¹ • y, map_smul T _ _⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(m : ℚ_[p]) • y, ?_⟩
      change (m : ℚ_[p])⁻¹ • T ((m : ℚ_[p]) • y) = T y
      rw [map_smul, inv_smul_smul₀ hn]

/-- A rational CM projector in the Hecke algebra of the actual arithmetic Tate module. -/
theorem exists_cm_tate_projector (Δ : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ N) :
    ∃ (m : ℤ) (Q : PolynomialAt N) (u : AddMonoid.End (JH N Δ)),
      m ≠ 0 ∧ SelectsCM Δ p m Q ∧ Evaluates Δ Q u ∧
      projector Δ p m u ∈ TateComparison.TateHeckeAlgebra N Δ ∅ p ∧
      IsIdempotentElem (projector Δ p m u) ∧
      Module.finrank ℚ_[p] (LinearMap.range (projector Δ p m u)) =
        2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) := by
  obtain ⟨m, Q, hm, hs⟩ := exists_selection Δ p hp
  obtain ⟨u, hu⟩ := exists_evaluation Δ Q
  obtain ⟨hid, hr⟩ := hs.integral_rank hp hu
  obtain ⟨he, heq⟩ := projector_of_integral hm hid
  let : Module.Finite ℤ_[p] (TateModule p (JH N Δ)) := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).1
  let : Module.Free ℤ_[p] (TateModule p (JH N Δ)) := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  exact ⟨m, Q, u, hm, hs, hu, Subalgebra.smul_mem _ (hu.mem_hecke p) _, he,
    by rw [heq, rank_baseChange, hr]⟩

#print axioms exists_cm_tate_projector
end Rational

end
end Paper60.CMComparison
