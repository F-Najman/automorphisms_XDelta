import Paper60.Twists
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import CheckAnalyticGaloisConjugation

/-!
# Finite sums of twist-related representations

This verifies the representation argument in Proposition 3.2. The factors may
be indexed with repetitions, so the index can include bases of multiplicity
spaces. All arithmetic realization hypotheses are explicit.
-/

namespace Paper60.OggPort

open Representation

section Schur

variable {k G V W : Type*} [Field k] [IsAlgClosed k] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W} {H : Subgroup G}
  [Representation.IsIrreducible (ρ.comp H.subtype)]

/-- A twist over the ambient group describes its action on every restricted
intertwiner whenever the character is trivial on the subgroup. -/
theorem restrictedIntertwiner_twist_commutation
    (χ : G →* kˣ) (hχ : H ≤ χ.ker) (e : (scalarTwist ρ χ).Equiv σ)
    (f : IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) (g : G) (v : V) :
    σ g (f v) = (χ g : k) • f (ρ g v) := by
  let eH : Representation.Equiv (ρ.comp H.subtype) (σ.comp H.subtype) :=
    Representation.Equiv.mk e.toLinearEquiv (by
      intro h
      ext v
      have he := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (h : G) v
      have hh : χ (h : G) = 1 := hχ h.property
      simpa [scalarTwist_apply, hh] using he)
  let a := eH.symm.toIntertwiningMap.comp f
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ.comp H.subtype)).2 a
  have hf (w : V) : f w = c • e w := by
    have h := congrArg (fun A : IntertwiningMap (ρ.comp H.subtype) (ρ.comp H.subtype) =>
      eH (A w)) hc
    change eH (c • w) = eH (eH.symm (f w)) at h
    rw [eH.apply_symm_apply, map_smul] at h
    exact h.symm
  have he := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  change e ((χ g : k) • ρ g v) = σ g (e v) at he
  rw [hf, hf, map_smul, ← he, map_smul, smul_comm]

omit [IsAlgClosed k] [FiniteDimensional k V] in
private theorem scalarTwist_equiv_conj {χ : G →* kˣ}
    (e : (scalarTwist ρ χ).Equiv σ) (g : G) :
    e.toLinearEquiv.conj (scalarTwist ρ χ g) = σ g := by
  apply LinearMap.ext
  intro w
  have hw := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (e.symm w)
  change e ((scalarTwist ρ χ g) (e.symm w)) = σ g (e (e.symm w)) at hw
  change e ((scalarTwist ρ χ g) (e.symm w)) = σ g w
  simpa only [e.apply_symm_apply] using hw

end Schur

section FiniteSum

variable {k G ι : Type*} [Field k] [Group G] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The pointwise action on a finite sum presented as a product. -/
def finiteSumRepresentation (ρ : ∀ i, Representation k G (V i)) :
    Representation k G (∀ i, V i) where
  toFun g := LinearMap.piMap (fun i => ρ i g)
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp

/-- A scalar Hecke or diamond action on each indexed summand. -/
def diagonalOperator (s : ι → k) : Module.End k (∀ i, V i) :=
  LinearMap.piMap (fun i => s i • (LinearMap.id : Module.End k (V i)))

variable [Fintype ι] [DecidableEq ι] [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)]
  (ρ : ∀ i, Representation k G (V i)) (H : Subgroup G)
  [∀ i, Representation.IsIrreducible ((ρ i).comp H.subtype)]

omit [Fintype ι] [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)] in
private theorem finiteSumRepresentation_single (g : G) (i : ι) (v : V i) :
    finiteSumRepresentation ρ g (Pi.single i v) = Pi.single i (ρ i g v) := by
  funext j
  exact Pi.apply_single (fun i => ρ i g) (fun i => (ρ i g).map_zero) i v j

private def componentIntertwiner (u : Module.End k (∀ i, V i))
    (hu : ∀ h : H, Commute (finiteSumRepresentation ρ h) u) (i j : ι) :
    IntertwiningMap ((ρ i).comp H.subtype) ((ρ j).comp H.subtype) :=
  ((LinearMap.proj j).comp (u.comp (LinearMap.single k V i))).intertwiningMap_of_isIntertwiningMap
    _ _ (by
      intro h v
      have hv := congrArg (fun T : Module.End k (∀ i, V i) => T (Pi.single i v) j)
        (hu h).eq
      change ρ j h (u (Pi.single i v) j) = (u (finiteSumRepresentation ρ h (Pi.single i v))) j at hv
      rw [finiteSumRepresentation_single] at hv
      exact hv.symm)

/-- The full sum intertwines a diagonal operator and the conjugate of `u`.
Only pairs of equivalent restricted representations need a scalar relation.
Schur's lemma removes all other matrix coefficients of `u`. -/
theorem finiteSum_twisted_operator
    (u : Module.End k (∀ i, V i)) (hu : ∀ h : H, Commute (finiteSumRepresentation ρ h) u)
    (g : G) (s : ι → k)
    (hmatch : ∀ i j,
      Nonempty (Representation.Equiv ((ρ i).comp H.subtype) ((ρ j).comp H.subtype)) →
      ∃ χ : G →* kˣ, H ≤ χ.ker ∧ Nonempty ((scalarTwist (ρ i) χ).Equiv (ρ j)) ∧
        s j = (χ g : k) * s i) :
    diagonalOperator s * u =
      (finiteSumRepresentation ρ).linHom (finiteSumRepresentation ρ) g u * diagonalOperator s := by
  let R := finiteSumRepresentation ρ
  have haux : diagonalOperator s * u * R g = R g * u * diagonalOperator s := by
    apply LinearMap.pi_ext
    intro i v
    funext j
    let f := componentIntertwiner ρ H u hu i j
    have hfs (w : V i) : f w = u (Pi.single i w) j := rfl
    change s j • u (R g (Pi.single i v)) j = ρ j g (u (diagonalOperator s (Pi.single i v)) j)
    have hd : diagonalOperator s (Pi.single i v) = Pi.single i (s i • v) := by
      funext j
      exact Pi.apply_single (fun i => s i • (LinearMap.id : Module.End k (V i)))
        (fun i => map_zero (s i • (LinearMap.id : Module.End k (V i)))) i v j
    rw [finiteSumRepresentation_single, hd, ← hfs, ← hfs, map_smul, map_smul]
    rcases Representation.IsIrreducible.bijective_or_eq_zero f with hf | hf
    · obtain ⟨χ, hχ, ⟨e⟩, hs⟩ := hmatch i j ⟨f.ofBijective hf⟩
      rw [restrictedIntertwiner_twist_commutation χ hχ e f, smul_smul, hs, mul_comm]
    · simp [hf]
  have hdiag : Commute (diagonalOperator s) (R g⁻¹) := by
    apply LinearMap.ext
    intro v
    funext i
    change s i • ρ i g⁻¹ (v i) = ρ i g⁻¹ (s i • v i)
    rw [map_smul]
  have hInv : R g * R g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  change diagonalOperator s * u = (R.linHom R g u) * diagonalOperator s
  rw [Representation.linHom_apply, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  calc
    diagonalOperator s * u = (diagonalOperator s * u * R g) * R g⁻¹ := by
      rw [mul_assoc, hInv, mul_one]
    _ = (R g * u * R g⁻¹) * diagonalOperator s := by
      rw [haux, mul_assoc (R g * u), hdiag.eq, ← mul_assoc]

/-- Proposition 3.2(c) on the finite sum, using the trace of the chosen Frobenius
on each constituent. The trace identity includes constituents with zero eigenvalue. -/
theorem finiteSum_galois_hecke_of_trace [H.Normal]
    (u : Module.End k (∀ i, V i)) (hu : ∀ h : H, Commute (finiteSumRepresentation ρ h) u)
    (g : G) :
    let T := diagonalOperator (fun i => LinearMap.trace k (V i) (ρ i g))
    let R := finiteSumRepresentation ρ
    T * u = (R.linHom R g u) * T := by
  apply finiteSum_twisted_operator ρ H u hu g
  intro i j he
  obtain ⟨χ, hχ, ⟨e⟩⟩ :=
    (restrict_equiv_iff_scalarTwist (ρ i) (ρ j) H).mp he
  refine ⟨χ, fun _ hg => hχ ⟨_, hg⟩, ⟨e⟩, ?_⟩
  have ht := LinearMap.trace_conj' (scalarTwist (ρ i) χ g) e.toLinearEquiv
  rw [scalarTwist_equiv_conj e g, scalarTwist_apply, map_smul, smul_eq_mul] at ht
  exact ht

variable {Q : Type*} [Group Q] (q : G →* Q) [H.Normal]

/-- Proposition 3.2(a,b) on the full finite sum. The two-dimensional determinant
recovers the square of the twisting character, since its cyclotomic factor `c`
is common to all summands. The function `δ` records the resulting diamond action
in the manuscript's convention. -/
theorem finiteSum_galois_diamond
    (hq : Function.Surjective q) (hHq : H ≤ q.ker)
    (h2 : ∀ i, Module.finrank k (V i) = 2)
    (c : G → kˣ) (δ : ι → Q → k)
    (hdet : ∀ i g, LinearMap.det (ρ i g) = (c g : k) * δ i (q g))
    (hfactor : ∀ i j (χ : G →* kˣ), H ≤ χ.ker →
      Nonempty ((scalarTwist (ρ i) χ).Equiv (ρ j)) → q.ker ≤ χ.ker)
    (u : Module.End k (∀ i, V i)) (hu : ∀ h : H, Commute (finiteSumRepresentation ρ h) u) :
    let R := finiteSumRepresentation ρ
    (∀ g : G, q g = 1 → R.linHom R g u = u) ∧
    (∀ (d : Q) (g : G), q g = d ^ 2 →
      diagonalOperator (fun i => δ i d) * u =
        (R.linHom R g u) * diagonalOperator (fun i => δ i d)) := by
  dsimp only
  have twists (i j : ι)
      (he : Nonempty (Representation.Equiv ((ρ i).comp H.subtype) ((ρ j).comp H.subtype))) :
      ∃ (χ : G →* kˣ), q.ker ≤ χ.ker ∧ Nonempty ((scalarTwist (ρ i) χ).Equiv (ρ j)) := by
    obtain ⟨χ, hχ, e⟩ :=
      (restrict_equiv_iff_scalarTwist (ρ i) (ρ j) H).mp he
    have hker : H ≤ χ.ker := fun _ hg => hχ ⟨_, hg⟩
    exact ⟨χ, hfactor i j χ hker e, e⟩
  constructor
  · intro g hg
    have h := finiteSum_twisted_operator ρ H u hu g (fun _ => 1) (by
      intro i j he
      obtain ⟨χ, hχ, e⟩ := twists i j he
      have hχg : χ g = 1 := hχ hg
      exact ⟨χ, hHq.trans hχ, e, by simp [hχg]⟩)
    have hId : diagonalOperator (V := V) (fun _ => (1 : k)) = 1 := by
      apply LinearMap.ext
      intro v
      funext i
      change (1 : k) • v i = v i
      exact one_smul _ _
    simpa [hId] using h.symm
  · intro d g hg
    apply finiteSum_twisted_operator ρ H u hu g
    intro i j he
    obtain ⟨χ, hχ, ⟨e⟩⟩ := twists i j he
    obtain ⟨a, ha⟩ := hq d
    have hg' : χ g = χ a ^ 2 := by
      have hk : q (g * (a ^ 2)⁻¹) = 1 := by simp [hg, ha]
      have hk' : χ (g * (a ^ 2)⁻¹) = 1 := hχ hk
      simpa only [map_mul, map_inv, map_pow, mul_inv_eq_one] using hk'
    refine ⟨χ, hHq.trans hχ, ⟨e⟩, ?_⟩
    have hd := LinearMap.det_conj (scalarTwist (ρ i) χ a) e.toLinearEquiv
    change LinearMap.det (e.toLinearEquiv.conj (scalarTwist (ρ i) χ a)) = _ at hd
    rw [scalarTwist_equiv_conj e a, scalarTwist_apply, LinearMap.det_smul, h2 i, hdet, hdet, ha] at hd
    rw [hg', Units.val_pow_eq_pow_val]
    apply mul_left_cancel₀ (Units.ne_zero (c a))
    simpa only [mul_left_comm, mul_assoc] using hd

end FiniteSum

section IntermediateJacobian

open ModularCurve AlgebraicCurve
open scoped TensorProduct

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gℚ" => ℚbar ≃ₐ[ℚ] ℚbar

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime]
  (k : Type*) [Field k] [IsAlgClosed k] [Algebra ℤ_[p] k]

local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "Fa" => xHFunctionFieldBar N Δ

/-- Coefficient-extended geometric pushforward on the actual intermediate Jacobian Tate
module. Curve pushforward acts by the inverse of the function-field pullback. -/
noncomputable def intermediateJacobianAutTate (a : Fa ≃ₐ[ℚbar] Fa) : Module.End k W :=
  (JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom (JH N Δ) a⁻¹)).baseChange k

omit [NeZero N] [IsAlgClosed k] in
/-- Galois covariance on the actual Tate module after coefficient extension. -/
theorem intermediateJacobianAutTate_galois_covariance (g : Gℚ) (a : Fa ≃ₐ[ℚbar] Fa) :
    (JH.tateGaloisRep N Δ p g).baseChange k * intermediateJacobianAutTate N Δ p k a =
      intermediateJacobianAutTate N Δ p k (arithmeticAutGaloisConj N Δ g a) *
        (JH.tateGaloisRep N Δ p g).baseChange k := by
  let R := JH.tateGaloisRep N Δ p
  let U := fun b : Fa ≃ₐ[ℚbar] Fa =>
    JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom (JH N Δ) b⁻¹)
  have hg : R g * U a = U (arithmeticAutGaloisConj N Δ g a) * R g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext j
    exact arithmeticAutGaloisConj_picard N Δ g a ((x : ℕ → JH N Δ) j)
  have hg' := congrArg (Module.End.baseChangeHom ℤ_[p] k (TateModule p (JH N Δ))) hg
  rw [map_mul, map_mul] at hg'
  exact hg'

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]

omit [NeZero N] [IsAlgClosed k] [∀ i, FiniteDimensional k (V i)] in
/-- A geometric endomorphism defined over the subgroup fixing `a` preserves the range
of the proposed non-CM realization if the quotient is detected by characters of that subgroup.
The proof uses irreducibility and excludes a map from a two-dimensional summand to a line. -/
theorem intermediateJacobianAutTate_preserves_range_of_character_quotient
    (ρ : ∀ i, Representation k Gℚ (V i)) (H : Subgroup Gℚ)
    [∀ i, Representation.IsIrreducible ((ρ i).comp H.subtype)]
    (h2 : ∀ i, Module.finrank k (V i) = 2)
    (E : (∀ i, V i) →ₗ[k] W)
    (hG : ∀ h : H, ∀ x, (JH.tateGaloisRep N Δ p h).baseChange k (E x) =
      E (finiteSumRepresentation ρ h x))
    {κ : Type*} (P : W →ₗ[k] (κ → k)) (hker : LinearMap.ker P = LinearMap.range E)
    (χ : κ → H →* kˣ)
    (hP : ∀ (h : H) (x : W) (j : κ),
      P ((JH.tateGaloisRep N Δ p h).baseChange k x) j = (χ j h : k) * P x j)
    (a : Fa ≃ₐ[ℚbar] Fa) (ha : ∀ h : H, arithmeticAutGaloisConj N Δ h a = a) :
    ∀ x, intermediateJacobianAutTate N Δ p k a (E x) ∈ LinearMap.range E := by
  let u := intermediateJacobianAutTate N Δ p k a
  have hg (h : H) (y : W) :
      (JH.tateGaloisRep N Δ p h).baseChange k (u y) =
        u ((JH.tateGaloisRep N Δ p h).baseChange k y) := by
    have hcov := intermediateJacobianAutTate_galois_covariance N Δ p k h a
    rw [ha h] at hcov
    exact LinearMap.congr_fun hcov y
  have hzero : P.comp (u.comp E) = 0 := by
    apply LinearMap.pi_ext
    intro i v
    funext j
    let f : IntertwiningMap ((ρ i).comp H.subtype)
        (scalarTwist (1 : Representation k H k) (χ j)) :=
      ((LinearMap.proj j).comp ((P.comp (u.comp E)).comp (LinearMap.single k V i))).intertwiningMap_of_isIntertwiningMap _ _ (by
          intro h w
          change P (u (E (Pi.single i (ρ i h w)))) j = (χ j h : k) * P (u (E (Pi.single i w))) j
          rw [← finiteSumRepresentation_single ρ h, ← hG h, ← hg h, hP])
    have hf : f = 0 := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_left (by
      intro hinj
      have h := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hinj
      simp [h2] at h)
    exact congrArg (fun A : IntertwiningMap _ _ => A v) hf
  intro x
  rw [← hker, LinearMap.mem_ker]
  exact LinearMap.congr_fun hzero x

omit [NeZero N] in
/-- Factor the diamond label through a Galois quotient Q. Taking Q to be
the Galois group of a field of definition, rather than the cyclotomic
group, lets us use actual squares without a bound on twist conductors. -/
theorem intermediateJacobianAutTate_galois_diamond_via_quotient
    (ρ : ∀ i, Representation k Gℚ (V i)) (H : Subgroup Gℚ) [H.Normal]
    [∀ i, Representation.IsIrreducible ((ρ i).comp H.subtype)]
    {Q : Type*} [Group Q] (r : Q →* (ZMod N)ˣ)
    (q : Gℚ →* Q) (hq : Function.Surjective q) (hHq : H ≤ q.ker)
    (h2 : ∀ i, Module.finrank k (V i) = 2)
    (c : Gℚ → kˣ) (δ : ι → (ZMod N)ˣ → k)
    (hdet : ∀ i g, LinearMap.det (ρ i g) = (c g : k) * δ i (r (q g)))
    (hfactor : ∀ i j (χ : Gℚ →* kˣ), H ≤ χ.ker →
      Nonempty ((scalarTwist (ρ i) χ).Equiv (ρ j)) → q.ker ≤ χ.ker)
    (E : (∀ i, V i) →ₗ[k] W) (hE : Function.Injective E)
    (hG : ∀ g x, (JH.tateGaloisRep N Δ p g).baseChange k (E x) =
      E (finiteSumRepresentation ρ g x))
    (hD : ∀ d x, (JH.tateEnd N Δ p (diamondHBar N Δ d⁻¹)).baseChange k (E x) =
      E (diagonalOperator (fun i => δ i d) x))
    (a : Fa ≃ₐ[ℚbar] Fa)
    (ha : ∀ h : H, arithmeticAutGaloisConj N Δ h a = a)
    (hstable : ∀ x, intermediateJacobianAutTate N Δ p k a (E x) ∈ LinearMap.range E) :
    let act := intermediateJacobianAutTate N Δ p k
    let D := fun d : (ZMod N)ˣ => (JH.tateEnd N Δ p (diamondHBar N Δ d⁻¹)).baseChange k
    (∀ g : Gℚ, q g = 1 → ∀ x, act (arithmeticAutGaloisConj N Δ g a) (E x) = act a (E x)) ∧
    (∀ (d : Q) (g : Gℚ), q g = d ^ 2 → ∀ x,
      D (r d) (act a (E x)) = act (arithmeticAutGaloisConj N Δ g a) (D (r d) (E x))) := by
  dsimp only
  let act := intermediateJacobianAutTate N Δ p k
  let e := LinearEquiv.ofInjective E hE
  let u : Module.End k (∀ i, V i) := e.symm.toLinearMap.comp
    (LinearMap.codRestrict (LinearMap.range E) ((act a).comp E) hstable)
  have huE (x) : E (u x) = act a (E x) := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨act a (E x), hstable x⟩)
  have hcov (g : Gℚ) (x) :
      act (arithmeticAutGaloisConj N Δ g a) (E x) =
        E ((finiteSumRepresentation ρ).linHom (finiteSumRepresentation ρ) g u x) := by
    have h := LinearMap.congr_fun
      (intermediateJacobianAutTate_galois_covariance N Δ p k g a)
      (E (finiteSumRepresentation ρ g⁻¹ x))
    change (JH.tateGaloisRep N Δ p g).baseChange k
        (act a (E (finiteSumRepresentation ρ g⁻¹ x))) =
      act (arithmeticAutGaloisConj N Δ g a)
        ((JH.tateGaloisRep N Δ p g).baseChange k (E (finiteSumRepresentation ρ g⁻¹ x))) at h
    rw [← huE, hG, hG, Representation.self_inv_apply] at h
    exact h.symm
  have hu (h : H) : Commute (finiteSumRepresentation ρ h) u := by
    show _ = _
    apply LinearMap.ext
    intro x
    apply hE
    have h' := LinearMap.congr_fun
      (intermediateJacobianAutTate_galois_covariance N Δ p k h a) (E x)
    rw [ha h] at h'
    change (JH.tateGaloisRep N Δ p h).baseChange k (act a (E x)) =
      act a ((JH.tateGaloisRep N Δ p h).baseChange k (E x)) at h'
    change E (finiteSumRepresentation ρ h (u x)) = E (u (finiteSumRepresentation ρ h x))
    simpa only [← huE x, hG, ← huE (finiteSumRepresentation ρ h x)] using h'
  obtain ⟨hinv, hdiamond⟩ :=
    finiteSum_galois_diamond ρ H q hq hHq h2 c (fun i d => δ i (r d)) hdet hfactor u hu
  constructor
  · intro g hg x
    rw [hcov, hinv g hg, huE]
  · intro d g hg x
    rw [← huE, hD, hD, hcov]
    exact congrArg E (LinearMap.congr_fun (hdiamond d g hg) x)

omit [NeZero N] in
/-- Transport Proposition 3.2(a,b) to the genuine intermediate Jacobian Tate module.
The map `E` realizes the proposed non-CM summands in the actual Tate module.
The actual good-prime Frobenius law uses the arithmetic diamond with inverse label;
its scalar is `δ`. The required stability hypothesis only concerns the original
geometric endomorphism. Covariance supplies the conjugate on the same image. -/
theorem intermediateJacobianAutTate_galois_diamond_on_realization
    (ρ : ∀ i, Representation k Gℚ (V i)) (H : Subgroup Gℚ) [H.Normal]
    [∀ i, Representation.IsIrreducible ((ρ i).comp H.subtype)]
    (q : Gℚ →* (ZMod N)ˣ) (hq : Function.Surjective q) (hHq : H ≤ q.ker)
    (h2 : ∀ i, Module.finrank k (V i) = 2)
    (c : Gℚ → kˣ) (δ : ι → (ZMod N)ˣ → k)
    (hdet : ∀ i g, LinearMap.det (ρ i g) = (c g : k) * δ i (q g))
    (hfactor : ∀ i j (χ : Gℚ →* kˣ), H ≤ χ.ker →
      Nonempty ((scalarTwist (ρ i) χ).Equiv (ρ j)) → q.ker ≤ χ.ker)
    (E : (∀ i, V i) →ₗ[k] W) (hE : Function.Injective E)
    (hG : ∀ g x, (JH.tateGaloisRep N Δ p g).baseChange k (E x) =
      E (finiteSumRepresentation ρ g x))
    (hD : ∀ d x, (JH.tateEnd N Δ p (diamondHBar N Δ d⁻¹)).baseChange k (E x) =
      E (diagonalOperator (fun i => δ i d) x))
    (a : Fa ≃ₐ[ℚbar] Fa)
    (ha : ∀ h : H, arithmeticAutGaloisConj N Δ h a = a)
    (hstable : ∀ x, intermediateJacobianAutTate N Δ p k a (E x) ∈ LinearMap.range E) :
    let act := intermediateJacobianAutTate N Δ p k
    let D := fun d : (ZMod N)ˣ => (JH.tateEnd N Δ p (diamondHBar N Δ d⁻¹)).baseChange k
    (∀ g : Gℚ, q g = 1 → ∀ x, act (arithmeticAutGaloisConj N Δ g a) (E x) = act a (E x)) ∧
    (∀ (d : (ZMod N)ˣ) (g : Gℚ), q g = d ^ 2 → ∀ x,
      D d (act a (E x)) = act (arithmeticAutGaloisConj N Δ g a) (D d (E x))) :=
  intermediateJacobianAutTate_galois_diamond_via_quotient N Δ p k ρ H
    (MonoidHom.id _) q hq hHq h2 c δ hdet hfactor E hE hG hD a ha hstable

end IntermediateJacobian

end Paper60.OggPort

#print axioms Paper60.OggPort.restrictedIntertwiner_twist_commutation
#print axioms Paper60.OggPort.finiteSum_twisted_operator
#print axioms Paper60.OggPort.finiteSum_galois_hecke_of_trace
#print axioms Paper60.OggPort.finiteSum_galois_diamond
#print axioms Paper60.OggPort.intermediateJacobianAutTate_galois_covariance
#print axioms Paper60.OggPort.intermediateJacobianAutTate_preserves_range_of_character_quotient
#print axioms Paper60.OggPort.intermediateJacobianAutTate_galois_diamond_on_realization
#print axioms Paper60.OggPort.intermediateJacobianAutTate_galois_diamond_via_quotient
