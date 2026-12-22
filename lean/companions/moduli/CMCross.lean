import CMComparison
import CheckGeneralTateSplitting

/-! No intertwiners in either direction between a CM packet and a non-CM packet
over any open subgroup. The subgroup can be shrunk for each individual pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison
open Paper60.OggPort Paper60.OggHecke AlgebraicCurve ModularCurve Representation
open scoped TensorProduct Classical
noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

section Intertwiners

variable {k U V : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [TopologicalSpace k] [T2Space k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

theorem cross_packet_zero
    (ρ : Representation k Gal U) (σ : Representation k Gal V)
    (du : Module.finrank k U = 2) (dv : Module.finrank k V = 2)
    (irr : ∀ H : Subgroup Gal, IsOpen (H : Set Gal) → IsIrreducible (ρ.comp H.subtype))
    (χ : Gal →* kˣ) (hχ : Continuous χ) (hne : χ ≠ 1) (hq : ∀ g, χ g ^ 2 = 1)
    (eqv : σ.Equiv (scalarTwist σ χ)) (D : Subgroup Gal) (hd : IsOpen (D : Set Gal)) :
    (∀ f : U →ₗ[k] V, (∀ s : D, ∀ x, f (ρ s x) = σ s (f x)) → f = 0) ∧
    (∀ f : V →ₗ[k] U, (∀ s : D, ∀ x, f (σ s x) = ρ s (f x)) → f = 0) := by
  obtain ⟨e, φ, hφ⟩ :=
    exists_character_coordinates_of_quadratic_selfTwist σ dv χ hne hq eqv
  let H := D ⊓ χ.ker
  have hH : IsOpen (H : Set Gal) :=
    hd.inter (isOpen_ker_continuous_quadratic_character χ (Units.continuous_val.comp hχ) hq)
  let : IsIrreducible (ρ.comp H.subtype) := irr H hH
  let c (s : H) : χ.ker := ⟨s, s.property.2⟩
  let d (s : H) : D := ⟨s, s.property.1⟩
  let ψ (i : Fin 2) := (φ i).comp (Subgroup.inclusion (show H ≤ χ.ker from inf_le_right))
  let τ (i : Fin 2) := scalarTwist (1 : Representation k H k) (ψ i)
  constructor
  · intro f hf
    apply LinearMap.ext
    intro x
    apply e.injective
    rw [LinearMap.zero_apply, map_zero]
    funext i
    let a : IntertwiningMap (ρ.comp H.subtype) (τ i) :=
      ((LinearMap.proj i).comp (e.toLinearMap.comp f)).intertwiningMap_of_isIntertwiningMap _ _ (by
        intro s y
        change e (f (ρ (d s) y)) i = (φ i (c s) : k) * e (f y) i
        rw [hf]
        exact hφ (c s) _ i)
    have z : a = 0 := (IsIrreducible.injective_or_eq_zero a).resolve_left (by
      intro hi
      have hh := LinearMap.finrank_le_finrank_of_injective (f := a.toLinearMap) hi
      simp [du] at hh)
    exact congrArg (fun b : IntertwiningMap _ _ => b x) z
  · intro f hf
    suffices h : f.comp e.symm.toLinearMap = 0 from by
      ext x
      obtain ⟨v, rfl⟩ := e.symm.surjective x
      exact LinearMap.congr_fun h v
    apply LinearMap.pi_ext
    intro i x
    let a : IntertwiningMap (τ i) (ρ.comp H.subtype) :=
      (f.comp (e.symm.toLinearMap.comp (LinearMap.single k (fun _ : Fin 2 => k) i))).intertwiningMap_of_isIntertwiningMap _ _ (by
        intro s y
        change f (e.symm (Pi.single i ((φ i (c s) : k) * y))) =
          ρ (d s) (f (e.symm (Pi.single i y)))
        rw [← hf]
        apply congrArg f
        apply e.injective
        rw [e.apply_symm_apply]
        funext j
        change _ = e (σ (c s) (e.symm _)) j
        rw [hφ, e.apply_symm_apply]
        by_cases hij : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne hij])
    have z : a = 0 := (IsIrreducible.surjective_or_eq_zero a).resolve_left (by
      intro hs
      have hh := LinearMap.finrank_le_finrank_of_surjective (f := a.toLinearMap) hs
      simp [du] at hh)
    exact congrArg (fun b : IntertwiningMap _ _ => b x) z

end Intertwiners
#print axioms cross_packet_zero
section Blocks
theorem commute_diagonal {K W J : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [TopologicalSpace K] [T2Space K] [AddCommGroup W] [Module K W]
    [Fintype J] {V : J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (R : Representation K Gal W) (σ : ∀ i, Representation K Gal (V i))
    (dim : ∀ i, Module.finrank K (V i) = 2)
    (e : W ≃ₗ[K] ∀ i, V i)
    (hg : ∀ s x i, e (R s x) i = σ i s (e x i))
    (cm : J → Prop)
    (hirr : ∀ i, ¬ cm i → ∀ H : Subgroup Gal, IsOpen (H : Set Gal) → IsIrreducible ((σ i).comp H.subtype))
    (hcm : ∀ i, cm i → ∃ χ : Gal →* Kˣ, Continuous χ ∧ χ ≠ 1 ∧ (∀ s, χ s ^ 2 = 1) ∧
      Nonempty ((σ i).Equiv (scalarTwist (σ i) χ)))
    (T : Module.End K W) (a : J → K) (m : ℤ)
    (act : ∀ x i, e (T x) i = a i • e x i)
    (heval : ∀ i, a i = if cm i then (m : K) else 0)
    (D : Subgroup Gal) (hd : IsOpen (D : Set Gal)) (v : Module.End K W)
    (hv : ∀ s : D, ∀ x, v (R s x) = R s (v x)) : Commute T v := by
  let π (i : J) : W →ₗ[K] V i := (LinearMap.proj i).comp e.toLinearMap
  let ι (i : J) : V i →ₗ[K] W := e.symm.toLinearMap.comp (LinearMap.single K V i)
  have unit (i : J) (x : V i) : e (ι i x) = Pi.single i x := e.apply_symm_apply _
  have act' (i : J) (x : V i) : T (ι i x) = a i • ι i x := by
    apply e.injective
    funext j
    rw [act, map_smul, Pi.smul_apply, unit]
    by_cases hj : j = i
    · subst j; rfl
    · rw [Pi.single_eq_of_ne hj, smul_zero, smul_zero]
  have gal (i : J) (x : V i) (s : Gal) : ι i ((σ i) s x) = R s (ι i x) := by
    apply e.injective
    funext j
    rw [hg, unit, unit]
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  let block (i j : J) : V i →ₗ[K] V j := (π j).comp (v.comp (ι i))
  have intertwines (i j : J) (s : D) (x : V i) :
      block i j ((σ i) s x) = (σ j) s (block i j x) := by
    change e (v (ι i ((σ i) s x))) j = (σ j) s (e (v (ι i x)) j)
    rw [gal, hv, hg]
  have cross (i j : J) (hi : ¬ cm i)
      (hj : cm j) : block i j = 0 ∧ block j i = 0 := by
    obtain ⟨χ, hχ, hn, hq, ⟨eqv⟩⟩ := hcm j hj
    obtain ⟨h₁, h₂⟩ := cross_packet_zero (σ i) (σ j)
      (dim i) (dim j)
      (hirr i hi) χ hχ hn hq eqv D hd
    exact ⟨h₁ (block i j) (intertwines i j), h₂ (block j i) (intertwines j i)⟩
  suffices hh : (T * v).comp e.symm.toLinearMap = (v * T).comp e.symm.toLinearMap by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    exact LinearMap.congr_fun hh y
  apply LinearMap.pi_ext
  intro i x
  apply e.injective
  funext j
  change e (T (v (ι i x))) j = e (v (T (ι i x))) j
  rw [act, act', map_smul, map_smul, Pi.smul_apply]
  change a j • block i j x = a i • block i j x
  rw [heval, heval]
  by_cases hi : cm i <;>
    by_cases hj : cm j
  · rw [ite_eq_left hi, ite_eq_left hj]
  · rw [(cross j i hj hi).2]; simp
  · rw [(cross i j hi hj).1]; simp
  · rw [ite_eq_right hi, ite_eq_right hj]

end Blocks

section Operator
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} {p : ℕ} [Fact p.Prime]
    {m : ℤ} {Q : PolynomialAt N} {u : AddMonoid.End (JH N Δ)}
local notation "K" => PadicAlgCl p
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "I" => IntermediateTateEigencharacters N Δ ∅ p K
local notation "R" => intermediateTateRepresentation N Δ p K

/-- Every endomorphism commuting with an open subgroup preserves both parts of the
actual intermediate Jacobian Tate module. No assumption of Hecke equivariance on v. -/
theorem SelectsCM.central (h : SelectsCM Δ p m Q) (hp : ¬ p ∣ N) (hu : Evaluates Δ Q u)
    (D : Subgroup Gal) (hd : IsOpen (D : Set Gal)) (v : Module.End K W)
    (hv : ∀ s : D, ∀ x, v (R s x) = R s (v x)) :
    Commute (extendedAction Δ p K u) v := by
  obtain ⟨P, heval, _⟩ := h
  let : Finite I := finite_intermediateTateEigencharacters
  have hc := continuous_padicInt_algebraMap_padicAlgCl p
  obtain ⟨e, hg, he⟩ := primitiveCoordinates_of_irreducible P hc (fun a => (P a).irreducible hp)
  let J := Σ a : I, Fin (P a).copies
  let : Fintype J := Fintype.ofFinite _
  let V := fun i : J => ↥(P i.1).Space
  let π (i : J) : W →ₗ[K] V i := (LinearMap.proj i).comp e.toLinearMap
  let a (i : J) := MvPolynomial.eval₂Hom (Int.castRingHom K) i.1.val Q
  let T := extendedAction Δ p K u
  have act (x : W) (i : J) : e (T x) i = a i • e x i :=
    Evaluates.coordinate (Δ := Δ) (p := p) (L := K) (V := V i) (π i) i.1.val (fun j y => he j y i) hu x
  exact commute_diagonal (V := V) R (fun i => (P i.1).rep)
    (fun i => (P i.1).finrank_space) e hg (fun i => (P i.1).HasQuadraticSelfTwist)
    (fun i => (P i.1).irreducibleOnOpen hc ((P i.1).irreducible hp))
    (fun _ h => h) T a m act (fun i => heval i.1) D hd v hv

/-- The integral Tate maps commute already over the p-adic integers. -/
theorem SelectsCM.central_integral (h : SelectsCM Δ p m Q) (hp : ¬ p ∣ N) (hu : Evaluates Δ Q u)
    (D : Subgroup Gal) (hd : IsOpen (D : Set Gal)) (v : AddMonoid.End (JH N Δ))
    (hv : ∀ s : D, ∀ x, v ((s : Gal) • x) = (s : Gal) • v x) :
    Commute (tateAction Δ p u) (tateAction Δ p v) := by
  let V := TateModule p (JH N Δ)
  let : Module.Free ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  let F := Module.End.baseChangeHom ℤ_[p] K V
  let : FaithfulSMul ℤ_[p] K := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
    exact (algebraMap ℚ_[p] K).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])
  let : Module.Flat ℤ_[p] K := Module.Flat.trans ℤ_[p] ℚ_[p] K
  have hf : Function.Injective F := LinearMap.baseChangeHom_injective ℤ_[p] V K
  have he (s : D) : tateAction Δ p v * JH.tateGaloisRep N Δ p s =
      JH.tateGaloisRep N Δ p s * tateAction Δ p v := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext j
    exact hv s ((x : ℕ → JH N Δ) j)
  apply hf
  rw [map_mul, map_mul]
  apply (h.central hp hu D hd (F (tateAction Δ p v)) _).eq
  intro s x
  have g := congrArg F (he s)
  rw [map_mul, map_mul] at g
  exact LinearMap.congr_fun g x

end Operator
#print axioms SelectsCM.central
#print axioms SelectsCM.central_integral

end
end Paper60.CMComparison
