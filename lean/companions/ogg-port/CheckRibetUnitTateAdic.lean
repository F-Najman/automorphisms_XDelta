import CheckRibetInertiaQuotient
import CheckPrimitiveIrreducibilityCoefficients
import CheckPrimitiveIrreducibilityLattice

/-! # Comparing an ordinary adic representation with the actual Tate blocks

Only the value of the characteristic polynomial at 1 is needed. It is
continuous after any integral extension of the coefficient DVR and is
determined on the absolute Galois group by the good Frobenius polynomials.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort.Ribet

open IsLocalRing Polynomial
open scoped Topology

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section Coefficients

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
local notation "k" => PadicAlgCl p

/-- A finite algebra over the p-adic integers maps into the closed unit
ball. The image is bounded by compactness, including all powers of x. -/
theorem norm_le_one_of_finite_padicInt [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (j : R →+* k) (hj : ∀ a : ℤ_[p], j (algebraMap ℤ_[p] R a) = algebraMap ℤ_[p] k a)
    (x : R) : ‖j x‖ ≤ 1 := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := R)
  let f := fun a : Fin n → ℤ_[p] => ∑ i, algebraMap ℤ_[p] k (a i) * j (v i)
  have hc : Continuous f := continuous_finsetSum _ fun i _ =>
    ((continuous_padicInt_algebraMap_padicAlgCl p).comp (continuous_apply i)).mul continuous_const
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  by_contra! h
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C h
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp
    (show x ^ m ∈ Submodule.span ℤ_[p] (Set.range v) by rw [hv]; exact Submodule.mem_top)
  apply hm.not_ge
  rw [← norm_pow, ← map_pow, ← ha]
  simp only [map_sum, Algebra.smul_def, map_mul, hj]
  exact hC a (Set.mem_univ _)

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]

private theorem exists_maximalIdeal_pow_eq (p n : ℕ) [Fact p.Prime] (R : Type)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] :
    ∃ m : ℕ, maximalIdeal R ^ m = Ideal.span {(p : R) ^ n} := by
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨m,hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (show Ideal.span {(p : R) ^ n} ≠ ⊥ by simp [hp]) hu
  exact ⟨m, by rw [hu.maximalIdeal_eq, Ideal.span_singleton_pow, hm]⟩

private theorem norm_p_lt (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

omit [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] in
private theorem norm_le_of_span_pow (j : R →+* k) (hj : ∀ x, ‖j x‖ ≤ 1)
    {x : R} {n : ℕ} (hx : x ∈ Ideal.span {(p : R) ^ n}) :
    ‖j x‖ ≤ ‖(p : k)‖ ^ n := by
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (hj y)

theorem isUnit_of_padic_norm_eq_one (j : R →+* k) (hj : ∀ x, ‖j x‖ ≤ 1)
    {x : R} (hx : ‖j x‖ = 1) : IsUnit x := by
  by_contra h
  obtain ⟨m,hm⟩ := exists_maximalIdeal_pow_eq p 1 R
  have hmem := Ideal.pow_mem_pow (show x ∈ maximalIdeal R from h) m
  rw [hm] at hmem
  have hle := norm_le_of_span_pow j hj hmem
  rw [map_pow, norm_pow, hx, one_pow, pow_one] at hle
  exact (norm_p_lt p).not_ge hle

omit [Fact p.Prime] [CharZero R] in
/-- Hensel at the nonzero simple root of X² − aX modulo p. -/
theorem exists_unit_root [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
    {a : R} (ha : IsUnit a) (e : R) :
    ∃ α : R, IsUnit α ∧ α * α - a * α + e * (p : R) = 0 := by
  let f : R[X] := X ^ 2 - C a * X + C (e * (p : R))
  have hm : f.Monic := by
    unfold f
    rw [show (X : R[X]) ^ 2 - C a * X + C (e * (p : R)) =
      X ^ 2 - (C a * X - C (e * (p : R))) by ring]
    exact monic_X_pow_sub ((degree_sub_le _ _).trans_lt
      (max_lt ((degree_C_mul_X_le _).trans_lt (by norm_num)) (degree_C_le.trans_lt (by norm_num))))
  have he : f.eval a ∈ maximalIdeal R := by
    simpa [f,pow_two] using (maximalIdeal R).mul_mem_left e hp
  have hd : f.derivative.eval a = a := by
    simp [f]
    ring
  obtain ⟨α,hα,hαa⟩ := HenselianRing.is_henselian f hm a he
    (by rw [hd]; exact ha.map _)
  have eq := (residue_eq_zero_iff _).mpr hαa
  rw [map_sub,sub_eq_zero] at eq
  refine ⟨α,(residue_ne_zero_iff_isUnit _).mp (eq.symm ▸ (residue_ne_zero_iff_isUnit _).mpr ha),?_⟩
  simpa [IsRoot,f,pow_two] using hα

end Coefficients

section Adic

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R]
local notation "k" => PadicAlgCl p

/-- Adic continuity gives continuity of every integral matrix entry
at the specified embedding. -/
theorem continuous_adic_entry (j : R →+* k) (hj : ∀ x, ‖j x‖ ≤ 1) (π : GaloisRepAdic R)
    (f : π.V →ₗ[R] R) (x : π.V) :
    Continuous (fun g : Gal => j (f (π.ρ g x))) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt p)
  obtain ⟨m,hm⟩ := exists_maximalIdeal_pow_eq p n R
  obtain ⟨L,hL,hfix⟩ := π.isAdicContinuous m
  let : FiniteDimensional ℚ L := hL
  have hopen : IsOpen ((fun s : Gal => s * g⁻¹) ⁻¹' (L.fixingSubgroup : Set Gal)) :=
    L.fixingSubgroup_isOpen.preimage (continuous_id.mul continuous_const)
  have hevent : ∀ᶠ s in 𝓝 g, s * g⁻¹ ∈ L.fixingSubgroup := hopen.mem_nhds (by simp)
  filter_upwards [hevent] with s hs
  have he := hfix (s * g⁻¹) ((L.mem_fixingSubgroup_iff _).mp hs) (π.ρ g x)
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, hm] at he
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  refine lt_of_le_of_lt (norm_le_of_span_pow j hj ?_) hn
  refine Submodule.smul_induction_on (p := fun v => f v ∈ Ideal.span {(p : R) ^ n}) he ?_ ?_
  · intro r hr v _
    rw [map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  · intro u v hu hv
    rw [map_add]
    exact Ideal.add_mem _ hu hv

theorem continuous_adic_eval_one (j : R →+* k) (hj : ∀ x, ‖j x‖ ≤ 1) (π : GaloisRepAdic R) :
    Continuous (fun g : Gal => j ((π.ρ g).charpoly.eval 1)) := by
  let b := Module.finBasisOfFinrankEq R π.V π.finrank_eq
  have hc : Continuous (fun g : Gal => j.mapMatrix (LinearMap.toMatrix b b (π.ρ g))) :=
    continuous_matrix fun i t => by
      change Continuous (fun g : Gal => j (LinearMap.toMatrix b b (π.ρ g) i t))
      simp only [LinearMap.toMatrix_apply]
      exact continuous_adic_entry j hj π (b.coord i) (b t)
  simp_rw [LinearMap.eval_charpoly, map_one, ← LinearMap.det_toMatrix b, map_sub,
    LinearMap.toMatrix_one, RingHom.map_det, map_sub, map_one]
  exact (continuous_const.sub hc).matrix_det

end Adic

section Determinant

variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V]

private theorem eval_one_conjugate (ρ : Gal →* Module.End R V) (r s : Gal) :
    (ρ (r * s * r⁻¹)).charpoly.eval 1 = (ρ s).charpoly.eval 1 := by
  rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly, map_one,
    show (1 : Module.End R V) - ρ (r * s * r⁻¹) = ρ r * (1 - ρ s) * ρ r⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, ← map_mul, ← map_mul],
    map_mul, map_mul, mul_right_comm, ← map_mul, ← ρ.map_mul, mul_inv_cancel, map_one, map_one, one_mul]

/-- A rank one submodule containing all differences forces the
characteristic polynomial to vanish at one, even over the coefficient ring. -/
theorem eval_one_of_ordinary_line (f : Module.End R V) (L : Submodule R V)
    (hb : ∃ b : Module.Basis (Fin 2) R V, L = R ∙ b 0) (h : ∀ x, f x - x ∈ L) :
    f.charpoly.eval 1 = 0 := by
  obtain ⟨b,rfl⟩ := hb
  have hrow (i : Fin 2) : LinearMap.toMatrix b b (1 - f) 1 i = 0 := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (h (b i))
    rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, one_apply_eq_self, ← neg_sub, ← ha]
    simp
  rw [LinearMap.eval_charpoly, map_one, ← LinearMap.det_toMatrix b, Matrix.det_fin_two, hrow, hrow]
  simp

end Determinant


section Transfer

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R]
local notation "k" => PadicAlgCl p

omit [CharZero R] in
/-- Adjoining the coefficient extension used to construct an ordinary
line preserves the bounded embedding into the p-adic algebraic closure. -/
theorem exists_bounded_extension [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (j : R →+* k) (hinj : Function.Injective j)
    (hj : ∀ a : ℤ_[p], j (algebraMap ℤ_[p] R a) = algebraMap ℤ_[p] k a)
    (S : Type) [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hS : Function.Injective (algebraMap R S)) :
    ∃ i : S →+* k, (∀ a, i (algebraMap R S a) = j a) ∧ ∀ x, ‖i x‖ ≤ 1 := by
  let : Algebra R k := j.toAlgebra
  let : Module.IsTorsionFree R k := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hS
  let i := IsAlgClosed.lift (R := R) (S := S) (M := k)
  let : Algebra ℤ_[p] S := ((algebraMap R S).comp (algebraMap ℤ_[p] R)).toAlgebra
  have : IsScalarTower ℤ_[p] R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite ℤ_[p] S := Module.Finite.trans R S
  refine ⟨i.toRingHom,i.commutes, norm_le_one_of_finite_padicInt i.toRingHom ?_⟩
  exact fun a => (i.commutes (algebraMap ℤ_[p] R a)).trans (hj a)

open HeckeRing.GL2 ModularFormClass ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

variable {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] [FiniteDimensional (PadicAlgCl p) V]

/-- Equality of Frobenius polynomials away from Np suffices to compare
the two determinants det(1 − σ) at every Galois element. -/
theorem eval_one_eq_of_good_frobenius
    (π : GaloisRepAdic R) (j : R →+* k) (hj : ∀ x, ‖j x‖ ≤ 1)
    (ρ : Representation k Gal V) (b : Module.Basis (Fin 2) k V)
    (hc : Continuous (fun s : Gal => LinearMap.toMatrix b b (ρ s)))
    (hf : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
      ∀ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ →
      ∀ s : Gal, A.IsFrobeniusAt s ℓ → (ρ s).charpoly = (π.ρ s).charpoly.map j)
    (s : Gal) : (ρ s).charpoly.eval 1 = j ((π.ρ s).charpoly.eval 1) := by
  have ht : Continuous (fun t : Gal => (ρ t).charpoly.eval 1) := by
    simp_rw [LinearMap.eval_charpoly, map_one, ← LinearMap.det_toMatrix b, map_sub,
      LinearMap.toMatrix_one]
    exact (continuous_const.sub hc).matrix_det
  refine closure_minimal ?_ (isClosed_eq ht (continuous_adic_eval_one j hj π))
    (dense_goodFrobeniusConjugates (insert p N.primeFactors) s)
  rintro _ ⟨ℓ,A,t,r,hℓ,hS,hA,ht',rfl⟩
  simp only [Finset.mem_insert,not_or] at hS
  have hN : ¬ ℓ ∣ N := fun h => hS.2 (Nat.mem_primeFactors.mpr ⟨hℓ,h,NeZero.ne _⟩)
  change (ρ (r * t * r⁻¹)).charpoly.eval 1 = j ((π.ρ (r * t * r⁻¹)).charpoly.eval 1)
  rw [eval_one_conjugate ρ, eval_one_conjugate π.ρ, hf ℓ hℓ hN hS.1 A hA t ht',
    ← eval_map_apply, map_one]

local notation "I" => IntermediateTateEigencharacters N ⊥ ∅ p k
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator N ⊥ ∅ p k) a.val
local notation "ρ" => intermediateTateEigenrepresentation N ⊥ ∅ p k

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N ⊥)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p ⊥).1
local instance (a : I) : AddCommGroup (E a) := Submodule.addCommGroup _
local instance (a : I) : Module.Free k (E a) := Module.Free.of_divisionRing _ _
local instance (a : I) : Module.Finite k (E a) :=
  Module.Finite.of_injective (E a).subtype Subtype.val_injective

/-- A single ordinary integral realization controls all the Tate blocks
with the same Frobenius polynomials. -/
theorem ordinaryTate_of_adic {g : Newform N 2} {ι : ℂ →+* k}
    (π : GaloisRepAdic R) (j : R →+* k) (hj : ∀ x, ‖j x‖ ≤ 1)
    (hf : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
      ∀ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ →
      ∀ s : Gal, A.IsFrobeniusAt s ℓ →
        (π.ρ s).charpoly.map j =
          X ^ 2 - C (ι (qCoeff g.toCuspForm ℓ)) * X + C ((ℓ : k) * ι (g.dirichletLift (ℓ : ZMod N))))
    (ho : ∀ A : ValuationSubring ℚbar, A.LiesOverPrime p →
      ∃ L : Submodule R π.V, (∃ b : Module.Basis (Fin 2) R π.V, L = R ∙ b 0) ∧
        ∀ s ∈ A.inertiaSubgroupIn ℚ, ∀ x, π.ρ s x - x ∈ L) :
    OrdinaryTate g p ι := by
  intro a h₂ ha A hA s hs
  obtain ⟨L,hb,hL⟩ := ho A hA
  let b := Module.finBasisOfFinrankEq k (E a) h₂
  have hc := continuous_intermediateTateEigenmatrix N ⊥ p k
    (continuous_padicInt_algebraMap_padicAlgCl p) ∅ a b
  have he := eval_one_eq_of_good_frobenius (N := N) π j hj (ρ a) b hc
    (fun ℓ hℓ hN hp B hB t ht => (ha ℓ hℓ hN (by simpa) B hB t ht).trans
      (hf ℓ hℓ hN hp B hB t ht).symm) s
  rw [IsRoot, he, eval_one_of_ordinary_line _ L hb (hL s hs), map_zero]

end Transfer

#print axioms exists_unit_root
#print axioms exists_bounded_extension
#print axioms eval_one_eq_of_good_frobenius
#print axioms ordinaryTate_of_adic

end
end Paper60.OggPort.Ribet
