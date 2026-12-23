import CheckRibetInertiaOpposite

/-! # Choosing the unramified CM character at the Tate prime

When each inertia operator on the rank-two representation has eigenvalue
one, the inertia group is covered by the two character kernels. Hence one
of the two characters is trivial on the whole group. Either choice gives
the prescribed arithmetic Frobenius polynomials.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.IdealCharacters CMBridgeWork.RibetRestriction
open CMThetaForms NumberField Ideal HeckeRing.GL2 ModularFormClass Representation Polynomial
open ModularCurve Paper60.OggHecke
open scoped NumberField Pointwise ModularForm TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

/-- If every element of I has eigenvalue 1, one can choose the CM
eigenline to be pointwise fixed by the intersection of H and I. -/
theorem exists_character_fixed {k G V : Type} [Field k] [IsAlgClosed k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : G →* Module.End k V} {H : Subgroup G} [H.Normal]
    (h₂ : Module.finrank k V = 2) (hz : VanishesOff ρ H)
    {t : G} (ht : t ∉ H) {I : Subgroup G}
    (ho : ∀ s ∈ I, (ρ s).charpoly.IsRoot 1) :
    ∃ ψ : H →* kˣ, OnLine ρ H ψ ∧ ∀ s : H, s.val ∈ I → ψ s = 1 := by
  obtain ⟨ψ,hψ⟩ := exists_character h₂ hz ht
  let c : H →* H :=
    { toFun := fun s ↦ ⟨_, Subgroup.Normal.conj_mem _ s.property t⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        simp [mul_assoc] }
  let χ := ψ.comp c
  have hh : I.subgroupOf H ≤ ψ.ker ∨ I.subgroupOf H ≤ χ.ker := by
    apply SubgroupClass.subset_union.mp
    intro s hs
    have hc := ho s.val hs
    let b := Module.finBasisOfFinrankEq k V h₂
    have h := hψ.split h₂ hz ht s (c s).property
    change LinearMap.trace k V (ρ s.val) = (ψ s : k) + (χ s : k) ∧
      LinearMap.det (ρ s.val) = (ψ s : k) * (χ s : k) at h
    rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_fin_two, LinearMap.det_toMatrix,
      ← LinearMap.trace_eq_matrix_trace, h.1, h.2, Polynomial.IsRoot] at hc
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hc
    have he : ((ψ s : k) - 1) * ((χ s : k) - 1) = 0 := by linear_combination hc
    exact (mul_eq_zero.mp he).imp
      (fun e ↦ MonoidHom.mem_ker.mpr (Units.ext (sub_eq_zero.mp e)))
      (fun e ↦ MonoidHom.mem_ker.mpr (Units.ext (sub_eq_zero.mp e)))
  rcases hh with h | h
  · exact ⟨ψ,hψ,fun _ hs ↦ h hs⟩
  refine ⟨χ,?_,fun _ hs ↦ h hs⟩
  obtain ⟨v,hv,he⟩ := hψ
  refine ⟨ρ t⁻¹ v, fun e ↦ hv ?_, fun s ↦ ?_⟩
  · have := congrArg (ρ t) e
    rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
      map_zero] at this
  · change ρ s.val (ρ t⁻¹ v) = (ψ (c s) : k) • ρ t⁻¹ v
    rw [← map_smul, ← he, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    change ρ (s.val * t⁻¹) v = ρ (t⁻¹ * (t * s.val * t⁻¹)) v
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]

variable {K : Type} [Field K] [NumberField K] [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar]
    {p : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 K)}

/-- A prolongation with any prescribed prime of the quadratic field as its centre. -/
theorem exists_center (hK : Module.finrank ℚ K = 2) (hQ : Q.IsPrime) (hm : (p : 𝓞 K) ∈ Q) :
    ∃ A : ValuationSubring ℚbar, A.LiesOverPrime p ∧ center K A 1 = Q := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨A,ha,_⟩ := frob_good hp
  obtain ⟨t,ht⟩ := exists_move_prime hK hp (center_isPrime K A 1) hQ
    (mem_center_natCast K 1 ha) hm
  have hnon (x : ℚbar) : x ∈ (t • A).nonunits ↔ t⁻¹ x ∈ A.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      map_inv₀, map_eq_zero_iff _ (AlgEquiv.injective _)]
  have hn : Q ≠ ⊥ := by
    intro hz
    rw [hz, Ideal.mem_bot] at hm
    exact hp.ne_zero (by exact_mod_cast hm)
  refine ⟨t • A, (hnon _).mpr (by rw [map_natCast]; exact ha),
    ((hQ.isMaximal hn).eq_of_le (center_isPrime K (t • A) 1).ne_top ?_).symm⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := (ht x).mp hx
  rw [mem_center, inv_one, AlgEquiv.one_apply, hnon, he]
  simpa only [mem_center, inv_one, AlgEquiv.one_apply] using hy

#print axioms exists_character_fixed
#print axioms exists_center


variable {N D : ℕ} [NeZero N] (hd : Int.IsFundamentalDiscr (-(D : ℤ)))
    [NeZero (-(D : ℤ)).natAbs] (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {g : Newform N 2} {ι : ℂ →+* PadicAlgCl p}

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

/-- A rank-two realization with classical Frobenius and one inertia
eigenvalue 1 above p supplies a CM character with the required local
condition at the chosen prime. -/
theorem exists_cmFrobenius_of_inertia (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) (hg : HasCMBy g D) (hQ : Q.IsPrime) (hm : (p : 𝓞 K) ∈ Q)
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k Gal V) (h₂ : Module.finrank k V = 2)
    (b : Module.Basis (Fin 2) k V)
    (hc : Continuous (fun s : Gal ↦ LinearMap.toMatrix b b (ρ s)))
    (hf : ClassicalPrimitiveFrobenius g.dirichletLift g.toCuspForm ρ ι {p})
    (hur : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p → ∀ A : ValuationSubring ℚbar,
      A.LiesOverPrime ℓ → ∀ s ∈ A.inertiaSubgroupIn ℚ, ρ s = 1)
    (ho : ∀ A : ValuationSubring ℚbar, A.LiesOverPrime p →
      ∀ s ∈ A.inertiaSubgroupIn ℚ, (ρ s).charpoly.IsRoot 1) :
    ∃ ψ : U →* kˣ, CMFrobenius hd κ g p ι ψ ∧ UnramifiedOpposite hd κ ψ Q := by
  obtain ⟨A,ha,hA⟩ := exists_center hK hQ hm
  have ht : Continuous (fun s : Gal ↦ LinearMap.trace k V (ρ s)) :=
    hc.matrix_trace.congr fun s ↦ (LinearMap.trace_eq_matrix_trace k b (ρ s)).symm
  have hz := vanishesOff_cmSign hd κ g hg ρ ι {p} h₂ ht hf
  obtain ⟨ψ,hψ,hfix⟩ := exists_character_fixed h₂ hz (other_outside hd κ) (ho A ha)
  refine ⟨ψ, ⟨hψ.continuous b hc, ?_, ?_, ?_, ?_⟩,
    unramifiedOpposite_of_inertia hd κ hK hD ha hA hfix⟩
  · intro ℓ hℓ hN hp B hB s hs
    by_contra he
    have hzero := hz s he
    rw [hur ℓ hℓ hN hp B hB s hs, LinearMap.trace_one, h₂] at hzero
    norm_num at hzero
  · intro ℓ hℓ hN hp B hB s hs
    obtain ⟨v,hv,he⟩ := hψ
    apply Units.ext
    apply smul_left_injective k hv
    dsimp only
    rw [← he, hur ℓ hℓ hN hp B hB s.val hs, Units.val_one, one_smul]
    rfl
  · intro ℓ hℓ hN hp B hB s hs hmem t ht hc'
    obtain ⟨htr,hdet⟩ := trace_det_of_rankTwo_charpoly (ρ s) _ _ h₂
      (hf ℓ hℓ hN (by simpa) B hB s hs)
    rw [← htr,← hdet]
    exact hψ.split h₂ hz ht ⟨_,hmem⟩ hc'
  · intro ℓ hℓ hN hp B hB s hs hmem hsq
    obtain ⟨htr,hdet⟩ := trace_det_of_rankTwo_charpoly (ρ s) _ _ h₂
      (hf ℓ hℓ hN (by simpa) B hB s hs)
    rw [← htr,← hdet]
    exact hψ.inert h₂ hz hmem hsq

section Native

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator M H S p k) a.val

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH M H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
local instance (a : I) : AddCommGroup (E a) := Submodule.addCommGroup _
local instance (a : I) : Module.Free k (E a) := Module.Free.of_divisionRing _ _
local instance (a : I) : Module.Finite k (E a) :=
  Module.Finite.of_injective (E a).subtype Subtype.val_injective

/-- The part of ordinarity needed here. Each inertia operator above the
Tate prime has eigenvalue 1 on the rank-two block with the classical
Frobenius polynomials of g. -/
def OrdinaryTate (g : Newform N 2) (p : ℕ) [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p) : Prop :=
  ∀ a : IntermediateTateEigencharacters N ⊥ ∅ p (PadicAlgCl p),
    Module.finrank (PadicAlgCl p)
      (heckeEigenspace (intermediateGoodTateOperator N ⊥ ∅ p (PadicAlgCl p)) a.val) = 2 →
    ClassicalPrimitiveFrobenius g.dirichletLift g.toCuspForm
      (intermediateTateEigenrepresentation N ⊥ ∅ p (PadicAlgCl p) a) ι {p} →
    ∀ A : ValuationSubring ℚbar, A.LiesOverPrime p →
      ∀ s ∈ A.inertiaSubgroupIn ℚ,
        (intermediateTateEigenrepresentation N ⊥ ∅ p (PadicAlgCl p) a s).charpoly.IsRoot 1

/-- On the actual Tate representation of a CM newform, this single
eigenvalue condition suffices for unramifiedness at the prescribed prime. -/
theorem exists_cmFrobenius_of_ordinary (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) (hg : HasCMBy g D) (hQ : Q.IsPrime) (hm : (p : 𝓞 K) ∈ Q)
    (ho : OrdinaryTate g p ι) :
    ∃ ψ : U →* kˣ, CMFrobenius hd κ g p ι ψ ∧ UnramifiedOpposite hd κ ψ Q := by
  have hg' := flt_isPrimitiveForm_of_tauceti_newform g
  have htriv : ∀ u : (ZMod N)ˣ, u ∈ (⊥ : Subgroup (ZMod N)ˣ) →
      DirichletCharacter.changeLevel (dvd_refl N) g.dirichletLift (u : ZMod N) = 1 := by
    intro u hu
    rw [Subgroup.mem_bot.mp hu,Units.val_one,map_one]
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    (primitivePacket N ∅ (dvd_refl N) g.dirichletLift g.toCuspForm)
  let f := ι.comp ev.range.subtype
  obtain ⟨a, _, h₂, _, ha, _, _, hur, _⟩ :=
    exists_classicallyNormalized_primitiveTateQuotient N ∅ ⊥ p k hg' Set.finite_empty htriv f
  have hf := (classicalPrimitiveFrobenius_of_primitiveTateBlock N ⊥ ∅ p hg' Set.finite_empty
    htriv ι a (fun j ↦ ha j) {p} (by simp) (by simp)).2
  let V := heckeEigenspace (intermediateGoodTateOperator N ⊥ ∅ p k) a.val
  let b := Module.finBasisOfFinrankEq k V h₂
  have hc := continuous_intermediateTateEigenmatrix N ⊥ p k
    (continuous_padicInt_algebraMap_padicAlgCl p) ∅ a b
  exact exists_cmFrobenius_of_inertia hd κ hK hD hg hQ hm
    (intermediateTateEigenrepresentation N ⊥ ∅ p k a) h₂ b hc hf hur (ho a h₂ hf)

end Native

#print axioms exists_cmFrobenius_of_inertia
#print axioms exists_cmFrobenius_of_ordinary

end
end Paper60.OggPort.Ribet
