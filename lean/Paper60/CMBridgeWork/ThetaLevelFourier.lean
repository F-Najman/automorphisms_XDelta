import Paper60.CMBridgeWork.ThetaLevelDual
import Paper60.CMBridgeWork.ThetaDirect

/-! # Finite Fourier cancellation for a primitive character

For the lattice J f the coefficient of a dual vector is a finite
character sum on the units modulo f. An additive character which
already factors through a proper divisor contributes zero.
-/

namespace Paper60.CMBridgeWork.IdealCharacters.ThetaClasses

open NumberField Ideal ZLattice Complex CMThetaForms
open UpperHalfPlane (coe_pos_real_smul)
open scoped NumberField Real RealInnerProductSpace UpperHalfPlane ModularForm

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {D M p : ℕ}

def additivePhase (σ : K →+* ℂ) (J : good f) (u : (𝓞 K ⧸ f)ˣ) (x : ℂ) : ℂ :=
  cexp (2 * π * I * ⟪point σ J (lift J u).val,x⟫)

private theorem phase_congr (σ : K →+* ℂ) (J : good f) (x : ℂ)
    {g : Ideal (𝓞 K)} (hg : f ≤ g) (h : ∀ y ∈ J.val * g, ∃ m : ℤ, ⟪point σ J y,x⟫ = m)
    {u v : (𝓞 K ⧸ f)ˣ} (hu : reduce hg u = reduce hg v) :
    additivePhase σ J u x = additivePhase σ J v x := by
  have hc : IsCoprime J.val g := Ideal.isCoprime_iff_sup_eq.mpr
    (top_unique ((mem_good.mp J.property).2.ge.trans (sup_le_sup_left hg _)))
  have ht : (lift J u).val - (lift J v).val ∈ J.val * g := by
    rw [Ideal.mul_eq_inf_of_isCoprime hc]
    refine ⟨J.val.sub_mem (lift J u).property (lift J v).property, Ideal.Quotient.eq.mp ?_⟩
    have e := congrArg Units.val hu
    change Ideal.Quotient.factor hg u.val = Ideal.Quotient.factor hg v.val at e
    rwa [← lift_spec J u,← lift_spec J v,Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk] at e
  obtain ⟨m,hm⟩ := h _ ht
  rw [map_sub,inner_sub_left] at hm
  rw [additivePhase,additivePhase,exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  have he := congrArg Complex.ofReal hm
  rw [ofReal_sub,ofReal_intCast] at he
  linear_combination (2 * π * I) * he

/-- The factor containing the inverse of the finite part has precisely
the same convention as the translated lattice sum. -/
def weightedPhase (ξ : HeckeChar K σ f) (J : good f) (u : (𝓞 K ⧸ f)ˣ) (x : ℂ) : ℂ :=
  (ξ.toFun J.val * (part ξ u).val)⁻¹ * additivePhase σ J u x

theorem weightedPhase_sum_zero [Fintype (𝓞 K ⧸ f)ˣ]
    (ξ : HeckeChar K σ f) (he : Exact (part ξ)) (J : good f) (x : ℂ)
    {g : Ideal (𝓞 K)} (hg : f < g) (h : ∀ y ∈ J.val * g, ∃ m : ℤ, ⟪point σ J y,x⟫ = m) :
    ∑ u, weightedPhase ξ J u x = 0 := by
  have hne : ¬ (reduce hg.le).ker ≤ (part ξ).ker :=
    fun hk => hg.ne ((exact_iff_kernel _ |>.mp he) g hg.le hk).symm
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hne
  change reduce hg.le t = 1 at ht
  change part ξ t ≠ 1 at ht'
  have hv : (part ξ t).val ≠ 1 := fun e => ht' (Units.ext e)
  have heq : (part ξ t).val * ∑ u, weightedPhase ξ J u x = ∑ u, weightedPhase ξ J u x := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft t) (fun u => weightedPhase ξ J u x)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have ht1 : reduce hg.le (t * u) = reduce hg.le u := by rw [map_mul,ht,one_mul]
    change (part ξ t).val * weightedPhase ξ J (t * u) x = _
    rw [weightedPhase,weightedPhase,phase_congr σ J x hg.le h ht1,
      map_mul,Units.val_mul,mul_inv,mul_inv,mul_inv]
    have hn := (part ξ t).ne_zero
    field_simp
  exact (mul_eq_zero.mp (show ((part ξ t).val - 1) * (∑ u, weightedPhase ξ J u x) = 0 by
    rw [sub_mul, one_mul, heq,sub_self])).resolve_left (sub_ne_zero.mpr hv)

/-- The theta monomial on the dual lattice after the dilation by M. -/
def dualMonomial (M : ℕ) (x : ℂ) (τ : ℍ) : ℂ :=
  cexp (π * I * (‖x‖ ^ 2 : ℝ) * ((M : ℂ) * (τ : ℂ))) * x

theorem dualMonomial_eq_qParam {n : ℕ} {x : ℂ}
    (hn : (M : ℝ) * ‖x‖ ^ 2 = 2 * n) (τ : ℍ) :
    dualMonomial M x τ = Function.Periodic.qParam 1 τ ^ n * x := by
  rw [dualMonomial,Function.Periodic.qParam,← exp_natCast_mul]
  have h := congrArg Complex.ofReal hn
  push_cast at h ⊢
  congr 2
  rw [div_one]
  linear_combination (π * I * (τ : ℂ)) * h

set_option maxHeartbeats 600000 in
theorem summable_phase [NeZero M] (σ : K →+* ℂ) (J : good f) (u : (𝓞 K ⧸ f)ˣ)
    [DiscreteTopology (cmLattice σ J)] [IsZLattice ℝ (cmLattice σ J)] (τ : ℍ) :
    Summable fun x : dual (cmLattice σ J) =>
      additivePhase σ J u x * dualMonomial M x τ := by
  let t : {r : ℝ // 0 < r} := ⟨M, Nat.cast_pos.mpr (NeZero.pos M)⟩
  have hs : Summable fun x : dual (cmLattice σ J) => dualMonomial M x τ := by
    simpa only [zero_add,coe_pos_real_smul,Complex.real_smul,t,Complex.ofReal_natCast,dualMonomial]
      using summable_linearTheta (dual (cmLattice σ J)) 0 (t • τ)
  apply Summable.of_norm
  refine hs.norm.congr fun x => ?_
  have h : ‖additivePhase σ J u x‖ = 1 := by
    rw [additivePhase,norm_exp]
    simp
  rw [norm_mul,h,one_mul]


variable [Fintype (𝓞 K ⧸ f)ˣ]

def dualClassSum (ξ : HeckeChar K σ f) (J : good f) (M : ℕ) (τ : ℍ) : ℂ :=
  ∑' x : dual (cmLattice σ J), (∑ u, weightedPhase ξ J u x) * dualMonomial M x τ

omit [Fintype (𝓞 K ⧸ f)ˣ] in
private theorem summable_weighted [NeZero M] (ξ : HeckeChar K σ f) (J : good f)
    [DiscreteTopology (cmLattice σ J)] [IsZLattice ℝ (cmLattice σ J)] (τ : ℍ)
    (u : (𝓞 K ⧸ f)ˣ) :
    Summable fun x : dual (cmLattice σ J) =>
      weightedPhase ξ J u x * dualMonomial M x τ := by
  simp only [weightedPhase,mul_assoc]
  exact (summable_phase σ J u τ).mul_left _

theorem dualClassSum_expand [NeZero M] (ξ : HeckeChar K σ f) (J : good f)
    [DiscreteTopology (cmLattice σ J)] [IsZLattice ℝ (cmLattice σ J)] (τ : ℍ) :
    dualClassSum ξ J M τ =
      ∑ u, (ξ.toFun J.val * (part ξ u).val)⁻¹ *
        ∑' x : dual (cmLattice σ J), additivePhase σ J u x * dualMonomial M x τ := by
  rw [dualClassSum]
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun u _ => summable_weighted (M := M) ξ J τ u)]
  exact Finset.sum_congr rfl fun u _ => by simp only [weightedPhase,mul_assoc,tsum_mul_left]

/-- Every surviving dual monomial has frequency prime to p. -/
theorem dualClassSum_sum_zero [NeZero M]
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (he : Exact (part ξ)) (hf : f ≠ ⊥) (J : good f)
    (hM : M = D * absNorm f) (hp : p.Prime)
    (hs : p ∣ absNorm f ∧ (DimensionBridge.splitType D p = .split → f ≤ span {(p : 𝓞 K)}))
    (τ : ℍ) : ∑ j ∈ Finset.range p, dualClassSum ξ J M (((j : ℝ) / p) +ᵥ τ) = 0 := by
  let := (even_cmLattice σ hK hd J).discreteTopology
  let := isZLattice_cmLattice σ hK hd hf J
  have ht (z : ℍ) : Summable fun x : dual (cmLattice σ J) =>
      (∑ u, weightedPhase ξ J u x) * dualMonomial M x z := by
    simp_rw [Finset.sum_mul]
    exact summable_sum fun u _ => summable_weighted ξ J z u
  unfold dualClassSum
  rw [← Summable.tsum_finsetSum (s := Finset.range p) (fun j _ => ht (((j : ℝ) / p) +ᵥ τ))]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro x
  obtain ⟨n,hn,hi⟩ := dual_frequency σ hK hd hf J hp hs x.property
  have hnm : (M : ℝ) * ‖(x : ℂ)‖ ^ 2 = 2 * n := by rw [hM,Nat.cast_mul,hn]
  rw [← Finset.mul_sum]
  by_cases h : p ∣ n
  · obtain ⟨g,hg,h'⟩ := hi h
    rw [weightedPhase_sum_zero ξ he J _ hg h',zero_mul]
  · simp_rw [dualMonomial_eq_qParam hnm]
    rw [← Finset.sum_mul,sum_qParam_pow_eq_zero hp h,zero_mul,mul_zero]

end
end Paper60.CMBridgeWork.IdealCharacters.ThetaClasses
