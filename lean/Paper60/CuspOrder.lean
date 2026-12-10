/-
Source: Google DeepMind formal-papers, PaperLib/NumberTheory/ModularForms/ModularUnits.lean
Revision 91adefe6461210c45db016e24d90cbff62062886. Apache License 2.0.
The PaperLib contributors. Adapted imports for Paper 60.
-/
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
noncomputable section
open Asymptotics Complex Filter Function Matrix MulAction OnePoint Set Topology
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold MatrixGroups ModularForm

namespace Subgroup.CompactifiedQuotient

/-- **Asymptotic cusp-order bridge.** If `G ≠ 0` on `ΓP.CompactifiedQuotient` agrees with `f`
eventually in `D`'s scaling coordinate and `‖f (D.scaling⁻¹ • τ)‖ / ‖exp (2π i τ)‖ ^ α → L ≠ 0`
as `Im τ → ∞`, then `order (ofCusp D.cuspOrbit) G` is an integer `k` with `(k : ℝ) = D.width * α`.
-/
theorem order_ofCusp_eq_of_tendsto_norm_div_rpow {ΓP : Subgroup PSL(2, ℝ)}
    [DiscreteTopology ΓP] (D : ΓP.CuspDatum)
    {G : MeromorphicFunction ΓP.CompactifiedQuotient} (hG : G ≠ 0) {f : ℍ → ℂ}
    (hGf : ∀ᶠ z : ℍ in atImInfty,
      G (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))) = (f (D.scaling⁻¹ • z) : OnePoint ℂ))
    {α L : ℝ} (hL : L ≠ 0)
    (htend : Tendsto (fun τ : ℍ ↦
        ‖f (D.scaling⁻¹ • τ)‖ / ‖cexp (2 * Real.pi * I * (τ : ℂ))‖ ^ α)
      atImInfty (𝓝 L)) :
    ∃ k : ℤ,
      MeromorphicFunction.order (ofCusp D.cuspOrbit) G = (k : WithTop ℤ) ∧
        (k : ℝ) = D.width * α := by
  let fG : ℍ → ℂ := fun z ↦ G.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z)))
  let h : ℂ → ℂ := UpperHalfPlane.cuspFunction D.width fG
  have hper : Periodic (fG ∘ ofComplex) D.width :=
    TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul D
      (fun z ↦ G.finitePart (ofQuotient (Quotient.mk _ z))) fun g z ↦
        congrArg (fun p ↦ G.finitePart (ofQuotient p))
          (Quotient.sound (orbitRel_apply.mpr (mem_orbit z (g : ΓP))))
  have hmero : _root_.MeromorphicAt h 0 := meromorphicAt_cuspFunction_finitePart D G
  have hord_eq :
      MeromorphicFunction.order (ofCusp D.cuspOrbit) G = _root_.meromorphicOrderAt h 0 := by
    rw [← orderTop_laurentQExpansion D G, laurentQExpansion_apply,
      TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmero]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
    (hord_eq ▸ (MeromorphicFunction.order (ofCusp D.cuspOrbit)).ne_top_iff.mpr hG)
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hmero).mp hk.symm
  let q : ℍ → ℂ := fun τ ↦ Periodic.qParam D.width τ
  let u : ℍ → ℝ := fun τ ↦ ‖cexp (2 * Real.pi * I * (τ : ℂ))‖
  have hq_ne (τ : ℍ) : q τ ≠ 0 := Complex.exp_ne_zero _
  have hu_pos (τ : ℍ) : 0 < u τ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq_tend : Tendsto q atImInfty (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨UpperHalfPlane.qParam_tendsto_atImInfty D.width_pos, .of_forall hq_ne⟩
  have hq_norm (τ : ℍ) : ‖q τ‖ = u τ ^ (1 / D.width) := by
    simp only [q, u, Periodic.norm_qParam,
      TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul, coe_im]
    congr 1; ring
  have hlim_g : Tendsto (fun τ : ℍ ↦ ‖f (D.scaling⁻¹ • τ)‖ / ‖q τ‖ ^ (k : ℝ))
      atImInfty (𝓝 ‖g 0‖) := by
    refine ((hg_an.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).comp hq_tend).congr' ?_
    filter_upwards [hGf.mono fun _ hz ↦ MeromorphicFunction.finitePart_of_eq_coe hz,
      hq_tend.eventually hg_eq] with τ hτ1 hτ2
    have hhq : h (q τ) = G.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • τ))) :=
      UpperHalfPlane.eq_cuspFunction τ D.width_pos.ne' hper
    dsimp only [Function.comp_apply]
    rw [← hτ1, ← hhq, hτ2, sub_zero, smul_eq_mul, norm_mul, norm_zpow,
      ← Real.rpow_intCast (‖q τ‖) k,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hq_ne τ)) _).ne']
  have hpow_lim : Tendsto (fun τ : ℍ ↦ u τ ^ (α - (k : ℝ) / D.width))
      atImInfty (𝓝 (‖g 0‖ / L)) := by
    refine (hlim_g.div htend hL).congr' ?_
    filter_upwards [htend.eventually (isOpen_ne.mem_nhds hL)] with τ hτ
    dsimp only [Pi.div_apply]
    have hfn : ‖f (D.scaling⁻¹ • τ)‖ ≠ 0 := fun hf0 ↦ hτ (by simp [hf0])
    have hqk : ‖q τ‖ ^ (k : ℝ) = u τ ^ ((k : ℝ) / D.width) := by
      rw [hq_norm τ, ← Real.rpow_mul (hu_pos τ).le, one_div, inv_mul_eq_div]
    rw [hqk, Real.rpow_sub (hu_pos τ)]
    change (‖f (D.scaling⁻¹ • τ)‖ / u τ ^ ((k : ℝ) / D.width)) /
      (‖f (D.scaling⁻¹ • τ)‖ / u τ ^ α) = u τ ^ α / u τ ^ ((k : ℝ) / D.width)
    field_simp [hfn, (Real.rpow_pos_of_pos (hu_pos τ) _).ne']
  have hβ_zero : α - (k : ℝ) / D.width = 0 := by
    by_contra hβ
    have htexp (τ : ℍ) : u τ ^ (α - (k : ℝ) / D.width) =
        Real.exp (-(2 * Real.pi * (α - (k : ℝ) / D.width)) * τ.im) := by
      simp only [u, TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul, coe_im]
      congr 1; ring
    have hlim_exp : Tendsto (fun τ : ℍ ↦
        Real.exp (-(2 * Real.pi * (α - (k : ℝ) / D.width)) * τ.im))
        atImInfty (𝓝 (‖g 0‖ / L)) := by simpa only [htexp] using hpow_lim
    have him : Tendsto (fun τ : ℍ ↦ τ.im) atImInfty atTop := tendsto_comap
    rcases lt_or_gt_of_ne hβ with hneg | hpos
    · exact not_tendsto_atTop_of_tendsto_nhds hlim_exp (Real.tendsto_exp_atTop.comp
        (him.const_mul_atTop (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos two_pos Real.pi_pos)
          hneg))))
    · exact div_ne_zero (norm_ne_zero_iff.mpr hg_ne) hL (tendsto_nhds_unique hlim_exp
        (Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg
          (neg_neg_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hpos)))))
  refine ⟨k, hord_eq.trans hk.symm, ?_⟩
  rw [sub_eq_zero.mp hβ_zero, mul_div_cancel₀ _ D.width_pos.ne']

end Subgroup.CompactifiedQuotient
