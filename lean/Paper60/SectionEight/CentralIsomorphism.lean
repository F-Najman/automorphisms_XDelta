import Paper60.SectionEight.CentralQuartics

/-! # The two intermediate function fields at level 24

The canonical line sections in `QuarticGlue.exists_linear_of_smoothQuartic` apply
also to distinct quartic presentations of the same function field. Here we transport
a putative isomorphism into the second field and compare both presentations in it.
-/

namespace Paper60.SectionEight.CentralQuartics

open MvPolynomial TauCeti IntermediateField Paper60.QuarticGlue
open scoped IntermediateField Manifold ContDiff

variable {F : Type*} [Field F] [Algebra ℂ F] {G : MvPolynomial (Fin 3) ℂ}

private theorem linear_of_two_quartics (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) (hG : G.IsHomogeneous 4)
    (hsm : ∀ b : Fin 3 → ℂ, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental ℂ x) (hy0 : y ≠ 0) (hgen : ℂ⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous 4)
    (hsmP : ∀ b : Fin 3 → ℂ, b ≠ 0 → aeval b P = 0 → ∃ l, aeval b (pderiv l P) ≠ 0)
    {r s : F} (hσx : Transcendental ℂ r) (hσy0 : s ≠ 0) (hσgen : ℂ⟮r, s⟯ = ⊤)
    (hσh : aeval ![r, s, 1] P = 0) :
    ∃ w : F, w ≠ 0 ∧ ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B.det ≠ 0 ∧
      ![r, s, 1] = w • (B.map (algebraMap ℂ F)).mulVec ![x, y, 1] := by
  set ι := algebraMap ℂ F
  have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0]; exact isAlgebraic_zero)
  have hσx0 : r ≠ 0 := fun h0 => hσx (by rw [h0]; exact isAlgebraic_zero)
  set ux := Units.mk0 x hx0
  set uy := Units.mk0 y hy0
  set vx := Units.mk0 (r) hσx0
  set vy := Units.mk0 (s) hσy0
  have hcl := divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous (K := ℂ)
    hF hex hG hsm (x := ux) (y := uy) hx hgen h
  have hcl' := divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous (K := ℂ)
    hF hex hP hsmP (x := vx) (y := vy) hσx hσgen hσh
  have hRR := riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous (K := ℂ)
    hF hG hsm (x := ux) (y := uy) hx hgen h
  have hRR' := riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous (K := ℂ)
    hF hP hsmP (x := vx) (y := vy) hσx hσgen hσh
  set D := (((4 : ℕ) : ℤ) - 3) • (Divisor.poles hF ux ⊔ Divisor.poles hF uy) with hD
  set D' := (((4 : ℕ) : ℤ) - 3) • (Divisor.poles hF vx ⊔ Divisor.poles hF vy) with hD'
  obtain ⟨g, hg⟩ := (Place.orderSystem hF).linearlyEquivalent_iff_exists_principalDivisor.mp
    ((Place.orderSystem hF).divisorClass_eq_iff.mp (hcl'.trans hcl.symm))
  rw [Divisor.principalDivisor_eq hF] at hg
  set z : Fˣ := Additive.toMul g
  have hDD : D' - Divisor.principal hF z = D := by rw [hg, sub_sub_cancel]
  have hmem : ∀ f ∈ riemannRochSpace D', (z : F) * f ∈ riemannRochSpace D := fun f hf => by
    rw [← hDD]; exact mul_mem_riemannRochSpace_sub_principal hF z hf
  have hm1 : (1 : F) ∈ riemannRochSpace D' := by
    rw [hRR']; exact Submodule.subset_span ⟨(0, 0), by simp, by simp⟩
  have hmx : r ∈ riemannRochSpace D' := by
    rw [hRR']; exact Submodule.subset_span ⟨(1, 0), by simp, by simp [vx]⟩
  have hmy : s ∈ riemannRochSpace D' := by
    rw [hRR']; exact Submodule.subset_span ⟨(0, 1), by simp, by simp [vy]⟩
  have hmem' : ∀ f ∈ riemannRochSpace D', ∃ a b c : ℂ, (z : F) * f = ι a * x + ι b * y + ι c :=
    fun f hf => by
      have := hmem f hf
      rw [hRR] at this
      simpa [ux, uy] using exists_eq_of_mem_span this
  obtain ⟨a1, b1, c1, h1⟩ := hmem' _ hmx
  obtain ⟨a2, b2, c2, h2⟩ := hmem' _ hmy
  obtain ⟨a3, b3, c3, h3⟩ := hmem' _ hm1
  have hz0 : (z : F) ≠ 0 := z.ne_zero
  set B : Matrix (Fin 3) (Fin 3) ℂ := !![a1, b1, c1; a2, b2, c2; a3, b3, c3] with hB
  have hvec : (z : F) • ![r, s, 1] = (B.map ι).mulVec ![x, y, 1] := by
    ext i
    fin_cases i
    · simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h1
    · simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h2
    · simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h3
  refine ⟨(z : F)⁻¹, inv_ne_zero hz0, B, ?_, ?_⟩
  · intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have E0 : ι (v 0) * ι a1 + ι (v 1) * ι a2 + ι (v 2) * ι a3 = 0 := by
      have := congrArg ι (congrFun hv 0)
      simpa [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
    have E1 : ι (v 0) * ι b1 + ι (v 1) * ι b2 + ι (v 2) * ι b3 = 0 := by
      have := congrArg ι (congrFun hv 1)
      simpa [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
    have E2 : ι (v 0) * ι c1 + ι (v 1) * ι c2 + ι (v 2) * ι c3 = 0 := by
      have := congrArg ι (congrFun hv 2)
      simpa [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
    have hrel : ι (v 0) * r + ι (v 1) * s + ι (v 2) = 0 := by
      have : (z : F) * (ι (v 0) * r + ι (v 1) * s + ι (v 2)) = 0 := by
        linear_combination ι (v 0) * h1 + ι (v 1) * h2 + ι (v 2) * h3 + x * E0 + y * E1 + E2
      exact (mul_eq_zero.mp this).resolve_left hz0
    obtain ⟨e0, e1, e2⟩ := eq_zero_of_smoothQuartic hP hsmP hσx hσh hrel
    exact hv0 (by ext i; fin_cases i <;> assumption)
  · rw [← hvec, smul_smul, inv_mul_cancel₀ hz0, one_smul]

/-- The actual meromorphic function fields of the two intermediate curves of level 24
are not isomorphic over ℂ. -/
theorem not_isomorphic_field (σ : L24.K24 ≃ₐ[ℂ] L24B.K24) : False := by
  let a := L24.rX / L24.rT
  let b := L24.rS / L24.rT
  let x := L24B.rX / L24B.rT
  let y := L24B.rS / L24B.rT
  have ha : Transcendental ℂ a := L24.model24.1
  have hb : b ≠ 0 := L24.model24.2.2.2
  have hσx : Transcendental ℂ (σ a) := fun h => ha (by simpa using h.algHom σ.symm.toAlgHom)
  have hσy : σ b ≠ 0 := (map_ne_zero σ).mpr hb
  have hσgen : ℂ⟮σ a, σ b⟯ = ⊤ := by
    have hm : (ℂ⟮a, b⟯).map (σ : L24.K24 →ₐ[ℂ] L24B.K24) = ℂ⟮σ a, σ b⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_pair]; rfl
    have hgen : ℂ⟮a, b⟯ = ⊤ := L24.hgen24
    rw [← hm, hgen, eq_top_iff]
    intro t _
    rw [IntermediateField.mem_map]
    exact ⟨σ.symm t, IntermediateField.mem_top, by simp⟩
  have hσh : aeval ![σ a, σ b, 1] L24.GP = 0 := by
    have h0 : aeval ![a, b, 1] L24.GP = 0 := L24.model24.2.1
    have h := congrArg σ.toAlgHom h0
    rw [MvPolynomial.comp_aeval_apply, map_zero] at h
    have hv : (fun i => σ.toAlgHom (![a, b, (1 : L24.K24)] i)) = ![σ a, σ b, 1] := by
      ext i
      fin_cases i <;> simp
    rwa [hv] at h
  obtain ⟨w, hw, B, hB, hvec⟩ := linear_of_two_quartics L24B.k24_isFunctionField
    L24B.k24_isIntegrallyClosedIn L24B.G2P_isHomogeneous L24B.G2P_smooth
    L24B.model24.1 L24B.model24.2.2.2 L24B.hgen24 L24B.model24.2.1
    L24.GP_isHomogeneous L24.GP_smooth hσx hσy hσgen hσh
  let u := (B.map (algebraMap ℂ L24B.K24)).mulVec ![x, y, 1]
  have hu : aeval u L24.GP = 0 := by
    have e : aeval ![σ a, σ b, 1] L24.GP = w ^ 4 * aeval u L24.GP := by
      change ![σ a, σ b, 1] = w • u at hvec
      rw [hvec, L24.aeval_GP, L24.aeval_GP]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e] at hσh
    exact (mul_eq_zero.mp hσh).resolve_left (pow_ne_zero _ hw)
  have hQ : aeval ![x, y, 1] (MvPolynomial.linearSubst B L24.GP) = 0 := by
    rw [MvPolynomial.aeval_linearSubst]
    exact hu
  obtain ⟨c, hc⟩ := L24B.quartic_kernel
    (L24B.pow_indep L24B.model24.1 L24B.hgen24 L24B.hrank24) L24B.model24.2.1
    (L24.GP_isHomogeneous.linearSubst B) hQ
  refine not_equivalent B hB c fun v => ?_
  rw [← L24.eval_GP, ← L24B.eval_G2P, ← MvPolynomial.eval_linearSubst, hc, eval_mul, eval_C]

/-- There is no biholomorphism from the {±1, ±5} quotient to the {±1, ±7} quotient. -/
theorem not_isomorphic (e : L24B.X24 ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ L24.X24) : False :=
  not_isomorphic_field (RiemannSurface.MeromorphicFunction.comapAlgEquiv e)

end Paper60.SectionEight.CentralQuartics
