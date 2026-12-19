import Paper60.OpenAILevel16Work.MobiusAction

/-! The induced action on the degree-two line preserves the five roots of the
quintic together with infinity. -/

namespace Paper60.OpenAILevel16Work.BranchAction

open Model QuadraticModel MobiusAction Polynomial
open Paper60.IndependentWork.X16Hyperelliptic (f16 F16 F16_div branchPoints coe_mem_branchPoints
  infty_mem_branchPoints)
open Paper60.IndependentWork.X13BranchStabilizer (mk2 mk2_00 mk2_01 mk2_10 mk2_11)
open scoped MatrixGroups Pointwise

noncomputable section

private theorem map_f16 {K L : Type*} [Field K] [Field L] (φ : K →+* L) (x : K) :
    φ (f16 x) = f16 (φ x) := by
  simp [f16, map_ofNat]

private def binaryForm {R : Type*} [CommRing R] (u v : R) : R :=
  v * u * (u ^ 2 + v ^ 2) * (u ^ 2 + 2 * u * v - v ^ 2)

private theorem map_binaryForm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : R) :
    φ (binaryForm u v) = binaryForm (φ u) (φ v) := by
  simp [binaryForm, map_ofNat]

private def line (a b : ℂ) : ℂ[X] := C a * X + C b

private theorem natDegree_line_le (a b : ℂ) : (line a b).natDegree ≤ 1 := by
  unfold line
  compute_degree

private theorem degree_binaryForm_bound (a b c d : ℂ) :
    (binaryForm (line a b) (line c d)).natDegree ≤ 6 := by
  unfold binaryForm line
  compute_degree

private theorem coeff_binaryForm (a b c d : ℂ) :
    (binaryForm (line a b) (line c d)).coeff 6 = F16 a c := by
  let u := line a b
  let v := line c d
  have hu : u.natDegree ≤ 1 := natDegree_line_le _ _
  have hv : v.natDegree ≤ 1 := natDegree_line_le _ _
  have hu1 : u.coeff 1 = a := by simp [u, line]
  have hv1 : v.coeff 1 = c := by simp [v, line]
  have huv : (u * v).natDegree ≤ 2 := natDegree_mul_le.trans (add_le_add hu hv)
  have hvu : (v * u).natDegree ≤ 2 := natDegree_mul_le.trans (add_le_add hv hu)
  have hu2 : (u ^ 2).natDegree ≤ 2 := natDegree_pow_le.trans (by omega)
  have hv2 : (v ^ 2).natDegree ≤ 2 := natDegree_pow_le.trans (by omega)
  have hmid : (u ^ 2 + v ^ 2).natDegree ≤ 2 := natDegree_add_le_of_le hu2 hv2
  have hC : (2 : ℂ[X]) = C 2 := (map_ofNat C 2).symm
  have htwice : (2 * (u * v)).natDegree ≤ 2 := by
    rw [hC]
    exact (natDegree_C_mul_le _ _).trans huv
  have hlast : (u ^ 2 + 2 * u * v - v ^ 2).natDegree ≤ 2 := by
    rw [mul_assoc]
    exact natDegree_sub_le_of_le (natDegree_add_le_of_le hu2 htwice) hv2
  have hleft : (v * u * (u ^ 2 + v ^ 2)).natDegree ≤ 4 :=
    natDegree_mul_le.trans (add_le_add hvu hmid)
  change (v * u * (u ^ 2 + v ^ 2) * (u ^ 2 + 2 * u * v - v ^ 2)).coeff 6 = _
  rw [coeff_mul_add_eq_of_natDegree_le hleft hlast, coeff_mul_add_eq_of_natDegree_le hvu hmid,
    coeff_mul_add_eq_of_natDegree_le hv hu, coeff_add, coeff_sub, coeff_add,
    mul_assoc (2 : ℂ[X]) u v, hC, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le hu hv]
  change v.coeff 1 * u.coeff 1 * ((u ^ 2).coeff 2 + (v ^ 2).coeff 2) *
    ((u ^ 2).coeff 2 + 2 * (u.coeff 1 * v.coeff 1) - (v ^ 2).coeff 2) = _
  rw [coeff_pow_of_natDegree_le hu, coeff_pow_of_natDegree_le hv, hu1, hv1, F16]
  ring

private theorem eq_poly_square_mul_of_eq_square_mul {P Q : ℂ[X]} (hQ : Squarefree Q)
    {r : RatFunc ℂ}
    (h : algebraMap ℂ[X] (RatFunc ℂ) P = r ^ 2 * algebraMap ℂ[X] (RatFunc ℂ) Q) :
    ∃ S : ℂ[X], P = S ^ 2 * Q := by
  have hd : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr r.denom_ne_zero
  have hp : P * r.denom ^ 2 = r.num ^ 2 * Q := by
    apply RatFunc.algebraMap_injective ℂ
    rw [← RatFunc.num_div_denom r] at h
    rw [map_mul, map_mul, map_pow, map_pow, h]
    field_simp
  have hcop := (RatFunc.isCoprime_num_denom r).symm.pow (m := 2) (n := 2)
  have hdiv : r.denom ^ 2 ∣ Q := by
    apply hcop.dvd_of_dvd_mul_right
    exact ⟨P, by rw [mul_comm Q, ← hp, mul_comm]⟩
  obtain ⟨u, hu⟩ := hQ _ (by rwa [sq] at hdiv)
  refine ⟨r.num * (↑u⁻¹ : ℂ[X]), ?_⟩
  calc
    P = (P * r.denom ^ 2) * (↑u⁻¹ : ℂ[X]) ^ 2 := by
      rw [mul_assoc, ← mul_pow, ← hu, Units.mul_inv, one_pow, mul_one]
    _ = _ := by rw [hp]; ring

private theorem branch_image_of_binaryForm_zero {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hfinite : ∀ ρ : ℂ, f16 ρ = 0 → F16 (a * ρ + b) (c * ρ + d) = 0)
    (hinfty : F16 a c = 0) : mk2 a b c d hdet • branchPoints ℂ = branchPoints ℂ := by
  have hsub : mk2 a b c d hdet • branchPoints ℂ ⊆ branchPoints ℂ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Set.mem_smul_set.mp hp
    rcases hq with hq | ⟨ρ, rfl, hρ⟩
    · subst q
      rw [OnePoint.smul_infty_eq_ite]
      change (if c = 0 then OnePoint.infty else ((a / c : ℂ) : OnePoint ℂ)) ∈ branchPoints ℂ
      by_cases hc : c = 0
      · rw [ite_eq_left hc]
        exact infty_mem_branchPoints (K := ℂ)
      · rw [ite_eq_right hc, coe_mem_branchPoints]
        rw [F16_div a c hc] at hinfty
        exact (mul_eq_zero.mp hinfty).resolve_left (pow_ne_zero _ hc)
    · rw [OnePoint.smul_some_eq_ite]
      change (if c * ρ + d = 0 then OnePoint.infty
        else (((a * ρ + b) / (c * ρ + d) : ℂ) : OnePoint ℂ)) ∈ branchPoints ℂ
      by_cases h : c * ρ + d = 0
      · rw [ite_eq_left h]
        exact infty_mem_branchPoints (K := ℂ)
      · rw [ite_eq_right h, coe_mem_branchPoints]
        have he := hfinite ρ hρ
        rw [F16_div _ _ h] at he
        exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h)
  have hq : quintic ≠ 0 := quintic_squarefree.ne_zero
  have hfinite' : (branchPoints ℂ).Finite := by
    refine ((Set.finite_singleton OnePoint.infty).union
      ((Polynomial.finite_setOfPred_isRoot hq).image ((↑) : ℂ → OnePoint ℂ))).subset ?_
    rintro p (rfl | ⟨ρ, rfl, hρ⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨ρ, ?_, rfl⟩
      simpa [Polynomial.IsRoot, quintic, f16] using hρ
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_smul_set]) hfinite'

/-- Every field automorphism induces a Möbius map preserving the actual model's branch set. -/
theorem exists_branch_map {f g : F16curve} (hf : Extends16 f x16) (hg : Extends16 g y16)
    (σ : F16curve ≃ₐ[ℂ] F16curve) :
    ∃ M : GL (Fin 2) ℂ, M • branchPoints ℂ = branchPoints ℂ ∧
      σ f = ratFuncTo hf (RatFunc.mobiusOf (M 0 0) (M 0 1) (M 1 0) (M 1 1)) := by
  obtain ⟨a, b, c, d, hdet, hσ⟩ := exists_mobius hf σ
  obtain ⟨v, hv⟩ := exists_apply_y hf σ hg
  have hy := QuinticIdentity.quintic_identity hf hg
  have hs : f16 (RatFunc.mobiusOf a b c d) = v ^ 2 * f16 (RatFunc.X : RatFunc ℂ) := by
    apply (ratFuncTo hf).toRingHom.injective
    change (ratFuncTo hf) _ = (ratFuncTo hf) _
    have hσf : σ (f16 f) = f16 (σ f) := map_f16 σ.toRingHom _
    have hx : ratFuncTo hf (f16 RatFunc.X) = f16 f :=
      (map_f16 (ratFuncTo hf).toRingHom _).trans (congrArg f16 (ratFuncTo_X hf))
    calc
      ratFuncTo hf (f16 (RatFunc.mobiusOf a b c d)) = f16 (σ f) :=
        (map_f16 (ratFuncTo hf).toRingHom _).trans (congrArg f16 hσ.symm)
      _ = (σ g) ^ 2 := by rw [← hσf, ← hy, map_pow]
      _ = ratFuncTo hf (v ^ 2 * f16 RatFunc.X) := by
        rw [hv, map_mul, map_pow, hx, ← hy]
        ring
  let den : RatFunc ℂ := RatFunc.C c * RatFunc.X + RatFunc.C d
  let G := binaryForm (line a b) (line c d)
  have hm : algebraMap ℂ[X] (RatFunc ℂ) G =
      (den ^ 3 * v) ^ 2 * algebraMap ℂ[X] (RatFunc ℂ) quintic := by
    rw [map_binaryForm]
    simp only [line, quintic, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    change F16 (RatFunc.C a * RatFunc.X + RatFunc.C b) den =
      (den ^ 3 * v) ^ 2 * f16 RatFunc.X
    rw [F16_div _ _ (RatFunc.mobiusOf_den_ne_zero hdet), ← RatFunc.mobiusOf_def, hs]
    ring
  obtain ⟨S, hS⟩ := eq_poly_square_mul_of_eq_square_mul quintic_squarefree hm
  have hfinite : ∀ ρ : ℂ, f16 ρ = 0 → F16 (a * ρ + b) (c * ρ + d) = 0 := by
    intro ρ hρ
    have h := congrArg (evalRingHom ρ) hS
    have hP : evalRingHom ρ quintic = f16 ρ := by simp [quintic, f16]
    change (evalRingHom ρ) (binaryForm (line a b) (line c d)) =
      (evalRingHom ρ) (S ^ 2 * quintic) at h
    rw [map_binaryForm, map_mul, hP, hρ, mul_zero] at h
    simpa [line, binaryForm, F16] using h
  have hinfty : F16 a c = 0 := by
    rw [← coeff_binaryForm a b c d]
    change G.coeff 6 = 0
    by_cases h0 : S = 0
    · rw [hS, h0, zero_pow (by decide : 2 ≠ 0), zero_mul, coeff_zero]
    apply coeff_eq_zero_of_natDegree_lt
    have hd := degree_binaryForm_bound a b c d
    change G.natDegree ≤ 6 at hd
    rw [hS, natDegree_mul (pow_ne_zero _ h0) quintic_squarefree.ne_zero,
      natDegree_pow, quintic_natDegree] at hd ⊢
    omega
  refine ⟨mk2 a b c d hdet, branch_image_of_binaryForm_zero hdet hfinite hinfty, ?_⟩
  simpa only [mk2_00, mk2_01, mk2_10, mk2_11] using hσ

end

end Paper60.OpenAILevel16Work.BranchAction
