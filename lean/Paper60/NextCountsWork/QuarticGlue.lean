import Paper60.NextCountsWork.TC.PlaneProjective
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Smooth plane quartics inside a function field of small genus

Generic glue for Table 1 rows 1 and 2 (the two genus-three curves `X_Δ(24)` that are smooth
plane quartics). If `F/ℂ` is a function field of genus `< 5` containing a transcendental `x` and
an element `y` with `G(x, y, 1) = 0` for a smooth plane quartic `G`, then `ℂ(x, y) = F`.

Proof: `L = ℂ(x, y)` has genus three (Tau Ceti's plane-curve genus formula, compiled here from
the copies in `TC/`), and Riemann–Hurwitz for `F/L` gives `2g(F) - 2 ≥ 4 [F : L]`, so
`[F : L] = 1`.
-/

open scoped IntermediateField

open MvPolynomial TauCeti IntermediateField

namespace Paper60.QuarticGlue

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- **A smooth plane quartic generates every function field of genus `< 5` containing it.** -/
theorem adjoin_eq_top_of_smoothQuartic (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) (hg : genus ℂ F < 5)
    {G : MvPolynomial (Fin 3) ℂ} (hG : G.IsHomogeneous 4)
    (hsm : ∀ b : Fin 3 → ℂ, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental ℂ x) (h : aeval ![x, y, 1] G = 0) :
    ℂ⟮x, y⟯ = ⊤ := by
  set L : IntermediateField ℂ F := ℂ⟮x, y⟯ with hL
  have hxL : x ∈ L := subset_adjoin ℂ _ (by simp)
  have hyL : y ∈ L := subset_adjoin ℂ _ (by simp)
  let x' : L := ⟨x, hxL⟩
  let y' : L := ⟨y, hyL⟩
  have hx' : Transcendental ℂ x' := fun h => hx (h.algHom L.val)
  have hgen' : ℂ⟮x', y'⟯ = ⊤ := by
    rw [eq_top_iff]
    intro t _
    have hmap : (ℂ⟮x', y'⟯).map L.val = L := by
      rw [IntermediateField.adjoin_map]
      show _ = ℂ⟮x, y⟯
      congr 1
      simp [Set.image_insert_eq, x', y']
    have ht : (t : F) ∈ (ℂ⟮x', y'⟯).map L.val := by rw [hmap]; exact t.2
    rw [IntermediateField.mem_map] at ht
    obtain ⟨s, hs, hst⟩ := ht
    have : s = t := Subtype.ext hst
    rwa [← this]
  have h' : aeval ![x', y', (1 : L)] G = 0 := by
    apply Subtype.ext
    show L.val (aeval ![x', y', (1 : L)] G) = L.val 0
    have hv : (fun i => L.val (![x', y', (1 : L)] i)) = ![x, y, 1] := by
      ext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, hv, h, map_zero]
  have hgL : genus ℂ L = 3 := by
    rw [genus_eq_of_isHomogeneous (K := ℂ) hG hsm hx' hgen' h']
  have hexL : IsIntegrallyClosedIn ℂ L :=
    isIntegrallyClosedIn_of_isHomogeneous (K := ℂ) hG hsm hx' hgen' h'
  have hirr := irreducible_map_dehomogenize_two (K := ℂ) hG hsm h'
  have hFL : IsFunctionField ℂ L := isFunctionField_of_aeval_eq_zero hirr.of_map.ne_zero hx'
    hgen' (by rwa [aeval_dehomogenize, insertNth_two])
  have hfinx : FiniteDimensional ℂ⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hle : ℂ⟮x⟯ ≤ L := by
    rw [hL, adjoin_le_iff]
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    rw [ht]; exact hxL
  let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower ℂ⟮x⟯ L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℂ⟮x⟯ L F
  have hh := hurwitz_genus_formula (k := ℂ) (k' := ℂ) (F := L) (F' := F) hFL hF hexL hex
  rw [hgL, Module.finrank_self] at hh
  have hd := Divisor.degree_different_nonneg ℂ F hFL
  have hpos : 0 < Module.finrank L F := Module.finrank_pos
  have hg' : (genus ℂ F : ℤ) < 5 := by exact_mod_cast hg
  have h1 : Module.finrank L F = 1 := by
    push_cast at hh
    have hpos' : (1 : ℤ) ≤ (Module.finrank L F : ℤ) := by exact_mod_cast hpos
    have : (Module.finrank L F : ℤ) ≤ 1 := by nlinarith
    omega
  exact IntermediateField.eq_of_le_of_finrank_eq' (le_top : L ≤ ⊤) (by rw [h1]; simp)

section Lin

variable {G : MvPolynomial (Fin 3) ℂ}

/-- `x, y, 1` are linearly independent over `ℂ` on a smooth plane quartic. -/
theorem eq_zero_of_smoothQuartic (hG : G.IsHomogeneous 4)
    (hsm : ∀ b : Fin 3 → ℂ, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental ℂ x) (h : aeval ![x, y, 1] G = 0) {a b c : ℂ}
    (habc : algebraMap ℂ F a * x + algebraMap ℂ F b * y + algebraMap ℂ F c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hli := linearIndepOn_pow_mul_pow_of_isHomogeneous (K := ℂ) hG hsm hx h
  set s : Set (ℕ × ℕ) := {p | p.1 + p.2 < 4} with hs
  let e : Fin 3 → s := ![⟨(1, 0), by simp [s]⟩, ⟨(0, 1), by simp [s]⟩, ⟨(0, 0), by simp [s]⟩]
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e, Subtype.ext_iff]
  have hli' := (show LinearIndependent ℂ (fun p : s => x ^ p.1.1 * y ^ p.1.2) from hli).comp e he
  have h0 := Fintype.linearIndependent_iff.mp hli' ![a, b, c] (by
    simpa [Fin.sum_univ_three, e, Algebra.smul_def] using habc)
  exact ⟨h0 0, h0 1, h0 2⟩

/-- Elements of `span {x^i y^j : i + j + 3 ≤ 4}` are `ℂ`-linear combinations of `x, y, 1`. -/
theorem exists_eq_of_mem_span {x y v : F}
    (hv : v ∈ Submodule.span ℂ
      ((fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' {p | p.1 + p.2 + 3 ≤ 4})) :
    ∃ a b c : ℂ, v = algebraMap ℂ F a * x + algebraMap ℂ F b * y + algebraMap ℂ F c := by
  have hs : (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' {p | p.1 + p.2 + 3 ≤ 4} = {x, y, 1} := by
    have : {p : ℕ × ℕ | p.1 + p.2 + 3 ≤ 4} = {(1, 0), (0, 1), (0, 0)} := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro hab; omega
      · intro hab; omega
    rw [this, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    simp
  rw [hs] at hv
  obtain ⟨a, w, hw, rfl⟩ := Submodule.mem_span_insert.mp hv
  obtain ⟨b, w', hw', rfl⟩ := Submodule.mem_span_insert.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw'
  refine ⟨a, b, c, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  ring

/-- **Automorphisms of a smooth plane quartic function field are linear.** Both `(x, y)` and
`(σ x, σ y)` cut out canonical line sections, whose Riemann–Roch spaces are `span{x, y, 1}` and
`span{σx, σy, 1}`; the two divisors differ by a principal divisor `div z`, and multiplication by
`z` carries one space into the other. -/
theorem exists_linear_of_smoothQuartic (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) (hG : G.IsHomogeneous 4)
    (hsm : ∀ b : Fin 3 → ℂ, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hx : Transcendental ℂ x) (hy0 : y ≠ 0) (hgen : ℂ⟮x, y⟯ = ⊤)
    (h : aeval ![x, y, 1] G = 0) (σ : F ≃ₐ[ℂ] F) :
    ∃ w : F, w ≠ 0 ∧ ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B.det ≠ 0 ∧
      ![σ x, σ y, 1] = w • (B.map (algebraMap ℂ F)).mulVec ![x, y, 1] := by
  set ι := algebraMap ℂ F with hι
  have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0]; exact isAlgebraic_zero)
  have hσx : Transcendental ℂ (σ x) := fun ha => hx (by simpa using ha.algHom σ.symm.toAlgHom)
  have hσx0 : σ x ≠ 0 := (map_ne_zero σ).mpr hx0
  have hσy0 : σ y ≠ 0 := (map_ne_zero σ).mpr hy0
  have hσgen : ℂ⟮σ x, σ y⟯ = ⊤ := by
    have hm : (ℂ⟮x, y⟯).map (σ : F →ₐ[ℂ] F) = ℂ⟮σ x, σ y⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_pair]; rfl
    rw [← hm, hgen, eq_top_iff]
    intro t _
    rw [IntermediateField.mem_map]
    exact ⟨σ.symm t, IntermediateField.mem_top, by simp⟩
  have hσh : aeval ![σ x, σ y, 1] G = 0 := by
    have := congrArg σ.toAlgHom h
    rw [MvPolynomial.comp_aeval_apply, map_zero] at this
    have hv : (fun i => σ.toAlgHom (![x, y, (1 : F)] i)) = ![σ x, σ y, 1] := by
      ext i; fin_cases i <;> simp
    rwa [hv] at this
  set ux := Units.mk0 x hx0
  set uy := Units.mk0 y hy0
  set vx := Units.mk0 (σ x) hσx0
  set vy := Units.mk0 (σ y) hσy0
  have hcl := divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous (K := ℂ)
    hF hex hG hsm (x := ux) (y := uy) hx hgen h
  have hcl' := divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous (K := ℂ)
    hF hex hG hsm (x := vx) (y := vy) hσx hσgen hσh
  have hRR := riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous (K := ℂ)
    hF hG hsm (x := ux) (y := uy) hx hgen h
  have hRR' := riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous (K := ℂ)
    hF hG hsm (x := vx) (y := vy) hσx hσgen hσh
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
  have hmx : σ x ∈ riemannRochSpace D' := by
    rw [hRR']; exact Submodule.subset_span ⟨(1, 0), by simp, by simp [vx]⟩
  have hmy : σ y ∈ riemannRochSpace D' := by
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
  have hvec : (z : F) • ![σ x, σ y, 1] = (B.map ι).mulVec ![x, y, 1] := by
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
    have hrel : ι (v 0) * σ x + ι (v 1) * σ y + ι (v 2) = 0 := by
      have : (z : F) * (ι (v 0) * σ x + ι (v 1) * σ y + ι (v 2)) = 0 := by
        linear_combination ι (v 0) * h1 + ι (v 1) * h2 + ι (v 2) * h3 + x * E0 + y * E1 + E2
      exact (mul_eq_zero.mp this).resolve_left hz0
    have hrel' : ι (v 0) * x + ι (v 1) * y + ι (v 2) = 0 := by
      have := congrArg σ.symm hrel
      simpa [hι] using this
    obtain ⟨e0, e1, e2⟩ := eq_zero_of_smoothQuartic hG hsm hx h hrel'
    exact hv0 (by ext i; fin_cases i <;> assumption)
  · rw [← hvec, smul_smul, inv_mul_cancel₀ hz0, one_smul]

end Lin

end Paper60.QuarticGlue

#print axioms Paper60.QuarticGlue.adjoin_eq_top_of_smoothQuartic
#print axioms Paper60.QuarticGlue.eq_zero_of_smoothQuartic
#print axioms Paper60.QuarticGlue.exists_linear_of_smoothQuartic
