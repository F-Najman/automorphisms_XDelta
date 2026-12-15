import Paper60.Row45.Rank
import Paper60.Row45.Poles
import Paper60.Row45.Convert
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # The full analytic automorphism group at level 45, Table 1, row 20

The five weight-two sections `x, y, z, u, v` give the coordinates `x/u, y/u, z/u, 1, v/u` on the
genus-five curve. Their three quadrics are all quadratic relations, so every automorphism
transports the net. After the change to `(Z₀, Z₁, Z₂, u, v)` the discriminant action has at most
six projective classes and the kernel at most eight. The coordinates generate the function field,
so the action is faithful, and there are at most 48 automorphisms. The 48 modular automorphisms
realize the bound.
-/

namespace Paper60.Row45
open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open Row30 (quad)
open scoped UpperHalfPlane
noncomputable section

abbrev L45 := MeromorphicFunction Y

/-- The five coordinates `x/u, y/u, z/u, 1, v/u` on the curve. -/
def r (i : Fin 5) : L45 := ratio (section45 i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 5) (τ : ℍ) :
    r i (pt τ) = ((etaForm i τ / denom τ : ℂ) : OnePoint ℂ) := by
  exact ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G45 k) (hm : LinearIndependent ℂ m)
    (x : ι → L45) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
    (hx : ∀ i τ, x i (pt τ) = ((m i τ / d τ : ℂ) : OnePoint ℂ)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hm ⊢
  intro c hc
  apply hm c
  ext τ
  let ev : ModularForm G45 k →ₗ[ℂ] ℂ :=
    { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change ev _ = ev 0
  rw [map_sum, map_zero]
  simp only [map_smul, smul_eq_mul]
  have he (i : ι) (_ : i ∈ Finset.univ) :
      (c i • x i) (pt τ) = ((c i * (ev (m i) / d τ) : ℂ) : OnePoint ℂ) := by
    rw [Algebra.smul_def]
    exact mul_apply_of_eq_coe (congrFun (coe_algebraMap (c i)) _) (hx i τ)
  have e := sum_apply_of_eq_coe he
  rw [hc] at e
  simpa [← mul_div_assoc, ← Finset.sum_div, hd, div_eq_zero_iff] using e.symm

theorem r_independent : LinearIndependent ℂ r :=
  lift_independence _ etaForm_independent r denom denom_ne_zero r_apply

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 12 => r (pairs a).1 * r (pairs a).2) := by
  apply lift_independence _ etaForm_products_independent
    _ (fun τ => denom τ * denom τ)
    (fun τ => mul_ne_zero (denom_ne_zero τ) (denom_ne_zero τ))
  intro a τ
  have he := mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)
  rw [div_mul_div_comm] at he
  exact he

theorem r_normalized : r 3 = 1 := by
  rw [r, section45_three]
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L45).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

private theorem at_point {x : Fin 5 → L45} {v : Fin 5 → ℂ} {p : Y}
    (hv : ∀ i, x i p = (v i : OnePoint ℂ)) (E : M5) :
    (quad E x) p = ((quad E v : ℂ) : OnePoint ℂ) := by
  unfold quad
  refine sum_apply_of_eq_coe fun i _ => sum_apply_of_eq_coe fun j _ => ?_
  rw [Algebra.smul_def]
  exact mul_apply_of_eq_coe (congrFun (coe_algebraMap (E i j)) _)
    (mul_apply_of_eq_coe (hv i) (hv j))

theorem r_net (t : V3) : quad (qnet t) r = 0 := by
  apply MeromorphicFunction.ext
  apply congrFun ((quad (qnet t) r).continuous.ext_on dense_range_ofQuotient (0 : L45).continuous _)
  rintro _ ⟨p,rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  let v (i : Fin 5) := etaForm i τ / denom τ
  have hv : quadrics v := by
    simp only [v, div_eq_mul_inv]
    obtain ⟨h₁,h₂,h₃⟩ := etaForm_quadrics τ
    exact ⟨by linear_combination (denom τ)⁻¹ ^ 2 * h₁,
           by linear_combination (denom τ)⁻¹ ^ 2 * h₂,
           by linear_combination (denom τ)⁻¹ ^ 2 * h₃⟩
  change (quad (qnet t) r) (pt τ) = (0 : L45) (pt τ)
  rw [at_point (v := v) (fun i => r_apply i τ), quad_net _ hv]
  simp

set_option maxHeartbeats 1200000 in
theorem r_quadrics : quadrics r := by
  have : CharZero L45 := charZero_of_injective_algebraMap (algebraMap ℂ L45).injective
  have h₁ := r_net ![1,0,0]
  have h₂ := r_net ![0,1,0]
  have h₃ := r_net ![0,0,1]
  simp [quad, qnet, H₁, H₂, H₃, Fin.sum_univ_succ, Algebra.smul_def, map_ofNat] at h₁ h₂ h₃
  exact ⟨by linear_combination h₁, by linear_combination h₂ / 2, by linear_combination h₃⟩


local instance : CompactSpace Y :=
  (gammaDelta 45 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local notation "L" => MeromorphicFunction Y

/-- No proper intermediate field contains the five coordinates. -/
theorem eq_top_of_products (x : Fin 5 → L) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (E : IntermediateField ℂ L) (hE : ∀ i, x i ∈ E) : E = ⊤ := by
  apply intermediateField_eq_top_of_independent_sections MeromorphicFunction.isFunctionField
    _ hli (by simp) (add_nonneg poles_nonneg poles_nonneg)
    (fun j => mul_mem_riemannRochSpace_add (hm (pairs j).1) (hm (pairs j).2))
  · norm_num [Divisor.degree_add, poles_degree]
  · exact fun j => E.mul_mem (hE _) (hE _)

/-- Two automorphisms inducing the same projective action agree on the
meromorphic function field. -/
theorem faithful (x : Fin 5 → L) (hm : ∀ i, x i ∈ riemannRochSpace poles)
    (h1 : x 3 = 1)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (A : (L ≃ₐ[ℂ] L) → M5) (k : (L ≃ₐ[ℂ] L) → L)
    (hk : ∀ σ, k σ ≠ 0) (hact : ∀ σ i, (∑ j, A σ i j • x j) = k σ * σ (x i))
    (σ τ : L ≃ₐ[ℂ] L) (u : ℂ) (hu : u ≠ 0) (hau : A σ = u • A τ) : σ = τ := by
  let c := algebraMap ℂ L u * k τ
  have hc : c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hu) (hk τ)
  have he (i : Fin 5) : k σ * σ (x i) = c * τ (x i) := by
    rw [← hact, hau]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hact]
    rw [Algebra.smul_def, ← mul_assoc]
  have hs : k σ = c := by simpa only [h1, map_one, mul_one] using he 3
  let E : IntermediateField ℂ L :=
    (AlgHom.equalizer (σ : L →ₐ[ℂ] L) (τ : L →ₐ[ℂ] L)).toIntermediateField fun t ht => by
      simp only [AlgHom.mem_equalizer, map_inv₀] at ht ⊢
      rw [ht]
  have ht : E = ⊤ := eq_top_of_products x hm hli E fun i => by
    change σ (x i) = τ (x i)
    exact mul_left_cancel₀ hc (by rw [← hs, he i, hs])
  apply AlgEquiv.ext
  intro t
  change t ∈ E
  rw [ht]
  exact IntermediateField.mem_top


open NearHurwitzWork.L45 (k45_genus K45)

theorem r_mem (i : Fin 5) : r i ∈ riemannRochSpace poles := ratio_mem (section45 i)

/-- The five functions generate the meromorphic function field. -/
theorem r_generate : IntermediateField.adjoin ℂ (Set.range r) = ⊤ :=
  eq_top_of_products r r_mem products_r_independent _
    (fun i => IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)

/-- **The upper bound on the function-field automorphism group of the level-45 curve.** -/
theorem field_bound : Nat.card (K45 ≃ₐ[ℂ] K45) ≤ 48 := by
  choose A k ha hk hact using Row30.canonical_action MeromorphicFunction.isFunctionField
    k45_genus poles poles_degree r r_mem r_independent
  apply card_le_forty_eight discLabel discLabel_eq (fun σ => Pt * A σ * Pq)
    (fun σ => by rw [det_conj]; exact ha σ)
  · intro σ τ u hu h
    exact faithful r r_mem r_normalized products_r_independent A k hk hact σ τ u hu
      (conj_injective h)
  · intro σ
    obtain ⟨B, hB, hBt⟩ := net_transport r r_net
      (quad_complete r r_quadrics products_r_independent) σ (A σ) (ha σ) (k σ) (hact σ)
    exact ⟨Mq * B * Mt, by rw [det_conj3]; exact hB, znet_of_qnet hBt⟩

end
end Paper60.Row45

namespace Paper60
open Paper60.Analytic

/-- **Table 1, zero-based row 20.** The intermediate level-45 curve of genus five has exactly
forty-eight analytic automorphisms, all modular. -/
theorem table1_row20_genus_full_aut :
    let r := NormalizerLean.Table1.entries (20 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 48 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  Row45.row20_of_field_bound Row45.field_bound

end Paper60
