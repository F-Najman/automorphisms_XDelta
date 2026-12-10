import Paper60.Exceptional37Work.Lift
import Paper60.Gamma0ThirtySevenExceptional

/-! **Level 37, exceptional curve `X_Δ₃₇(37)`.** The hyperelliptic involution of `X₀(37)` lifts
along the unramified cyclic triple cover to a non-modular automorphism of `X_Δ₃₇(37)`. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Subgroup.CompactifiedQuotient
open Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups

/-! ### The count of modular automorphisms -/

private theorem orderOf_unitEight37' : orderOf unitEight37 = 12 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  intro p hp hpd
  have h' : ∀ q < 13, q.Prime → q ∣ 12 → q = 2 ∨ q = 3 := by decide
  rcases h' p (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hpd)) hp hpd with rfl | rfl <;> decide

open NormalizerLean.IndexComputation in
private theorem delta37_coverage' (u : (ZMod 37)ˣ) :
    u ∈ delta37 ↔ residue u ∈ ({1, 8, 27, 31, 26, 23, 36, 29, 10, 6, 11, 14} : Finset ℕ) := by
  classical
  rw [delta37, (isOfFinOrder_of_finite unitEight37).mem_zpowers_iff_mem_range_orderOf,
    orderOf_unitEight37']
  revert u
  decide +kernel

open NormalizerLean.IndexComputation in
/-- `X_Δ₃₇(37)` has exactly six modular automorphisms. -/
theorem modular_count :
    Nat.card {u : Analytic.Aut (gammaDelta 37 delta37) // Analytic.IsModular u} = 6 := by
  rw [Analytic.card_modularAut_eq_real_normalizer_relIndex _ _ neg_one_mem_delta37,
    gammaDeltaReal_eq_normalizerLean]
  exact (indices_of_checks delta37 {1, 8, 27, 31, 26, 23, 36, 29, 10, 6, 11, 14} 1 3 6
    delta37_coverage'
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2

/-! ### The Fricke involution normalizes `Γ_Δ₃₇` -/

theorem conj_wSL' (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = 37 * c) :
    ∃ γ' : SL(2, ℤ), (γ' 1 0 : ℤ) = 37 * (-γ 0 1) ∧ (γ' 1 1 : ℤ) = γ 0 0 ∧
      Fricke37.wSL * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * Fricke37.wSL⁻¹ =
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ' := by
  have hdet : γ 0 0 * γ 1 1 - 37 * (γ 0 1 * c) = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two, hc] at this
    push_cast at this
    linarith
  obtain ⟨γ', hγ'e⟩ : ∃ γ' : SL(2, ℤ), (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 1 1, -c; -37 * γ 0 1, γ 0 0] :=
    ⟨⟨!![γ 1 1, -c; -37 * γ 0 1, γ 0 0], by
      rw [Matrix.det_fin_two]; simp; linarith⟩, rfl⟩
  refine ⟨γ', by simp [hγ'e], by simp [hγ'e], ?_⟩
  have hs : Real.sqrt 37 ≠ 0 := Fricke37.sqrt37_pos.ne'
  have hss := Fricke37.sqrt37_mul_self
  have hcR : ((γ 1 0 : ℤ) : ℝ) = 37 * c := by exact_mod_cast hc
  have hmap : ∀ g : SL(2, ℤ),
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(g 0 0 : ℝ), g 0 1; g 1 0, g 1 1] := by
    intro g
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hw : ((Fricke37.wSL : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -(Real.sqrt 37)⁻¹; Real.sqrt 37, 0] := rfl
  have hwinv : ((Fricke37.wSL⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, (Real.sqrt 37)⁻¹; -Real.sqrt 37, 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [Fricke37.wSL]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hw, hmap, hwinv,
    hmap, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  have hsq : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [hcR, hγ'e] <;> field_simp <;>
    first | ring1 | (rw [hsq]; done) | (rw [hsq]; ring1) | nlinarith [hss]

theorem wP_conj_mem_H {g : PSL(2, ℝ)} (hg : g ∈ HR) :
    Fricke37.wP * g * Fricke37.wP⁻¹ ∈ HR := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨hγ0, u, hu, he⟩ := mem_gammaDelta_iff.mp hγ
  have h1 : (((γ 1 0 : ℤ) : ZMod 37)) = 0 := CongruenceSubgroup.Gamma0_mem.mp hγ0
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mp h1
  obtain ⟨γ', hγ'1, hγ'11, hγ'⟩ := conj_wSL' γ c (by exact_mod_cast hc)
  have hdetZ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet : ((γ 0 0 : ℤ) : ZMod 37) * ((γ 1 1 : ℤ) : ZMod 37) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod 37) hdetZ
    push_cast at this
    rw [h1] at this
    simpa using this
  refine Subgroup.mem_map.mpr ⟨γ', ?_, ?_⟩
  · refine mem_gammaDelta_iff.mpr ⟨CongruenceSubgroup.Gamma0_mem.mpr ?_, u⁻¹,
      Subgroup.inv_mem _ hu, ?_⟩
    · rw [hγ'1]; push_cast
      rw [show (37 : ZMod 37) = 0 from by decide]; simp
    · rw [hγ'11]
      have h2 : (u : ZMod 37) * ((γ 0 0 : ℤ) : ZMod 37) = 1 := by rw [he, mul_comm]; exact hdet
      calc ((u⁻¹ : (ZMod 37)ˣ) : ZMod 37)
          = ((u⁻¹ : (ZMod 37)ˣ) : ZMod 37) * ((u : ZMod 37) * ((γ 0 0 : ℤ) : ZMod 37)) := by
            rw [h2, mul_one]
        _ = ((γ 0 0 : ℤ) : ZMod 37) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  · rw [sl2zToPSL2R_apply, sl2zToPSL2R_apply, ← hγ']
    unfold Fricke37.wP
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]

theorem wP_mem_normalizer_H :
    Fricke37.wP ∈ Subgroup.normalizer (HR : Set PSL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => wP_conj_mem_H hh, fun hh => ?_⟩
  have hinv : Fricke37.wP⁻¹ = Fricke37.wP := inv_eq_of_mul_eq_one_right Fricke37.wP_mul_self
  have := wP_conj_mem_H hh
  rw [hinv] at this hh
  have e : Fricke37.wP * (Fricke37.wP * h * Fricke37.wP) * Fricke37.wP = h := by
    calc Fricke37.wP * (Fricke37.wP * h * Fricke37.wP) * Fricke37.wP
        = (Fricke37.wP * Fricke37.wP) * h * (Fricke37.wP * Fricke37.wP) := by group
      _ = h := by rw [Fricke37.wP_mul_self]; group
  rwa [e] at this

/-! ### Lifts of the Fricke involution -/

/-- The automorphism of `X_Δ₃₇(37)` attached to `wP * g`, `g ∈ Γ₀(37)`. -/
noncomputable def fricke (g : GR) : Analytic.Aut H :=
  Analytic.normalizerAut (H := H)
    ⟨Fricke37.wP * (g : PSL(2, ℝ)), mul_mem wP_mem_normalizer_H (GR_le_normalizer g.2)⟩

theorem fricke_over (g : GR) (x : CoverCurve) :
    forgetful (fricke g x) = Fricke37.Uw (forgetful x) := by
  have hwG : Fricke37.wP ∈ Subgroup.normalizer (GR : Set PSL(2, ℝ)) :=
    Fricke37.wP_mem_normalizer
  have hgG := GR.le_normalizer g.2
  have hkG : Fricke37.wP * (g : PSL(2, ℝ)) ∈ Subgroup.normalizer (GR : Set PSL(2, ℝ)) :=
    mul_mem hwG hgG
  have hH := Subgroup.conjAct_pointwise_smul_eq_self
    (mul_mem wP_mem_normalizer_H (GR_le_normalizer g.2))
  have hG := Subgroup.conjAct_pointwise_smul_eq_self hkG
  have hGw := Subgroup.conjAct_pointwise_smul_eq_self hwG
  have hGg := Subgroup.conjAct_pointwise_smul_eq_self hgG
  change Subgroup.compactifiedQuotientMap cover_le (Subgroup.compactifiedQuotientConj hH x) = _
  rw [Subgroup.compactifiedQuotientMap_compactifiedQuotientConj hH hG cover_le cover_le]
  have e : Subgroup.compactifiedQuotientConj hG =
      Subgroup.compactifiedQuotientConj hGw ∘ Subgroup.compactifiedQuotientConj hGg :=
    (Subgroup.compactifiedQuotientConj_comp hGg hGw).symm
  rw [e, Function.comp_apply, Subgroup.compactifiedQuotientConj_of_mem g.2 hGg]
  rfl

theorem over_unique {a a' : Analytic.Aut G} {u : Analytic.Aut H}
    (h : ∀ x, forgetful (u x) = a (forgetful x)) (h' : ∀ x, forgetful (u x) = a' (forgetful x)) :
    a = a' := by
  apply Diffeomorph.ext
  intro y
  obtain ⟨x, rfl⟩ := forgetful.surjective y
  rw [← h, ← h']

end Level37

open Level37
open scoped MatrixGroups

/-- **Level 37, the exceptional curve.** `X_Δ₃₇(37)` has a non-modular automorphism: the lift of
the hyperelliptic involution of `X₀(37)` along the unramified cyclic triple cover. -/
theorem exists_nonmodular_delta37 :
    ∃ u : Analytic.Aut (gammaDelta 37 delta37), ¬ Analytic.IsModular u := by
  obtain ⟨ι, u, hι1, ⟨S, hS, hfix⟩, hover⟩ := exists_lift_curve
  refine ⟨u, fun hmod => ?_⟩
  have hU1 : Fricke37.Uw ≠ Diffeomorph.refl _ _ _ := fun h => by
    have := fricke37_fixed_card_le S (fun x hx => by rw [h]; rfl)
    omega
  have hU2 : Fricke37.Uw ≠ ι := fun h => by
    have := fricke37_fixed_card_le S (fun x hx => by rw [h]; exact hfix x hx)
    omega
  let F : Fin 3 ⊕ Fin 3 ⊕ Unit → Analytic.Aut H
    | .inl i => diamond (rep i)
    | .inr (.inl i) => fricke (rep i)
    | .inr (.inr _) => u
  let b : Fin 3 ⊕ Fin 3 ⊕ Unit → Analytic.Aut G
    | .inl _ => Diffeomorph.refl _ _ _
    | .inr (.inl _) => Fricke37.Uw
    | .inr (.inr _) => ι
  have hb : ∀ s x, forgetful (F s x) = b s (forgetful x) := by
    rintro (i | i | ⟨⟩) x
    · exact diamond_over' _ x
    · exact fricke_over _ x
    · exact hover x
  have hFb : ∀ s t, F s = F t → b s = b t := fun s t h =>
    over_unique (hb s) (fun x => by rw [h]; exact hb t x)
  have hmodF : ∀ s, Analytic.IsModular (F s) := by
    rintro (i | i | ⟨⟩)
    · exact Analytic.normalizerAut_isModular _
    · exact Analytic.normalizerAut_isModular _
    · exact hmod
  have hcoset : ∀ {i j : Fin 3}, (QuotientGroup.mk (rep i) : GR ⧸ HR.subgroupOf GR) =
      QuotientGroup.mk (rep j) → i = j := fun {i j} h => by
    apply quotientEquiv.symm.injective
    rw [← rep_mk i, ← rep_mk j]
    exact h
  have hinj : Function.Injective F := by
    rintro (i | i | ⟨⟩) (j | j | ⟨⟩) h
    · exact congrArg Sum.inl (hcoset (diamond_eq_iff.mp h))
    · exact absurd (hFb (.inl i) (.inr (.inl j)) h) (fun h' => hU1 h'.symm)
    · exact absurd (hFb (.inl i) (.inr (.inr ())) h) (fun h' => hι1 h'.symm)
    · exact absurd (hFb (.inr (.inl i)) (.inl j) h) (fun h' => hU1 h')
    · refine congrArg (fun k => Sum.inr (Sum.inl k)) (hcoset ?_)
      have h0 := (Analytic.normalizerAut_eq_iff H).mp h
      rw [QuotientGroup.eq] at h0 ⊢
      have h2 : (Fricke37.wP * (rep i : PSL(2, ℝ)))⁻¹ * (Fricke37.wP * (rep j : PSL(2, ℝ))) ∈ HR :=
        h0
      have e : (Fricke37.wP * (rep i : PSL(2, ℝ)))⁻¹ * (Fricke37.wP * (rep j : PSL(2, ℝ))) =
          (rep i : PSL(2, ℝ))⁻¹ * (rep j : PSL(2, ℝ)) := by group
      rw [e] at h2
      exact h2
    · exact absurd (hFb (.inr (.inl i)) (.inr (.inr ())) h) (fun h' => hU2 h')
    · exact absurd (hFb (.inr (.inr ())) (.inl j) h) (fun h' => hι1 h')
    · exact absurd (hFb (.inr (.inr ())) (.inr (.inl j)) h) (fun h' => hU2 h'.symm)
    · rfl
  have hcount := modular_count
  haveI : Finite {u : Analytic.Aut (gammaDelta 37 delta37) // Analytic.IsModular u} :=
    Nat.finite_of_card_ne_zero (by rw [hcount]; norm_num)
  have hle := Nat.card_le_card_of_injective
    (fun s : Fin 3 ⊕ Fin 3 ⊕ Unit => (⟨F s, hmodF s⟩ :
      {u : Analytic.Aut (gammaDelta 37 delta37) // Analytic.IsModular u}))
    (fun s t h => hinj (congrArg Subtype.val h))
  rw [hcount] at hle
  simp at hle

#print axioms Level37.modular_count
#print axioms Level37.wP_mem_normalizer_H
#print axioms Level37.fricke_over
#print axioms exists_nonmodular_delta37

end Paper60
