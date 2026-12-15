import Paper60.FullLevel.Principal
import Paper60.NormalizerOrder
import NormalizerDelta.GammaConj
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-! Transport under the diagonal map in the remark on X₁(M,N/M).
The normalizer library proves the SL₂ conjugations. We descend these
conjugations to compact Riemann surfaces and their automorphism groups. -/

namespace Paper60.FullLevel

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open scoped MatrixGroups OnePoint Manifold ContDiff UpperHalfPlane Pointwise

noncomputable section

variable {H J : Subgroup SL(2, ℤ)}

abbrev Iso (H J : Subgroup SL(2, ℤ)) :=
  Analytic.Curve H ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Analytic.Curve J

/-- Biholomorphic compact modular curves have the same genus. -/
theorem genus_congr [H.FiniteIndex] [J.FiniteIndex] (e : Iso H J) :
    Analytic.genus H = Analytic.genus J := by
  let : CompactSpace (Analytic.Curve H) :=
    H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let : FiniteCWType (Analytic.Curve H) :=
    H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
  let : CompactSpace (Analytic.Curve J) :=
    J.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let : FiniteCWType (Analytic.Curve J) :=
    J.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
  let f := MeromorphicComparison.comapEquiv e
  have hh : genus ℂ (MeromorphicFunction (Analytic.Curve H)) = Analytic.genus H :=
    MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
      (analyticGenus_eq_genus (X := Analytic.Curve H))
  have hj : genus ℂ (MeromorphicFunction (Analytic.Curve J)) = Analytic.genus J :=
    MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
      (analyticGenus_eq_genus (X := Analytic.Curve J))
  rw [← hh, ← hj]
  exact genus_eq_of_ringEquiv (RingEquiv.refl ℂ) f.toRingEquiv f.commutes

/-- Transport the full automorphism group by a biholomorphism. -/
def autCongr (e : Iso H J) : Analytic.Aut H ≃* Analytic.Aut J where
  toFun a := (e.symm.trans a).trans e
  invFun b := (e.trans b).trans e.symm
  left_inv a := by
    ext x
    change e.symm (e (a (e.symm (e x)))) = a x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv b := by
    ext x
    change e (e.symm (b (e (e.symm x)))) = b x
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' a b := by
    ext x
    change e (a (b (e.symm x))) = e (a (e.symm (e (b (e.symm x)))))
    rw [e.symm_apply_apply]

variable {g : PSL(2, ℝ)}

/-- A change of uniformization by a projective real matrix preserves modularity. -/
theorem isModular_transport
    (hg : ConjAct.toConjAct g • Analytic.projectiveGroup H = Analytic.projectiveGroup J)
    {a : Analytic.Aut H} (ha : Analytic.IsModular a) :
    Analytic.IsModular (H := J) (autCongr (H := H) (J := J) (conjBiholomorph hg) a) := by
  obtain ⟨u, rfl⟩ := ha
  have hi : ConjAct.toConjAct g⁻¹ • Analytic.projectiveGroup J = Analytic.projectiveGroup H :=
    by rw [← hg, map_inv, inv_smul_smul]
  have hu := Subgroup.conjAct_pointwise_smul_eq_self u.property
  have h : ConjAct.toConjAct (g * (u.val * g⁻¹)) • Analytic.projectiveGroup J =
      Analytic.projectiveGroup J := by
    rw [map_mul, mul_smul, map_mul, mul_smul, hi, hu, hg]
  have hmem : g * (u.val * g⁻¹) ∈ Subgroup.normalizer
      (Analytic.projectiveGroup J : Set PSL(2, ℝ)) :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mpr h
  refine ⟨⟨_, hmem⟩, ?_⟩
  change _ = ((conjBiholomorph hg).symm.trans (conjBiholomorph hu)).trans (conjBiholomorph hg)
  rw [conjBiholomorph_symm, conjBiholomorph_trans, conjBiholomorph_trans]
  rfl

abbrev project : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem project_conjugate {d : SL(2, ℝ)}
    (hd : (NormalizerLean.toR H).map (MulAut.conj d).toMonoidHom =
      NormalizerLean.toR J ⊔ Subgroup.zpowers (-1)) :
    ConjAct.toConjAct (project d) • Analytic.projectiveGroup H = Analytic.projectiveGroup J := by
  have hπ (K : Subgroup SL(2, ℤ)) :
      (NormalizerLean.toR K).map project = Analytic.projectiveGroup K := by
    rw [NormalizerLean.toR, Subgroup.map_map]
    rfl
  have hneg : project (-1) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl))
  have hc : (MulAut.conj (project d)).toMonoidHom.comp project =
      project.comp (MulAut.conj d).toMonoidHom := by
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
  change (Analytic.projectiveGroup H).map (MulAut.conj (project d)).toMonoidHom = _
  rw [← hπ H, Subgroup.map_map, hc, ← Subgroup.map_map, hd, Subgroup.map_sup,
    MonoidHom.map_zpowers, hneg, Subgroup.zpowers_one_eq_bot, sup_bot_eq, hπ]

abbrev squareDelta (M : ℕ) := NormalizerLean.deltaPm (M ^ 2) M (dvd_pow_self M two_ne_zero)

abbrev squareGroup (M : ℕ) := gammaDelta (M ^ 2) (squareDelta M)

theorem square_conjugate (M : ℕ) [NeZero M] :
    ConjAct.toConjAct (project (NormalizerLean.Dm M)) • Analytic.projectiveGroup (squareGroup M) =
      Analytic.projectiveGroup (Gamma M) := by
  apply project_conjugate
  rw [squareGroup, gammaDelta_eq_normalizerLean]
  exact NormalizerLean.conj_GammaDelta_sq' M (NeZero.pos _)

/-- The compact analytic isomorphism X_Δ(M²) ≃ X(M). -/
def squareIso (M : ℕ) [NeZero M] : Iso (squareGroup M) (Gamma M) :=
  conjBiholomorph (square_conjugate M)

/-- The general compact analytic isomorphism X_Δ(N) ≃ X₁(M,N/M). -/
def mixedIso {N M : ℕ} [NeZero N] (hM : 0 < M) (hMN : M ^ 2 ∣ N) :
    Iso (gammaDelta N (NormalizerLean.deltaPm N (N / M)
       (Nat.div_dvd_of_dvd ((dvd_pow_self M two_ne_zero).trans hMN))))
      (Gamma M ⊓ Gamma1 (N / M)) := by
  apply conjBiholomorph (g := project (NormalizerLean.Dm M))
  apply project_conjugate
  rw [gammaDelta_eq_normalizerLean]
  exact NormalizerLean.conj_GammaDelta_X1MN' hM hMN

variable (M : ℕ) [NeZero M]

theorem square_genus : Analytic.genus (squareGroup M) = Analytic.genus (Gamma M) :=
  genus_congr (squareIso M)

theorem square_genus_ge_two (hM : 7 ≤ M) : 2 ≤ Analytic.genus (squareGroup M) :=
  (square_genus M).symm ▸ genus_ge_two M hM

def squareAutEquiv (hM : 7 ≤ M) : Analytic.Aut (squareGroup M) ≃* SignedQuotient M :=
  (autCongr (squareIso M)).trans (autEquiv M hM)

theorem square_all_modular (hM : 7 ≤ M) (u : Analytic.Aut (squareGroup M)) :
    Analytic.IsModular u := by
  have ha := all_modular M hM (autCongr (squareIso M) u)
  have hi : ConjAct.toConjAct (project (NormalizerLean.Dm M))⁻¹ •
      Analytic.projectiveGroup (Gamma M) = Analytic.projectiveGroup (squareGroup M) :=
    by rw [← square_conjugate M, map_inv, inv_smul_smul]
  have h := isModular_transport hi ha
  have he : conjBiholomorph hi = (squareIso M).symm :=
    (conjBiholomorph_symm (square_conjugate M)).symm
  rw [he] at h
  exact (autCongr (squareIso M)).symm_apply_apply u ▸ h

theorem square_twice_card_aut (hM : 7 ≤ M) :
    2 * Nat.card (Analytic.Aut (squareGroup M)) = Nat.card SL(2, ZMod M) := by
  rw [Nat.card_congr (autCongr (squareIso M)).toEquiv]
  exact twice_card_aut M hM

theorem nStar_eq_one : NormalizerLean.nStar (M ^ 2) (squareDelta M) = 1 := by
  rw [NormalizerLean.nStar, squareDelta, NormalizerLean.hStar_deltaPm_sq,
    Nat.div_self (pow_pos (NeZero.pos M) 2)]

theorem wStar_eq_one : NormalizerLean.wStar (M ^ 2) (squareDelta M) = 1 := by
  let S := {Q : ℕ // Q ∣ 1 ∧ Nat.Coprime Q (1 / Q) ∧
    NormalizerLean.IsIotaStable (M ^ 2) (squareDelta M) Q}
  let pt : S := ⟨1, dvd_rfl, Nat.coprime_one_left _, NormalizerLean.isIotaStable_one _ _⟩
  let : Unique S :=
    { default := pt
      uniq := fun q => Subtype.ext (Nat.eq_one_of_dvd_one q.property.1) }
  rw [NormalizerLean.wStar, nStar_eq_one]
  exact Nat.card_unique (α := S)

/-- The equality with i_Δ ψ(M²) from the full-level remark, without
assuming the general automorphism classification. -/
theorem square_card_formula (hM : 7 ≤ M) :
    (Nat.card (Analytic.Aut (squareGroup M)) : ℚ) =
      (squareDelta M).index * NormalizerLean.psi (M ^ 2) := by
  have hm : (-1 : (ZMod (M^2))ˣ) ∈ squareDelta M :=
    NormalizerLean.mem_deltaPm.mpr (Or.inr (by simp))
  have h := Analytic.card_modularAut_formula _ _ hm
  rw [nStar_eq_one, wStar_eq_one, NormalizerLean.psi_one] at h
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv (square_all_modular M hM))]
  simpa only [Nat.cast_one, div_one, mul_one] using h

end
end Paper60.FullLevel
