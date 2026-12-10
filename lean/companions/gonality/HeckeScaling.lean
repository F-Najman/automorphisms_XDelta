import HeckeIndex
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import NormalizerDelta.MDelta

/-! The two integral subgroups for the diagonal Hecke correspondence. -/

namespace Paper60.Hecke

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup NormalizerLean
open scoped MatrixGroups Pointwise

noncomputable section

/-- The projective matrix represented by `diag(p, 1)`. -/
def diagonalScale (p : ℕ) : PSL(2, ℝ) := (Dm p : SL(2, ℝ))

/-- The subgroup with upper right entry divisible by `p`. -/
def upperCongruence (p : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {x | (p : ℤ) ∣ x 0 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change (p : ℤ) ∣ ((x : Matrix (Fin 2) (Fin 2) ℤ) * y) 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _)
  inv_mem' := by
    intro x hx
    change (p : ℤ) ∣ (x⁻¹) 0 1
    have h : (x⁻¹) 0 1 = -x 0 1 := by
      rw [show ((x⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        (x : Matrix (Fin 2) (Fin 2) ℤ).adjugate from Matrix.SpecialLinearGroup.coe_inv x,
        Matrix.adjugate_fin_two]
      rfl
    rwa [h, dvd_neg]

/-- The target subgroup for the second degeneracy map. -/
def targetGroup (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ) : Subgroup SL(2, ℤ) :=
  gammaDelta N Δ ⊓ upperCongruence p

theorem mem_targetGroup_iff {N p : ℕ} {Δ : Subgroup (ZMod N)ˣ} {x : SL(2, ℤ)} :
    x ∈ targetGroup N p Δ ↔ x ∈ gammaDelta N Δ ∧ (p : ℤ) ∣ x 0 1 :=
  Iff.rfl

theorem targetGroup_le (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    targetGroup N p Δ ≤ gammaDelta N Δ :=
  inf_le_left

private theorem scale_toR (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (hp : 0 < p) (hcop : p.Coprime N) :
    (toR (gammaDelta N Δ ⊓ Gamma0 p)).map (MulAut.conj (Dm p)).toMonoidHom =
      toR (targetGroup N p Δ) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hg (x : SL(2, ℤ)) : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using x.property
  have hcp : IsCoprime (N : ℤ) (p : ℤ) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr hcop.symm
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨x, ⟨hx, hxp⟩, rfl⟩ := mem_toR.mp hX
    obtain ⟨k, hk⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hxp
    obtain ⟨hc, u, hu, hd⟩ := mem_gammaDelta_iff.mp hx
    have hNk : (N : ℤ) ∣ k := by
      apply hcp.dvd_of_dvd_mul_left
      rw [← hk]
      exact CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hc
    have hdet : x 0 0 * x 1 1 - ((p : ℤ) * x 0 1) * k = 1 := by
      have hh := hg x
      rw [hk] at hh
      linear_combination hh
    let y := mkSL (x 0 0) ((p : ℤ) * x 0 1) k (x 1 1) hdet
    have hconj : MulAut.conj (Dm p) (ofZ x) = ofZ y := by
      apply Subtype.ext
      change ((MulAut.conj (Dm p) (ofZ x) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
      rw [coe_conj_Dm hp (coe_ofZ x), coe_ofZ_mkSL, hk]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      field_simp
    change MulAut.conj (Dm p) (ofZ x) ∈ _
    rw [hconj]
    apply ofZ_mem_toR
    exact mem_targetGroup_iff.mpr ⟨mem_gammaDelta_iff.mpr
      ⟨CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr hNk, u, hu, hd⟩, dvd_mul_right _ _⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hy, j, hj⟩ := mem_targetGroup_iff.mp hy
    obtain ⟨hc, u, hu, hd⟩ := mem_gammaDelta_iff.mp hy
    have hdet : y 0 0 * y 1 1 - j * ((p : ℤ) * y 1 0) = 1 := by
      have hh := hg y
      rw [hj] at hh
      linear_combination hh
    let x := mkSL (y 0 0) j ((p : ℤ) * y 1 0) (y 1 1) hdet
    refine ⟨ofZ x, ofZ_mem_toR ⟨mem_gammaDelta_iff.mpr
      ⟨CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (dvd_mul_of_dvd_right (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hc) _),
        u, hu, hd⟩, CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (dvd_mul_right _ _)⟩, ?_⟩
    apply Subtype.ext
    have he := coe_conj_Dm (M := p) hp (coe_ofZ_mkSL (a := y 0 0) (b := j)
      (c := (p : ℤ) * y 1 0) (d := y 1 1) hdet)
    change ((MulAut.conj (Dm p) (ofZ x) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
    rw [he, coe_ofZ y, hj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp

/-- Diagonal scaling sends the first integral subgroup onto the second one in
`PSL₂(ℝ)`. -/
theorem projective_scale (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (hp : 0 < p) (hcop : p.Coprime N) :
    ConjAct.toConjAct (diagonalScale p) •
      Analytic.projectiveGroup (sourceGroup N p Δ) =
      Analytic.projectiveGroup (targetGroup N p Δ) := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have hs : π (Dm p) = diagonalScale p := rfl
  have hc : π.comp (MulAut.conj (Dm p)).toMonoidHom =
      (MulAut.conj (diagonalScale p)).toMonoidHom.comp π := by
    ext x
    simp [MulAut.conj_apply, hs]
  have h := congrArg (Subgroup.map π) (scale_toR N p Δ hp hcop)
  simp only [Subgroup.map_map] at h
  rw [hc, ← Subgroup.map_map] at h
  have project (H : Subgroup SL(2, ℤ)) : (toR H).map π = Analytic.projectiveGroup H := by
    rw [toR, Subgroup.map_map]
    rfl
  rw [project, project] at h
  have he : MulDistribMulAction.toMonoidEnd (ConjAct PSL(2, ℝ)) PSL(2, ℝ)
      (ConjAct.toConjAct (diagonalScale p)) = (MulAut.conj (diagonalScale p)).toMonoidHom := by
    ext x
    exact ConjAct.toConjAct_smul_eq_mulAut_conj _ x
  rw [Subgroup.pointwise_smul_def, he]
  exact h


theorem projective_target_le (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    Analytic.projectiveGroup (targetGroup N p Δ) ≤
      Analytic.projectiveGroup (gammaDelta N Δ) :=
  Subgroup.map_mono (targetGroup_le N p Δ)

theorem projective_target_finiteRelIndex (N p : ℕ) [NeZero p] (Δ : Subgroup (ZMod N)ˣ) :
    (Analytic.projectiveGroup (targetGroup N p Δ)).IsFiniteRelIndex
      (Analytic.projectiveGroup (gammaDelta N Δ)) := by
  have hΓ : Gamma p ≤ upperCongruence p := fun x hx ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (Gamma_mem.mp hx).2.1
  let : (upperCongruence p).FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  have h : (targetGroup N p Δ).IsFiniteRelIndex (gammaDelta N Δ) := by
    refine ⟨?_⟩
    rw [targetGroup, inf_comm, Subgroup.inf_relIndex_right]
    let : (upperCongruence p).IsFiniteRelIndex (gammaDelta N Δ) :=
      Subgroup.isFiniteRelIndex_of_finiteIndex
    exact Subgroup.relIndex_ne_zero
  exact h.map sl2zToPSL2R


/-- The projective source is the intersection defining the double coset of the
diagonal matrix. -/
theorem projective_source_eq_intersection (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (hp : 0 < p) (hcop : p.Coprime N) :
    Analytic.projectiveGroup (sourceGroup N p Δ) =
      Analytic.projectiveGroup (gammaDelta N Δ) ⊓
        (ConjAct.toConjAct (diagonalScale p))⁻¹ •
          Analytic.projectiveGroup (gammaDelta N Δ) := by
  let c := ConjAct.toConjAct (diagonalScale p)
  apply le_antisymm
  · intro x hx
    refine ⟨Subgroup.map_mono (show sourceGroup N p Δ ≤ gammaDelta N Δ from inf_le_left) hx, ?_⟩
    change x ∈ (c⁻¹ • Analytic.projectiveGroup (gammaDelta N Δ) : Subgroup PSL(2, ℝ))
    rw [Subgroup.mem_inv_pointwise_smul_iff]
    apply projective_target_le N p Δ
    rw [← projective_scale N p Δ hp hcop]
    exact Subgroup.smul_mem_pointwise_smul x c _ hx
  · rintro x ⟨hx, hcx⟩
    change x ∈ (c⁻¹ • Analytic.projectiveGroup (gammaDelta N Δ) : Subgroup PSL(2, ℝ)) at hcx
    rw [Subgroup.mem_inv_pointwise_smul_iff] at hcx
    change x ∈ (gammaDelta N Δ).map sl2zToPSL2R at hx
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨b, _, hab⟩ := Subgroup.mem_map.mp hcx
    have hab' : (ofZ b : PSL(2, ℝ)) = (MulAut.conj (Dm p) (ofZ a) : SL(2, ℝ)) := by
      change sl2zToPSL2R b = c • sl2zToPSL2R a at hab
      rw [ConjAct.toConjAct_smul_eq_mulAut_conj, MulAut.conj_apply, sl2zToPSL2R_apply] at hab
      let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
      change π (ofZ b) = π (Dm p) * π (ofZ a) * (π (Dm p))⁻¹ at hab
      change π (ofZ b) = π (MulAut.conj (Dm p) (ofZ a))
      simpa only [MulAut.conj_apply, map_mul, map_inv] using hab
    have hmat := coe_conj_Dm hp (coe_ofZ a)
    have hentry : (a 1 0 : ℝ) / (p : ℝ) = (b 1 0 : ℝ) ∨
        (a 1 0 : ℝ) / (p : ℝ) = -(b 1 0 : ℝ) := by
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hab' with h | h
      · left
        have h := congrArg (fun y : SL(2, ℝ) ↦ y 1 0) h
        change ((MulAut.conj (Dm p) (ofZ a) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
            (ofZ b : Matrix (Fin 2) (Fin 2) ℝ) 1 0 at h
        rw [hmat, coe_ofZ b] at h
        exact h
      · right
        have h := congrArg (fun y : SL(2, ℝ) ↦ y 1 0) h
        change ((MulAut.conj (Dm p) (ofZ a) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
            ((-ofZ b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 at h
        rw [hmat, Matrix.SpecialLinearGroup.coe_neg, coe_ofZ b] at h
        exact h
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    refine Subgroup.mem_map.mpr ⟨a, ⟨ha, CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr ?_⟩, rfl⟩
    rcases hentry with h | h
    · refine ⟨b 1 0, ?_⟩
      have hh := (div_eq_iff hpR).mp h
      rw [mul_comm] at hh
      exact_mod_cast hh
    · refine ⟨-(b 1 0), ?_⟩
      have hh := (div_eq_iff hpR).mp h
      rw [mul_comm] at hh
      exact_mod_cast hh


private theorem upperCongruence_index (p : ℕ) (hp : p.Prime) :
    (upperCongruence p).index = p + 1 := by
  let W := mkSL 0 (-1) 1 0 (by norm_num)
  let e := MulAut.conj W
  have he (x : SL(2, ℤ)) : (e x) 1 0 = -x 0 1 := by
    have hW : (W : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl
    simp [e, MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, hW, Matrix.mul_apply, Matrix.vecMul,
      Fin.sum_univ_two, Matrix.vecHead]
  have h : (Gamma0 p).comap e.toMonoidHom = upperCongruence p := by
    ext x
    change e x ∈ Gamma0 p ↔ (p : ℤ) ∣ x 0 1
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd, he, dvd_neg]
  rw [← h, Subgroup.index_comap_of_surjective _ e.surjective, Gamma0_prime_index p hp]

/-- At a good prime the second projection has the same relative degree as the first. -/
theorem target_relIndex (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (hp : p.Prime) (hg : ¬ p ∣ N) :
    (targetGroup N p Δ).relIndex (gammaDelta N Δ) = p + 1 := by
  let A := gammaDelta N Δ
  let B := upperCongruence p
  let f := QuotientGroup.mk' (Gamma p)
  have hk : f.ker = Gamma p := QuotientGroup.ker_mk' _
  have hB : f.ker ≤ B := by
    rw [hk]
    exact fun x hx ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (Gamma_mem.mp hx).2.1
  have hA : A ⊔ f.ker = ⊤ := by
    apply top_unique
    have hc := (hp.coprime_iff_not_dvd.mpr hg).symm
    rw [← Gamma_one_top, ← hc.gcd_eq_one, Gamma_gcd_eq_sup]
    exact sup_le_sup ((Gamma_le_Gamma1 N).trans (gamma1_le_gammaDelta N Δ)) hk.ge
  change (A ⊓ B).relIndex A = p + 1
  rw [inf_comm, Subgroup.inf_relIndex_right]
  calc
    B.relIndex A = (B.map f).relIndex (A.map f) := by
      rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq, sup_eq_left.mpr hB]
    _ = B.index := by
      rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hB, hA, Subgroup.relIndex_top_right]
    _ = p + 1 := upperCongruence_index p hp

theorem projective_target_relIndex (N p : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hp : p.Prime) (hg : ¬ p ∣ N) :
    (Analytic.projectiveGroup (targetGroup N p Δ)).relIndex
      (Analytic.projectiveGroup (gammaDelta N Δ)) = p + 1 := by
  have hsA := (neg_one_mem_gammaDelta_iff N Δ).2 hs
  have hsD : (-1 : SL(2, ℤ)) ∈ targetGroup N p Δ :=
    mem_targetGroup_iff.mpr ⟨hsA, by simp [Matrix.SpecialLinearGroup.coe_neg]⟩
  change ((targetGroup N p Δ).map sl2zToPSL2R).relIndex ((gammaDelta N Δ).map sl2zToPSL2R) = _
  rw [Subgroup.relIndex_map_map, sl2zToPSL2R_ker, sup_eq_left.mpr (center_le_iff_neg_one_mem.mpr hsD),
    sup_eq_left.mpr (center_le_iff_neg_one_mem.mpr hsA), target_relIndex N p Δ hp hg]

end

end Paper60.Hecke
