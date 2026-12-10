import Paper60.Exceptional108Work.Cusps108
import Paper60.Exceptional108Work.Coords108
import Paper60.Exceptional108Work.Sigma108
import Paper60.Exceptional108Work.Count
import Paper60.Level63CanonicalFieldGeneration
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic

/-!
# Harrison's coordinates generate the function field of `X₀(108)`; `σ` preserves relations

`rc i = coordinate i / η(6τ)²η(18τ)²` in the meromorphic function field of the actual curve.
* the 28 quadrics vanish on `rc` (`rc_quadric`);
* echelon combinations have orders `1,2,3,4,5,7,8,10,13,19` minus `2` at `∞`;
* all ratios lie in `L(D)`, `D` the sum of the (at most 18) cusps; 20 independent quadratic
  products then force generation (`projectiveField_eq_top`);
* the degree-`n` evaluation image has rank `≥ 17(n-1)`, the quadric ideal has Hilbert function
  `≤ 18(n+1)`, so `σ` preserves every homogeneous relation of `rc` (`sigma_relations`).
-/

namespace Paper60.Exceptional108

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry MeromorphicFunction UpperHalfPlane
open MvPolynomial Subgroup.CompactifiedQuotient CongruenceSubgroup
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators Matrix

noncomputable section

instance : CompactSpace X108 :=
  (gammaDelta 108 ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

abbrev K108 := MeromorphicFunction X108

/-- Harrison's coordinates as meromorphic functions on `X₀(108)`. -/
def rc (i : Fin 10) : K108 := ratio (coordinate i)

/-! ### The quadrics in the function field -/

theorem termSum_mul {R : Type*} [CommRing R] (l : List (Fin 10 × Fin 10 × ℤ)) (a : R)
    (x : Fin 10 → R) : termSum l (fun i ↦ a * x i) = a ^ 2 * termSum l x := by
  induction l with
  | nil => simp [termSum]
  | cons t l ih =>
    simp only [termSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem termSum_apply (l : List (Fin 10 × Fin 10 × ℤ)) (x : Fin 10 → K108) (v : Fin 10 → ℂ)
    (z : X108) (hv : ∀ i, x i z = (v i : OnePoint ℂ)) :
    termSum l x z = ((termSum l v : ℂ) : OnePoint ℂ) := by
  induction l with
  | nil =>
    simp only [termSum, List.map_nil, List.sum_nil]
    exact congrFun MeromorphicFunction.coe_zero z
  | cons t l ih =>
    simp only [termSum, List.map_cons, List.sum_cons] at ih ⊢
    have hc : ((t.2.2 : ℤ) : K108) z = (((t.2.2 : ℤ) : ℂ) : OnePoint ℂ) := by
      rw [← map_intCast (algebraMap ℂ K108)]
      exact congrFun (MeromorphicFunction.coe_algebraMap _) z
    exact MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe hc (hv _))
        (hv _)) ih

theorem rc_quadric (j : Fin 28) : q rc j = 0 := by
  rw [q_eq_termSum]
  apply ext_onInterior
  intro τ
  rw [termSum_apply _ rc (fun i ↦ coordinate i τ / etaForm 3 τ) _
    (fun i ↦ ratio_apply_ofQuotient _ τ)]
  have h : termSum (quadTerms j) (fun i ↦ coordinate i τ / etaForm 3 τ) = 0 := by
    have hf : (fun i ↦ coordinate i τ / etaForm 3 τ) =
        (fun i ↦ (etaForm 3 τ)⁻¹ * coordinate i τ) := by
      funext i
      rw [div_eq_inv_mul]
    rw [hf, termSum_mul, ← q_eq_termSum, coordinate_values_quadric, mul_zero]
  rw [h]
  exact (congrFun MeromorphicFunction.coe_zero _).symm

theorem rc_vanish {p : MvPolynomial (Fin 10) ℂ} (hp : p ∈ quadricIdeal ℂ) : aeval rc p = 0 := by
  have hle : quadricIdeal ℂ ≤ RingHom.ker (aeval (R := ℂ) rc) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (RingHom.mem_ker).mpr (by rw [aeval_quadricPoly]; exact rc_quadric j)
  exact (RingHom.mem_ker).mp (hle hp)

/-! ### Orders at `∞` of echelon combinations -/

def echelonCoef : Fin 10 → Fin 10 → ℤ := ![
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, -1],
  ![1, 0, 1, 0, 0, 0, 0, -2, 0, 0],
  ![1, 0, -1, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, -2, 0, 1],
  ![-1, 1, 1, -1, 0, -4, 0, 0, 0, 0],
  ![1, 0, 1, 0, 1, 0, -1, -1, 0, -1],
  ![9, 3, 9, 3, 0, 0, -8, -8, 0, -8],
  ![3, 1, 3, 1, 3, 0, -4, -4, 1, -4]]

def lead : Fin 10 → ℕ := ![1, 2, 3, 4, 5, 7, 8, 10, 13, 19]

private theorem echelon_spec : ∀ (k : Fin 10) (n : Fin 73),
    (n.val = lead k → ∑ i, echelonCoef k i * coordJets i n ≠ 0) ∧
    (n.val < lead k → ∑ i, echelonCoef k i * coordJets i n = 0) := by
  decide +kernel

def echelonForm (k : Fin 10) : CuspForm G108 2 := ∑ i, (echelonCoef k i : ℂ) • coordinate i

theorem echelonForm_coeff (k : Fin 10) (n : Fin 73) :
    PowerSeries.coeff n.val (qExpansion 1 (echelonForm k : ℍ → ℂ)) =
      ((∑ i, echelonCoef k i * coordJets i n : ℤ) : ℂ) := by
  let L := (TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G108))
    G108.strictWidthInfty_mem_strictPeriods (2 : ℤ)).comp CuspForm.toModularFormₗ
  have hc i : PowerSeries.coeff n.val (L (coordinate i)) = (coordJets i n : ℂ) :=
    coordinate_coeff i n
  have hL : PowerSeries.coeff n.val (qExpansion 1 (echelonForm k : ℍ → ℂ)) =
      PowerSeries.coeff n.val (L (echelonForm k)) := by
    change _ = PowerSeries.coeff n.val (qExpansion G108.strictWidthInfty (echelonForm k : ℍ → ℂ))
    rw [width_one]
  rw [hL]
  simp only [echelonForm, map_sum, map_smul, smul_eq_mul, hc]
  push_cast
  rfl

theorem echelonForm_order (k : Fin 10) :
    (qExpansion 1 (echelonForm k : ℍ → ℂ)).order = lead k := by
  have hk : lead k < 73 := by fin_cases k <;> decide
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · have h := echelonForm_coeff k ⟨lead k, hk⟩
    simp only at h
    rw [h]
    exact_mod_cast (echelon_spec k ⟨lead k, hk⟩).1 rfl
  · intro i hi
    have h := echelonForm_coeff k ⟨i, by omega⟩
    simp only at h
    rw [h]
    exact_mod_cast (echelon_spec k ⟨i, by omega⟩).2 hi

def ec (k : Fin 10) : K108 := ratio (echelonForm k)

theorem ec_eq (k : Fin 10) : ec k = ∑ i, (echelonCoef k i : ℂ) • rc i := by
  change ratioLinear (echelonForm k) = _
  simp only [echelonForm, map_sum, map_smul]
  rfl

def infinityPoint : X108 := ofCusp ((gammaDelta 108 ⊤).cuspOrbitOfSL2Z 1)
def infinityPlace : Place ℂ K108 := place infinityPoint

theorem ec_order (k : Fin 10) : order infinityPoint (ec k) = (((lead k : ℕ) - 2 : ℤ) : WithTop ℤ) :=
  ratio_order_infty _ _ (echelonForm_order k)

theorem ec_ne_zero (k : Fin 10) : ec k ≠ 0 := by
  intro h
  have he := ec_order k
  rw [h, AddValuation.map_zero] at he
  exact WithTop.coe_ne_top he.symm

theorem ec_ord (k : Fin 10) : infinityPlace.ord (ec k) = (lead k : ℤ) - 2 :=
  WithTop.coe_injective ((coe_ord_place infinityPoint (ec_ne_zero k)).trans (ec_order k))

/-! ### The cusp divisor -/

private abbrev Γ := Analytic.projectiveGroup (gammaDelta 108 ⊤)

theorem cuspOrbit_card : Nat.card Γ.CuspOrbit = 18 := by
  show Nat.card ((gammaDelta 108 ⊤).map sl2zToPSL2R).CuspOrbit = 18
  rw [gammaDelta108_top]
  exact gamma0_108_cusps

instance : Finite Γ.CuspOrbit := Nat.finite_of_card_ne_zero (by rw [cuspOrbit_card]; decide)

private instance : Fintype Γ.CuspOrbit := Fintype.ofFinite _

def cuspPoints : Finset X108 := by
  classical
  exact Finset.univ.image (fun C : Γ.CuspOrbit ↦ ofCusp C)

theorem cuspPoints_card : cuspPoints.card ≤ 18 := by
  classical
  unfold cuspPoints
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, cuspOrbit_card]

theorem ofCusp_mem_cuspPoints (C : Γ.CuspOrbit) : ofCusp C ∈ cuspPoints := by
  classical
  unfold cuspPoints
  exact Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩

def cuspPlaceDivisor : Divisor ℂ K108 :=
  ∑ P ∈ cuspPoints.map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint P

open scoped Classical in
theorem cuspPlaceDivisor_coeff (x : X108) :
    cuspPlaceDivisor.coeff (MeromorphicFunction.place x) = if x ∈ cuspPoints then 1 else 0 := by
  classical
  have hm : MeromorphicFunction.place x ∈ cuspPoints.map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ cuspPoints :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [cuspPlaceDivisor, WeilDivisor.coeff_sum_ofPoint, hm]

theorem cuspPlaceDivisor_effective : 0 ≤ cuspPlaceDivisor := by
  apply (WeilDivisor.nonneg_iff _).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change 0 ≤ cuspPlaceDivisor.coeff (MeromorphicFunction.place x)
  rw [cuspPlaceDivisor_coeff]
  split_ifs <;> norm_num

theorem cuspPlaceDivisor_degree : Divisor.degree cuspPlaceDivisor ≤ 18 := by
  classical
  have h : Divisor.degree cuspPlaceDivisor = cuspPoints.card := by
    simp [cuspPlaceDivisor, map_sum, Finset.sum_map]
  rw [h]
  exact_mod_cast cuspPoints_card

theorem ratio_mem_riemannRochSpace (f : CuspForm G108 2) :
    ratio f ∈ riemannRochSpace cuspPlaceDivisor := by
  by_cases hf : ratio f = 0
  · rw [hf]
    exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hf).mpr
  intro P
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective P
  change -cuspPlaceDivisor.coeff (MeromorphicFunction.place x) ≤
    (MeromorphicFunction.place x).ord (ratio f)
  rw [cuspPlaceDivisor_coeff, ← WithTop.coe_le_coe, MeromorphicFunction.coe_ord_place x hf]
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h τ =>
      have ho : 0 ≤ MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ)) (ratio f) :=
        MeromorphicFunction.order_nonneg_iff.mpr (by simp)
      refine le_trans ?_ ho
      split_ifs <;> exact WithTop.coe_le_coe.mpr (by norm_num)
  | ofCusp C =>
    obtain ⟨s, rfl⟩ := (gammaDelta 108 ⊤).cuspOrbitOfSL2Z_surjective C
    rw [if_pos (ofCusp_mem_cuspPoints _)]
    exact ratio_order_cusp_ge f s

/-! ### Generation -/

def genPairs : Fin 20 → Fin 10 × Fin 10 :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(0,6),(1,6),(0,7),(1,7),(2,7),(0,8),(1,8),(2,8),
    (3,8),(4,8),(0,9),(1,9),(2,9)]

private theorem genPairs_sum : ∀ a b : Fin 20,
    lead (genPairs a).1 + lead (genPairs a).2 = lead (genPairs b).1 + lead (genPairs b).2 → a = b := by
  decide

theorem genProducts_independent :
    LinearIndependent ℂ (fun a ↦ ec (genPairs a).1 * ec (genPairs a).2) := by
  apply infinityPlace.linearIndependent_of_injective_ord
    (fun a ↦ mul_ne_zero (ec_ne_zero _) (ec_ne_zero _))
  intro a b h
  simp only [infinityPlace.ord_mul (ec_ne_zero _) (ec_ne_zero _), ec_ord] at h
  apply genPairs_sum
  omega

theorem adjoin_ec_eq_top : IntermediateField.adjoin ℂ (Set.range ec) = ⊤ := by
  let F := IntermediateField.adjoin ℂ (Set.range ec)
  have hF (k : Fin 10) : ec k ∈ F := IntermediateField.subset_adjoin ℂ _ ⟨k, rfl⟩
  apply intermediateField_eq_top_of_independent_sections MeromorphicFunction.isFunctionField _
    genProducts_independent (by simp) (add_nonneg cuspPlaceDivisor_effective cuspPlaceDivisor_effective)
    (fun a ↦ mul_mem_riemannRochSpace_add (ratio_mem_riemannRochSpace _)
      (ratio_mem_riemannRochSpace _))
  · rw [Divisor.degree_add]
    have := cuspPlaceDivisor_degree
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    omega
  · exact fun a ↦ F.mul_mem (hF _) (hF _)

theorem adjoin_rc_eq_top : IntermediateField.adjoin ℂ (Set.range rc) = ⊤ := by
  let F := IntermediateField.adjoin ℂ (Set.range rc)
  have hF (i : Fin 10) : rc i ∈ F := IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩
  apply eq_top_iff.mpr
  rw [← adjoin_ec_eq_top]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨k, rfl⟩
  rw [ec_eq]
  exact F.sum_mem fun i _ ↦ F.toSubalgebra.smul_mem (hF i) _

theorem coordinate_five : coordinate 5 = (2 : ℂ) • etaForm 3 := by
  have row : ∀ j : Fin 10, coordNumerator 5 j = if j = 3 then 4 else 0 := by decide
  simp only [coordinate, row]
  simp only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
  norm_num

theorem rc_five : rc 5 = 2 := by
  change ratioLinear (coordinate 5) = 2
  rw [coordinate_five, map_smul, ratioLinear_apply, ratio_self, Algebra.smul_def, mul_one]
  rfl

theorem rc_ne_zero_five : rc 5 ≠ 0 := by
  rw [rc_five, ← map_ofNat (algebraMap ℂ K108) 2]
  exact (map_ne_zero _).mpr two_ne_zero

private theorem projectiveCoordinateField_eq_adjoin_of_sum_eq_one' {ι k L : Type*}
    [Fintype ι] [Field k] [Field L] [Algebra k L] (x : ι → L) (s : ι) (hs : x s ≠ 0)
    (c : ι → k) (hc : ∑ i, c i • x i = 1) :
    projectiveCoordinateField k x s = IntermediateField.adjoin k (Set.range x) := by
  let A := IntermediateField.adjoin k (Set.range x)
  let P := projectiveCoordinateField k x s
  have ha (i : ι) : x i ∈ A := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  have hp (i : ι) : x i / x s ∈ P := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact A.div_mem (ha i) (ha s)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have hi : (x s)⁻¹ ∈ P := by
      have hsum : ∑ j, c j • (x j / x s) = (x s)⁻¹ := by
        simp_rw [Algebra.smul_def, ← mul_div_assoc, ← Algebra.smul_def]
        rw [← Finset.sum_div, hc, one_div]
      rw [← hsum]
      exact P.sum_mem fun j _ ↦ P.toSubalgebra.smul_mem (hp j) (c j)
    simpa [div_eq_mul_inv, mul_assoc, hs] using P.mul_mem (hp i) (P.inv_mem hi)

theorem projectiveField_eq_top : projectiveCoordinateField ℂ rc 5 = ⊤ := by
  rw [projectiveCoordinateField_eq_adjoin_of_sum_eq_one' rc 5 rc_ne_zero_five
    (fun i ↦ if i = 5 then (1 / 2 : ℂ) else 0)]
  · exact adjoin_rc_eq_top
  · simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, rc_five]
    rw [Algebra.smul_def, ← map_ofNat (algebraMap ℂ K108) 2, ← map_mul]
    norm_num

/-! ### Growth of the evaluation image -/

def lin (k : Fin 10) : MvPolynomial (Fin 10) ℂ := ∑ i, C (echelonCoef k i : ℂ) * X i

theorem aeval_lin (k : Fin 10) : aeval rc (lin k) = ec k := by
  simp [lin, ec_eq, Algebra.smul_def]

theorem lin_isHomogeneous (k : Fin 10) : (lin k).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_C (Fin 10) (echelonCoef k i : ℂ)).mul (isHomogeneous_X ℂ i)

private def growthPoly (n : ℕ) (u : Fin 17 × Fin (n - 1)) : MvPolynomial (Fin 10) ℂ :=
  lin 9 ^ u.2.val * lin 0 ^ (n - 2 - u.2.val) *
    (lin (genPairs (Fin.castLE (by omega) u.1)).1 * lin (genPairs (Fin.castLE (by omega) u.1)).2)

private theorem genPairs_lead : ∀ s : Fin 17,
    lead (genPairs (Fin.castLE (by omega) s)).1 + lead (genPairs (Fin.castLE (by omega) s)).2 =
      s.val + 2 := by
  decide

theorem growth_lower (n : ℕ) : 17 * n ≤ HomogeneousEvaluation.imageRank (aeval (R := ℂ) rc) n + 17 := by
  by_cases hn : n < 2
  · omega
  have hsum (u : Fin 17 × Fin (n - 1)) : u.2.val + (n - 2 - u.2.val) + (1 + 1) = n := by omega
  have H := HomogeneousEvaluation.card_le_imageRank_of_linearIndependent (aeval (R := ℂ) rc)
    n (growthPoly n) (fun u ↦ by
      have h := (((lin_isHomogeneous 9).pow u.2.val).mul ((lin_isHomogeneous 0).pow (n - 2 - u.2.val))).mul
        ((lin_isHomogeneous (genPairs (Fin.castLE (by omega) u.1)).1).mul
          (lin_isHomogeneous (genPairs (Fin.castLE (by omega) u.1)).2))
      have e : 1 * u.2.val + 1 * (n - 2 - u.2.val) + (1 + 1) = n := by omega
      rw [e] at h
      exact h) (by
      have hev (u : Fin 17 × Fin (n - 1)) : aeval rc (growthPoly n u) =
          ec 9 ^ u.2.val * ec 0 ^ (n - 2 - u.2.val) *
            (ec (genPairs (Fin.castLE (by omega) u.1)).1 * ec (genPairs (Fin.castLE (by omega) u.1)).2) := by
        simp only [growthPoly, map_mul, map_pow, aeval_lin]
      apply infinityPlace.linearIndependent_of_injective_ord
      · intro u
        change aeval rc (growthPoly n u) ≠ 0
        rw [hev]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ec_ne_zero _)) (pow_ne_zero _ (ec_ne_zero _)))
          (mul_ne_zero (ec_ne_zero _) (ec_ne_zero _))
      · intro u v huv
        have ho (s : Fin 17 × Fin (n - 1)) : infinityPlace.ord (aeval rc (growthPoly n s)) =
            18 * (s.2.val : ℤ) + s.1.val - n := by
          rw [hev, infinityPlace.ord_mul (mul_ne_zero (pow_ne_zero _ (ec_ne_zero _))
            (pow_ne_zero _ (ec_ne_zero _))) (mul_ne_zero (ec_ne_zero _) (ec_ne_zero _)),
            infinityPlace.ord_mul (pow_ne_zero _ (ec_ne_zero _)) (pow_ne_zero _ (ec_ne_zero _)),
            infinityPlace.ord_mul (ec_ne_zero _) (ec_ne_zero _)]
          simp only [Place.ord_pow, ec_ord]
          have hl := genPairs_lead s.1
          have h9 : lead 9 = 19 := rfl
          have h0 : lead 0 = 1 := rfl
          rw [h9, h0]
          have hs := hsum s
          have hle : s.2.val ≤ n - 2 := by omega
          push_cast [Nat.cast_sub hle]
          omega
        change infinityPlace.ord (aeval rc (growthPoly n u)) =
          infinityPlace.ord (aeval rc (growthPoly n v)) at huv
        rw [ho u, ho v] at huv
        apply Prod.ext <;> apply Fin.ext <;> omega)
  simp only [Fintype.card_prod, Fintype.card_fin] at H
  have : 17 * (n - 1) = 17 * n - 17 := by omega
  omega

/-! ### `σ` preserves all homogeneous relations -/

theorem sigma_relations {z c : ℂ} (hz : z ^ 2 = -3) (hc : c ^ 3 = 2)
    (p : MvPolynomial (Fin 10) ℂ) (n : ℕ) (hp : p.IsHomogeneous n) :
    aeval rc p = 0 ↔ aeval (projectiveMatrixRow rc (sigmaMatrix z c)) p = 0 := by
  rw [← aeval_sigmaSubst]
  let φ := aeval (R := ℂ) rc
  have hrank (m : ℕ) : HomogeneousEvaluation.imageRank (φ.comp (sigmaSubst z c)) m =
      HomogeneousEvaluation.imageRank φ m :=
    HomogeneousEvaluation.imageRank_comp_of_degree_surj φ (sigmaSubst z c)
      (fun _ _ h ↦ sigmaSubst_isHomogeneous z c h)
      (fun _ q h ↦ ⟨sigmaSubst z c q, sigmaSubst_isHomogeneous z c h,
        sigmaSubst_sigmaSubst hz hc q⟩) m
  apply HomogeneousEvaluation.homogeneous_kernel_agree_of_growth (quadricIdeal ℂ) φ
    (φ.comp (sigmaSubst z c)) (fun x hx ↦ rc_vanish hx)
    (fun x hx ↦ rc_vanish (sigmaSubst_mem_quadricIdeal hz hc hx))
    (fun m ↦ 17 * m - 17) (fun m ↦ 17 * m - 17) (fun m ↦ 18 * (m + 1)) _ _
    (quadricIdeal_hilbertFunction_le ℂ) _ _ hp
  · intro m
    have := growth_lower m
    change 17 * m - 17 ≤ HomogeneousEvaluation.imageRank (aeval (R := ℂ) rc) m
    omega
  · intro m
    rw [hrank]
    have := growth_lower m
    change 17 * m - 17 ≤ HomogeneousEvaluation.imageRank (aeval (R := ℂ) rc) m
    omega
  · intro d
    exact ⟨d + 60, by omega⟩
  · intro d
    exact ⟨d + 60, by omega⟩

#print axioms rc_quadric
#print axioms projectiveField_eq_top
#print axioms growth_lower
#print axioms sigma_relations

end
end Paper60.Exceptional108
