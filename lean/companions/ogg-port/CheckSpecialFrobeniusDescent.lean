import CheckSpecialPicardFaithful
import CheckGeometricSpecialization

/-! Section 8. Transfer Frobenius commutation from Pic⁰ to functions,
then restrict the automorphism group to the fixed Fourier field. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.Specialization

open ModularCurve AlgebraicCurve

noncomputable section

/-- Two semilinear automorphisms with the same base action that induce the
same map on Pic⁰ agree, provided the linear action on Pic⁰ is faithful. -/
theorem semilinear_eq_of_pic0 {K F : Type} [Field K] [Field F] [Algebra K F]
    (hfaith : Function.Injective (fun σ : F ≃ₐ[K] F => fun z : Pic0 K F => σ • z))
    (a b : SemilinearAut K F) (hbase : SemilinearAut.baseAut a = SemilinearAut.baseAut b)
    (hpic : ∀ z : Pic0 K F, a • z = b • z) : a = b := by
  let c := b⁻¹ * a
  have hc : SemilinearAut.baseAut c = 1 := by
    simp only [c, SemilinearAut.baseAut_mul, SemilinearAut.baseAut_inv, hbase]
    exact inv_mul_cancel _
  let σ : F ≃ₐ[K] F := {
    SemilinearAut.toRingAut c with
    commutes' := fun x => (SemilinearAut.commutes c x).trans (by rw [hc]; rfl) }
  have he : SemilinearAut.ofAlgAut σ = c := Subtype.ext (Prod.ext rfl hc.symm)
  have hs : σ = 1 := by
    apply hfaith
    funext z
    change SemilinearAut.ofAlgAut σ • z = (1 : F ≃ₐ[K] F) • z
    rw [he, one_smul]
    change (b⁻¹ * a) • z = z
    rw [mul_smul, hpic, inv_smul_smul]
  rw [hs, map_one] at he
  exact (inv_mul_eq_one.mp he.symm).symm

/-- Fixed field of a specified coefficient or function-field automorphism. -/
def fixed {K : Type} [Field K] (e : K ≃+* K) : Subfield K :=
  e.toRingHom.eqLocusField (RingHom.id K)

theorem mem_fixed_iff {K : Type} [Field K] {e : K ≃+* K} {x : K} :
    x ∈ fixed e ↔ e x = x := Iff.rfl

variable (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
local notation "Γ" => CohCarrier.GammaH N Δ

section Restrict

variable {K : Type} [Field K] (e : K ≃+* K)
local notation "X" => qExpFunctionFieldC K Γ
local notation "B" => fixed (qExpCoeffRingAut Γ e)

theorem mem_fixed_fourier_iff (x : X) :
    x ∈ B ↔ ∀ i : ℤ, (x : LaurentSeries K).coeff i ∈ fixed e := by
  constructor
  · intro hx i
    exact congrArg (fun y : X => (y : LaurentSeries K).coeff i) (mem_fixed_iff.mp hx)
  · intro h
    exact Subtype.ext (HahnSeries.ext (funext fun i => h i))

/-- The constants in the fixed field act through the usual Laurent constants. -/
abbrev fixedAlgebra : Algebra (fixed e) B :=
  RingHom.toAlgebra (((algebraMap K X).comp (fixed e).subtype).codRestrict (B).toSubring
    (fun c => mem_fixed_iff.mpr ((qExpCoeffRingAut_algebraMap Γ e c).trans
      (congrArg (algebraMap K X) (mem_fixed_iff.mp c.2)))))

local instance : Algebra (fixed e) B := fixedAlgebra N Δ e

/-- When all automorphisms commute with coefficient change, each restricts
to an automorphism of the fixed field over its fixed constants. -/
def restrictAut (h : ∀ (σ : X ≃ₐ[K] X) (x : X),
  qExpCoeffRingAut Γ e (σ x) = σ (qExpCoeffRingAut Γ e x)) : (X ≃ₐ[K] X) →* (B ≃ₐ[fixed e] B) where
  toFun σ := {
    toFun x := ⟨σ x, (h σ x).trans (congrArg σ (mem_fixed_iff.mp x.2))⟩
    invFun x := ⟨σ.symm x, (h σ.symm x).trans (congrArg σ.symm (mem_fixed_iff.mp x.2))⟩
    left_inv x := Subtype.ext (σ.symm_apply_apply x)
    right_inv x := Subtype.ext (σ.apply_symm_apply x)
    map_mul' x y := Subtype.ext (map_mul σ (x : X) y)
    map_add' x y := Subtype.ext (map_add σ (x : X) y)
    commutes' c := Subtype.ext (σ.commutes (c : K)) }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The integral ratios generating the geometric field are already fixed.
Consequently restriction loses no geometric automorphisms. -/
theorem restrictAut_injective (h : ∀ (σ : X ≃ₐ[K] X) (x : X),
  qExpCoeffRingAut Γ e (σ x) = σ (qExpCoeffRingAut Γ e x)) : Function.Injective (restrictAut N Δ e h) := by
  refine (injective_iff_map_eq_one (restrictAut N Δ e h)).mpr fun σ hσ => ?_
  apply AlgEquiv.ext
  intro x
  change σ x = x
  let S := (σ.toRingEquiv.toRingHom.eqLocusField (RingHom.id X)).map (X).subtype
  have hle : (X).toSubfield ≤ S := by
    rw [qExpFunctionFieldC, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    intro y hy
    rcases hy with ⟨c, rfl⟩ | hy
    · exact ⟨algebraMap K X c, σ.commutes c, rfl⟩
    let u : X := ⟨y, intFormRatiosC_subset K Γ hy⟩
    have hu : u ∈ B := by
      obtain ⟨_, _, _, pf, pg, _, _, _, hq⟩ := hy
      exact qExpCoeffSemilinearAut_smul_eq_self_of_coe_eq_intSeriesC_div Γ e u pf pg hq
    have hh := DFunLike.congr_fun hσ (⟨u, hu⟩ : B)
    exact ⟨u, congrArg Subtype.val hh, rfl⟩
  obtain ⟨y, hy, he⟩ := hle x.2
  have : y = x := Subtype.ext he
  exact this ▸ (show σ y = y from hy)

end Restrict

variable [NeZero N] {ℓ : ℕ} [Fact ℓ.Prime]
local notation "K" => AlgebraicClosure (ZMod ℓ)
local notation "X" => qExpFunctionFieldC K Γ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "ℚbar" => AlgebraicClosure ℚ

variable (n : ℕ)
local notation "φ" => iterateFrobeniusEquiv K ℓ n
local notation "Fr" => qExpCoeffSemilinearAut Γ φ
local notation "B" => fixed (qExpCoeffRingAut Γ φ)

/-- For positive n the fixed constant field has exactly ℓ^n elements. -/
theorem fixed_constants_card (hn : n ≠ 0) : Nat.card (fixed φ) = ℓ ^ n := by
  classical
  let f : Polynomial (ZMod ℓ) := Polynomial.X ^ ℓ ^ n - Polynomial.X
  have hlt : 1 < ℓ ^ n := Nat.one_lt_pow hn (Fact.out : ℓ.Prime).one_lt
  have hne : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hlt
  have hc : Fintype.card (f.rootSet K) = f.natDegree :=
    Polynomial.card_rootSet_eq_natDegree (galois_poly_separable ℓ _ (dvd_pow (dvd_refl ℓ) hn))
      (IsAlgClosed.splits _)
  have he : (fixed φ : Set K) = f.rootSet K := by
    ext x
    rw [Polynomial.mem_rootSet_of_ne hne]
    change x ^ ℓ ^ n = x ↔ Polynomial.aeval x f = 0
    dsimp only [f]
    rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
  have hn' : f.natDegree = ℓ ^ n := Polynomial.natDegree_X_pow_sub_X hlt
  change Nat.card ↥(fixed φ : Set K) = _
  rw [he, Nat.card_eq_fintype_card, hc, hn']

omit [NeZero N] in
/-- A Laurent function lies in the descended field precisely when its
coefficients are fixed by the ℓ^n power map. -/
theorem finite_field_coefficients (x : X) :
    x ∈ B ↔ ∀ i : ℤ, (x : LaurentSeries K).coeff i ^ ℓ ^ n = (x : LaurentSeries K).coeff i :=
  mem_fixed_fourier_iff N Δ φ x

variable (hℓ : ¬ ℓ ∣ N) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))

include hℓ hg in
theorem frobenius_commutes_of_pic0
    (hπ : ∀ (σ : X ≃ₐ[K] X) (z : Pic0 K X), Fr • (σ • z) = σ • (Fr • z))
    (σ : X ≃ₐ[K] X) (x : X) :
    qExpCoeffRingAut Γ φ (σ x) = σ (qExpCoeffRingAut Γ φ x) := by
  have hfaith : Function.Injective (fun τ : X ≃ₐ[K] X => fun z : Pic0 K X => τ • z) :=
    special_fibre_faithful N Δ hℓ hg K
  have he := semilinear_eq_of_pic0 hfaith (Fr * SemilinearAut.ofAlgAut σ)
    (SemilinearAut.ofAlgAut σ * Fr) (by simp) (fun z => by
      rw [mul_smul, mul_smul]
      exact hπ σ z)
  exact congrArg (fun u => SemilinearAut.toRingAut u x) he

include hℓ hg in
/-- The order bound used in Section 8 after the Frobenius calculation.
The input here is commutation on geometric Jacobian points. The resulting
bound counts automorphisms over the fixed constants. -/
theorem geometric_aut_dvd_fixed_aut
    (hπ : ∀ (σ : X ≃ₐ[K] X) (z : Pic0 K X), Fr • (σ • z) = σ • (Fr • z)) :
    let _ := fixedAlgebra N Δ φ
    Nat.card (Fa ≃ₐ[ℚbar] Fa) ∣ Nat.card (B ≃ₐ[fixed φ] B) := by
  have hd : Nat.card (Fa ≃ₐ[ℚbar] Fa) ∣ Nat.card (X ≃ₐ[K] X) :=
    geometric_aut_card_dvd N Δ hℓ hg
  exact hd.trans (Subgroup.card_dvd_of_injective _
    (restrictAut_injective N Δ φ (frobenius_commutes_of_pic0 N Δ n hℓ hg hπ)))

include hℓ hg in
/-- It suffices to cover the automorphisms over the smaller field with a
finite list of size at most the order of the known subgroup in characteristic
zero. This version also works with repeated entries in the list. -/
theorem geometric_aut_exhaustion_of_frobenius
    (hπ : ∀ (σ : X ≃ₐ[K] X) (z : Pic0 K X), Fr • (σ • z) = σ • (Fr • z))
    (G : Subgroup (Fa ≃ₐ[ℚbar] Fa)) [Finite G] {ι : Type*} [Finite ι]
    (hsize : Nat.card ι ≤ Nat.card G)
    (hcover : let _ := fixedAlgebra N Δ φ
              ∃ f : ι → (B ≃ₐ[fixed φ] B), Function.Surjective f) :
    G = ⊤ ∧ Nat.card (Fa ≃ₐ[ℚbar] Fa) = Nat.card G := by
  let _ := fixedAlgebra N Δ φ
  obtain ⟨f, hf⟩ := hcover
  have : Finite (B ≃ₐ[fixed φ] B) := Finite.of_surjective _ hf
  have hd := geometric_aut_dvd_fixed_aut N Δ n hℓ hg hπ
  have hp : 0 < Nat.card (B ≃ₐ[fixed φ] B) := Nat.card_pos
  have : Finite (Fa ≃ₐ[ℚbar] Fa) :=
    Nat.finite_of_card_ne_zero (ne_of_gt (Nat.pos_of_dvd_of_pos hd hp))
  have he := le_antisymm ((Nat.le_of_dvd hp hd).trans
    ((Nat.card_le_card_of_surjective f hf).trans hsize)) (Subgroup.card_le_card_group G)
  exact ⟨Subgroup.eq_top_of_card_eq G he.symm, he⟩

#print axioms geometric_aut_exhaustion_of_frobenius
#print axioms semilinear_eq_of_pic0
#print axioms mem_fixed_fourier_iff
#print axioms restrictAut_injective
#print axioms fixed_constants_card
#print axioms finite_field_coefficients
#print axioms frobenius_commutes_of_pic0
#print axioms geometric_aut_dvd_fixed_aut

end
end Paper60.Specialization
