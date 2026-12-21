import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Lemma 5.4(b), (c): the non-CM case

Manuscript revision `395e542`, §5, proof of Lemma 5.4 (`lem:descending`, removed in `71261d1`),
first paragraph: for `E` without CM, composing `E → E/C ≃ E/C'` with the dual of `E → E/C'` gives an
endomorphism of degree `ℓ^{n+m}`, i.e. `±ℓ^{(n+m)/2}`, whose kernel contains the cyclic `C` of order
`ℓⁿ` only if `m = n`, and then `C' = C`.

Objects (all Tau Ceti, pinned in `lake-manifest.json`; no external paper-63 import is used):
* elliptic curves: `WeierstrassCurve F` with `[IsElliptic]`; no CM: `¬ W.HasGeometricCM`;
* the quotient map `E → E/C`: a `TauCeti.Isogeny`, whose kernel on points is
  `(Hom.ofIsogeny φ).pointMapHom.ker`; in characteristic zero over a separably closed field
  `#ker = deg` (`card_ker_pointMapHom_ofIsogeny`);
* `E/C ≃ E/C'`: morphisms `ι`, `ι'` with `ι' ∘ ι = id`, `ι ∘ ι' = id`;
* the dual isogeny `Hom.dual`, with `φ̂ ∘ φ = [deg φ]`, and scalars `(k : Hom W W)`. -/

namespace Paper60.IndependentWork.NonCMKernels

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F]

/-- `End_F(W) = ℤ`: every endomorphism of `W` defined over `F` is multiplication by an integer. -/
def EndIsInt (W : WeierstrassCurve.Affine F) [W.IsElliptic] : Prop :=
  ∀ f : Hom W W, f ∈ Set.range ((↑) : ℤ → Hom W W)

/-- A curve without geometric CM has `End_F(W) = ℤ`. -/
theorem endIsInt_of_not_hasGeometricCM {W : WeierstrassCurve F} [W.IsElliptic]
    (hW : ¬ W.HasGeometricCM) : EndIsInt W.toAffine := fun f => by
  by_contra h
  exact hW (WeierstrassCurve.hasGeometricCM_of_notMem_range_intCast h)

section Basic

variable {W W₁ W₂ : WeierstrassCurve.Affine F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]

theorem intCast_eq_zsmul_id (k : ℤ) : (k : Hom W W) = k • Hom.id W := by
  rw [← Hom.one_def, Int.smul_one_eq_cast]

omit [W₁.IsElliptic] in
theorem intCast_comp (k : ℤ) (g : Hom W₁ W) : (k : Hom W W).comp g = k • g := by
  rw [intCast_eq_zsmul_id, Hom.zsmul_comp, Hom.id_comp]

theorem comp_intCast (k : ℤ) (g : Hom W W₁) : g.comp (k : Hom W W) = k • g := by
  rw [intCast_eq_zsmul_id, Hom.comp_zsmul, Hom.comp_id]

/-- `deg [k] = k²`. -/
theorem degree_intCast (k : ℤ) : ((k : Hom W W).degree : ℤ) = k * k := by
  have h := (Hom.degreeForm W W).map_smul k (Hom.id W)
  rw [Hom.degreeForm_apply, Hom.degreeForm_apply, Hom.degree_id, ← intCast_eq_zsmul_id] at h
  simpa using h

theorem intCast_pointMap [DecidableEq F] (k : ℤ) (P : W.Point) :
    (k : Hom W W).pointMap P = k • P := by
  rw [intCast_eq_zsmul_id, Hom.zsmul_pointMap, Hom.id_pointMap]

omit [W₁.IsElliptic] [W₂.IsElliptic] in
theorem degree_eq_one_of_comp_eq_id {ι : Hom W₁ W₂} {ι' : Hom W₂ W₁}
    (h : ι'.comp ι = Hom.id W₁) : ι.degree = 1 := by
  have := congrArg Hom.degree h
  rw [Hom.degree_comp, Hom.degree_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this

end Basic

section Kernel

variable [DecidableEq F] {W W₁ W₂ : WeierstrassCurve.Affine F} [W.IsElliptic] [W₁.IsElliptic]
  [W₂.IsElliptic]

/-- **The composite-with-dual argument (non-CM part of Lemma 5.4(b)), on morphisms.**
Let `φ : E → E₁` of degree `ℓⁿ` kill a point of order `ℓⁿ`, let `φ' : E → E₂` have degree `ℓᵐ`
with `m ≤ n`, and let `ι : E₁ → E₂` have degree one. If `End(E) = ℤ` then `m = n` and
`ι ∘ φ = ±φ'`. -/
theorem eq_and_comp_eq_pm (hW : EndIsInt W) (φ : Hom W W₁) (φ' : Hom W W₂) (ι : Hom W₁ W₂)
    (hι : ι.degree = 1) {ℓ n m : ℕ} (hℓ : 1 < ℓ) (hφ : φ.degree = ℓ ^ n)
    (hφ' : φ'.degree = ℓ ^ m) (hmn : m ≤ n) {P : W.Point} (hP : φ.pointMap P = 0)
    (hPord : addOrderOf P = ℓ ^ n) :
    m = n ∧ (ι.comp φ = φ' ∨ ι.comp φ = -φ') := by
  obtain ⟨k, hk⟩ := hW (φ'.dual.comp (ι.comp φ))
  have hdeg := degree_intCast (W := W) k
  rw [hk, Hom.degree_comp, Hom.degree_comp, Hom.degree_dual, hφ, hφ', hι, one_mul] at hdeg
  have hkP : k • P = 0 := by
    rw [← intCast_pointMap, hk, Hom.comp_pointMap, Hom.comp_pointMap, hP, Hom.pointMap_zero,
      Hom.pointMap_zero]
  have hdvd : ((ℓ ^ n : ℕ) : ℤ) ∣ k := by
    rw [← hPord]; exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hkP
  have hdvd2 : ((ℓ ^ n * ℓ ^ n : ℕ) : ℤ) ∣ ((ℓ ^ m * ℓ ^ n : ℕ) : ℤ) := by
    rw [hdeg, Nat.cast_mul]; exact mul_dvd_mul hdvd hdvd
  rw [Int.natCast_dvd_natCast, ← pow_add, ← pow_add,
    Nat.pow_dvd_pow_iff_le_right hℓ] at hdvd2
  have hmn' : m = n := by omega
  subst hmn'
  refine ⟨rfl, ?_⟩
  have hk2 : k = ((ℓ ^ m : ℕ) : ℤ) ∨ k = -((ℓ ^ m : ℕ) : ℤ) := by
    rw [← mul_self_eq_mul_self_iff, ← hdeg]; push_cast; ring
  have hφ'0 : φ' ≠ 0 := by
    intro h0
    have := (Hom.degree_eq_zero_iff φ').mpr h0
    rw [hφ'] at this
    exact absurd this (pow_ne_zero _ (by omega))
  have hdual0 : φ'.dual ≠ 0 := Hom.dual_eq_zero_iff.not.mpr hφ'0
  have hself : φ'.dual.comp φ' = ((ℓ ^ m : ℕ) : ℤ) • Hom.id W := by
    rw [Hom.dual_comp_self, hφ', natCast_zsmul]
  rcases hk2 with rfl | rfl
  · left
    have h0 : φ'.dual.comp (ι.comp φ - φ') = 0 := by
      rw [Hom.comp_sub, ← hk, hself, intCast_eq_zsmul_id, sub_self]
    rcases Hom.comp_eq_zero_iff.mp h0 with h | h
    · exact absurd h hdual0
    · exact sub_eq_zero.mp h
  · right
    have h0 : φ'.dual.comp (ι.comp φ + φ') = 0 := by
      rw [Hom.comp_add, ← hk, hself, intCast_eq_zsmul_id, neg_smul, neg_add_cancel]
    rcases Hom.comp_eq_zero_iff.mp h0 with h | h
    · exact absurd h hdual0
    · exact eq_neg_of_add_eq_zero_left h

/-- If `ι ∘ φ = ±φ'` and `ι` has a left inverse, then `φ` and `φ'` have the same kernel on
points. -/
theorem ker_eq_of_comp_eq_pm {φ : Hom W W₁} {φ' : Hom W W₂} {ι : Hom W₁ W₂} {ι' : Hom W₂ W₁}
    (hι : ι'.comp ι = Hom.id W₁) (h : ι.comp φ = φ' ∨ ι.comp φ = -φ') :
    φ.pointMapHom.ker = φ'.pointMapHom.ker := by
  have key : ∀ P, φ'.pointMap P = 0 ↔ (ι.comp φ).pointMap P = 0 := fun P => by
    rcases h with h | h <;> rw [h]
    rw [Hom.neg_pointMap, neg_eq_zero]
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    key, Hom.comp_pointMap]
  constructor
  · intro h0; rw [h0, Hom.pointMap_zero]
  · intro h0
    have := congrArg ι'.pointMap h0
    rwa [← Hom.comp_pointMap, hι, Hom.id_pointMap, Hom.pointMap_zero] at this

end Kernel

section Transport

variable {W W₁ : WeierstrassCurve.Affine F} [W.IsElliptic] [W₁.IsElliptic]

/-- `End = ℤ` passes to the target of a nonzero morphism: if `α ∈ End(E₁)` then
`φ̂ ∘ α ∘ φ = [k]`, hence `(deg φ)² α = [k · deg φ]`, and `ℤ` is saturated in `End(E₁)`. -/
theorem endIsInt_of_hom (hW : EndIsInt W) {φ : Hom W W₁} (hφ : φ ≠ 0) : EndIsInt W₁ := by
  intro α
  obtain ⟨k, hk⟩ := hW (φ.dual.comp (α.comp φ))
  have hd : (φ.degree : ℤ) ≠ 0 := by
    exact_mod_cast (Hom.degree_eq_zero_iff φ).not.mpr hφ
  have hcd : φ.comp φ.dual = (φ.degree : ℤ) • Hom.id W₁ := by
    rw [Hom.comp_dual_self, natCast_zsmul]
  have key : ((φ.degree : ℤ) * φ.degree) • α = ((k * φ.degree : ℤ) : Hom W₁ W₁) := by
    have h1 : φ.comp ((φ.dual.comp (α.comp φ)).comp φ.dual) =
        ((φ.degree : ℤ) * φ.degree) • α := by
      rw [Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc φ, hcd, Hom.zsmul_comp, Hom.id_comp,
        Hom.comp_zsmul, Hom.comp_id, smul_smul]
    rw [← h1, ← hk, intCast_comp, Hom.comp_zsmul, hcd, smul_smul, intCast_eq_zsmul_id,
      mul_comm]
  have hinj : Function.Injective (Int.castRingHom (Hom W₁ W₁)) := Int.cast_injective
  have := Hom.mem_range_of_zsmul_mem_range (R := ℤ) hinj (mul_ne_zero hd hd)
    (f := α) ⟨k * φ.degree, by rw [key]; rfl⟩
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

/-- If `End(E) = ℤ` then `Aut(E) = {±1}` (automorphisms = units of the endomorphism ring). -/
theorem units_eq_one_or_neg_one (hW : EndIsInt W) (β : (Hom W W)ˣ) : β = 1 ∨ β = -1 := by
  obtain ⟨a, ha⟩ := hW β.val
  obtain ⟨b, hb⟩ := hW β.inv
  have hab : a * b = 1 := by
    have := β.val_inv
    rw [← ha, ← hb, ← Int.cast_mul] at this
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with rfl | rfl
  · left; ext; rw [← ha]; simp
  · right; ext; rw [← ha]; simp

end Transport

section SepClosed

variable [DecidableEq F] [IsSepClosed F] [CharZero F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- In characteristic zero over a separably closed field, the kernel of the action on points of
an isogeny is the kernel of Tau Ceti's class-group point map. -/
theorem ker_pointMapHom_ofIsogeny (φ : Isogeny W₁ W₂) :
    (Hom.ofIsogeny φ).pointMapHom.ker = φ.toPointHom.ker := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, Hom.pointMapHom_apply,
    Hom.pointMap_ofIsogeny_eq_toPointHom]

/-- **`#ker φ = deg φ`** for isogenies in characteristic zero over a separably closed field. -/
theorem card_ker_pointMapHom_ofIsogeny (φ : Isogeny W₁ W₂) :
    Nat.card (Hom.ofIsogeny φ).pointMapHom.ker = φ.degree := by
  rw [ker_pointMapHom_ofIsogeny, Isogeny.card_ker_toPointHom_eq_degree]

end SepClosed

section Lemma54

/-- **Lemma 5.4(b), non-CM case, over any separably closed field of characteristic zero.**
`E` has no geometric CM; `φ : E → E/C` and `φ' : E → E/C'` are isogenies whose kernels on points
are `C` (cyclic of order `ℓⁿ`) and `C'` (of order `ℓᵐ`, `m ≤ n`); `E/C ≃ E/C'`. Then `m = n` and
`C = C'`. (Cyclicity of `C'` is not needed.) -/
theorem lemma54b_nonCM [DecidableEq F] [IsSepClosed F] [CharZero F]
    {ℓ n m : ℕ} (hℓ : ℓ.Prime) (hmn : m ≤ n)
    (W : WeierstrassCurve F) [W.IsElliptic] (hW : ¬ W.HasGeometricCM)
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W.toAffine W₁) (φ' : Isogeny W.toAffine W₂)
    (hC : IsAddCyclic (Hom.ofIsogeny φ).pointMapHom.ker)
    (hCcard : Nat.card (Hom.ofIsogeny φ).pointMapHom.ker = ℓ ^ n)
    (hC'card : Nat.card (Hom.ofIsogeny φ').pointMapHom.ker = ℓ ^ m)
    (hiso : ∃ (ι : Hom W₁ W₂) (ι' : Hom W₂ W₁),
      ι'.comp ι = Hom.id W₁ ∧ ι.comp ι' = Hom.id W₂) :
    m = n ∧ (Hom.ofIsogeny φ).pointMapHom.ker = (Hom.ofIsogeny φ').pointMapHom.ker := by
  obtain ⟨ι, ι', hι, -⟩ := hiso
  have hdeg : (Hom.ofIsogeny φ).degree = ℓ ^ n := by
    rw [Hom.degree_ofIsogeny, ← card_ker_pointMapHom_ofIsogeny, hCcard]
  have hdeg' : (Hom.ofIsogeny φ').degree = ℓ ^ m := by
    rw [Hom.degree_ofIsogeny, ← card_ker_pointMapHom_ofIsogeny, hC'card]
  obtain ⟨g, hg⟩ := hC.exists_generator
  have hord : addOrderOf (g : W.toAffine.Point) = ℓ ^ n := by
    rw [AddSubgroup.addOrderOf_coe, addOrderOf_eq_card_of_forall_mem_zmultiples hg, hCcard]
  have hgker : (Hom.ofIsogeny φ).pointMap g = 0 := g.2
  obtain ⟨hnm, hcomp⟩ := eq_and_comp_eq_pm (endIsInt_of_not_hasGeometricCM hW) _ _ ι
    (degree_eq_one_of_comp_eq_id hι) hℓ.one_lt hdeg hdeg' hmn hgker hord
  exact ⟨hnm, ker_eq_of_comp_eq_pm hι hcomp⟩

/-- **Lemma 5.4(c), non-CM case** (any field): `Aut(E/C) = {±1}`, and no automorphism of `E`
other than `±1` exists, so in particular `βC ≠ C` for every `β ∈ Aut(E) ∖ {±1}`. -/
theorem lemma54c_nonCM [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : ¬ W.HasGeometricCM) {W₁ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    (φ : Isogeny W.toAffine W₁) :
    (∀ α : (Hom W₁ W₁)ˣ, α = 1 ∨ α = -1) ∧
      ∀ β : (Hom W.toAffine W.toAffine)ˣ, β ≠ 1 → β ≠ -1 →
        (Hom.ofIsogeny φ).pointMapHom.ker.map (β : Hom W.toAffine W.toAffine).pointMapHom ≠
          (Hom.ofIsogeny φ).pointMapHom.ker := by
  have hE := endIsInt_of_not_hasGeometricCM hW
  refine ⟨units_eq_one_or_neg_one (endIsInt_of_hom hE (Hom.ofIsogeny_ne_zero φ)), ?_⟩
  intro β h1 h2
  rcases units_eq_one_or_neg_one hE β with h | h
  · exact absurd h h1
  · exact absurd h h2

end Lemma54

/-- **Endpoint: Lemma 5.4(b), non-CM case, for elliptic curves over `ℚ̄`.**
Let `E/ℚ̄` be an elliptic curve without CM, `ℓ` prime, `m ≤ n`. Let `φ : E → E₁` and
`φ' : E → E₂` be isogenies whose kernels `C = ker φ`, `C' = ker φ'` on `ℚ̄`-points have orders
`ℓⁿ` and `ℓᵐ`, with `C` cyclic (so `E₁ = E/C`, `E₂ = E/C'`). If `E₁ ≃ E₂` then `m = n` and
`C' = C`. -/
theorem result [DecidableEq (AlgebraicClosure ℚ)]
    {ℓ n m : ℕ} (hℓ : ℓ.Prime) (hmn : m ≤ n)
    (W : WeierstrassCurve (AlgebraicClosure ℚ)) [W.IsElliptic] (hW : ¬ W.HasGeometricCM)
    {W₁ W₂ : WeierstrassCurve.Affine (AlgebraicClosure ℚ)} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W.toAffine W₁) (φ' : Isogeny W.toAffine W₂)
    (hC : IsAddCyclic (Hom.ofIsogeny φ).pointMapHom.ker)
    (hCcard : Nat.card (Hom.ofIsogeny φ).pointMapHom.ker = ℓ ^ n)
    (hC'card : Nat.card (Hom.ofIsogeny φ').pointMapHom.ker = ℓ ^ m)
    (hiso : ∃ (ι : Hom W₁ W₂) (ι' : Hom W₂ W₁),
      ι'.comp ι = Hom.id W₁ ∧ ι.comp ι' = Hom.id W₂) :
    m = n ∧ (Hom.ofIsogeny φ).pointMapHom.ker = (Hom.ofIsogeny φ').pointMapHom.ker :=
  lemma54b_nonCM hℓ hmn W hW φ φ' hC hCcard hC'card hiso

end Paper60.IndependentWork.NonCMKernels
