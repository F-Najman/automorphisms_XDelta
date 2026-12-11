import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Free

/-! # Scalar extension for the joint eigenspaces in §3

Use the common period matrices over a field containing the selected Hecke and diamond
values. The linear equations for a finite set of generators form a single rectangular
matrix. Finite dimensionality allows one to detect the whole eigenspace with finitely
many of those equations, even when the family of generators is infinite.
-/

namespace Paper60.OldformMultiplicity

open LinearMap Module.End
open scoped Matrix

variable {K L : Type*} [Field K] [Field L]
variable {ι J : Type*} [Fintype ι]

/-- The subspace on which every operator in a family acts by its prescribed scalar. -/
def jointEigenspace (A : J → Matrix ι ι K) (a : J → K) : Submodule K (ι → K) :=
  ⨅ j, eigenspace (A j).mulVecLin (a j)

private theorem finrank_ker_matrix_map [DecidableEq ι] [Algebra K L] {m : Type*} [Fintype m]
    (B : Matrix m ι K) :
    Module.finrank L (ker (B.map (algebraMap K L)).mulVecLin) =
      Module.finrank K (ker B.mulVecLin) := by
  let f := B.mulVecLin
  let b := Algebra.TensorProduct.basis L (Pi.basisFun K ι)
  let c := Algebra.TensorProduct.basis L (Pi.basisFun K m)
  have hB : LinearMap.toMatrix b c (f.baseChange L) = B.map (algebraMap K L) := by
    dsimp [b, c]
    rw [LinearMap.toMatrix_baseChange]
    congr 1
    exact LinearMap.toMatrix_toLin _ _ _
  have hf : (B.map (algebraMap K L)).toLin b c = f.baseChange L := by
    rw [← hB, Matrix.toLin_toMatrix]
  have hker : (ker (f.baseChange L)).map b.equivFun.toLinearMap =
      ker (B.map (algebraMap K L)).mulVecLin := by
    have hcomap : (ker (f.baseChange L)).map b.equivFun.toLinearMap =
        (ker (f.baseChange L)).comap b.equivFun.symm.toLinearMap := by
      simpa only [LinearEquiv.symm_symm] using
        (Submodule.comap_equiv_eq_map_symm b.equivFun.symm (ker (f.baseChange L))).symm
    rw [hcomap]
    ext x
    rw [Submodule.mem_comap, mem_ker, mem_ker, ← hf, Matrix.toLin_apply_eq_zero_iff]
    have hb : (⇑(b.repr (b.equivFun.symm x)) : ι → L) = x := b.equivFun.apply_symm_apply x
    simp only [LinearEquiv.coe_coe, hb]
    simpa using (funext_iff (f := (B.map (algebraMap K L)).mulVec x) (g := 0)).symm
  rw [← hker, LinearEquiv.finrank_map_eq]
  exact (LinearMap.tensorKerEquiv L L f).finrank_eq.symm.trans (Module.finrank_baseChange ..)

private def shiftedSystem [DecidableEq ι] (A : J → Matrix ι ι K) (a : J → K) : Matrix (J × ι) ι K :=
  fun r i ↦ (A r.1 - a r.1 • (1 : Matrix ι ι K)) r.2 i

private theorem jointEigenspace_eq_ker [DecidableEq ι] [Fintype J] (A : J → Matrix ι ι K) (a : J → K) :
    jointEigenspace A a = ker (shiftedSystem A a).mulVecLin := by
  ext v
  simp only [jointEigenspace, Submodule.mem_iInf, mem_eigenspace_iff, mem_ker,
    Matrix.mulVecLin_apply, funext_iff]
  rw [Prod.forall]
  congr! 2 with j i
  change (A j).mulVec v i = (a j • v) i ↔
    (A j - a j • (1 : Matrix ι ι K)).mulVec v i = 0
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- The dimension of a joint eigenspace for finitely many operators is invariant under
extension of the field of definition of the matrices and eigenvalues. -/
theorem finrank_jointEigenspace_map_finite [Algebra K L] [Fintype J]
    (A : J → Matrix ι ι K) (a : J → K) :
    Module.finrank L (jointEigenspace (fun j ↦ (A j).map (algebraMap K L))
      (fun j ↦ algebraMap K L (a j))) = Module.finrank K (jointEigenspace A a) := by
  classical
  rw [jointEigenspace_eq_ker, jointEigenspace_eq_ker]
  have h : shiftedSystem (fun j ↦ (A j).map (algebraMap K L))
      (fun j ↦ algebraMap K L (a j)) = (shiftedSystem A a).map (algebraMap K L) := by
    ext ⟨j, r⟩ i
    simp only [shiftedSystem, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      map_sub, smul_eq_mul, map_mul, Matrix.one_apply]
    split <;> simp
  rw [h, finrank_ker_matrix_map]

private theorem jointEigenspace_restrict_le (A : J → Matrix ι ι K) (a : J → K)
    {s t : Finset J} (hst : s ⊆ t) :
    jointEigenspace (fun j : t ↦ A j) (fun j ↦ a j) ≤
      jointEigenspace (fun j : s ↦ A j) (fun j ↦ a j) := by
  intro v hv
  simp only [jointEigenspace, Submodule.mem_iInf] at hv ⊢
  exact fun j ↦ hv ⟨j, hst j.property⟩

/-- A finite subfamily already cuts out the joint eigenspace. The family of operators
itself may be infinite, as it is for the good-prime Hecke operators. -/
theorem exists_finset_jointEigenspace_eq (A : J → Matrix ι ι K) (a : J → K) :
    ∃ s : Finset J, jointEigenspace (fun j : s ↦ A j) (fun j ↦ a j) = jointEigenspace A a := by
  classical
  let E (s : Finset J) := jointEigenspace (fun j : s ↦ A j) (fun j ↦ a j)
  obtain ⟨_, ⟨s, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range E) ⟨E ∅, ∅, rfl⟩
  refine ⟨s, le_antisymm ?_ ?_⟩
  · intro v hv
    simp only [jointEigenspace, Submodule.mem_iInf]
    intro j
    have hsub : s ⊆ insert j s := Finset.subset_insert j s
    have hEq : E (insert j s) = E s := by
      by_contra hne
      exact hmin _ ⟨insert j s, rfl⟩ (lt_of_le_of_ne (jointEigenspace_restrict_le A a hsub) hne)
    have hEach : ∀ i : ↥(insert j s), v ∈ eigenspace (A i).mulVecLin (a i) := by
      simpa only [E, jointEigenspace, Submodule.mem_iInf] using hEq.symm.le hv
    exact hEach ⟨j, Finset.mem_insert_self _ _⟩
  · intro v hv
    simp only [jointEigenspace, Submodule.mem_iInf] at hv ⊢
    exact fun j ↦ hv j

private theorem jointEigenspace_eq_of_subset (A : J → Matrix ι ι K) (a : J → K)
    {s t : Finset J} (hs : jointEigenspace (fun j : s ↦ A j) (fun j ↦ a j) = jointEigenspace A a)
    (hst : s ⊆ t) :
    jointEigenspace (fun j : t ↦ A j) (fun j ↦ a j) = jointEigenspace A a := by
  refine le_antisymm ((jointEigenspace_restrict_le A a hst).trans hs.le) ?_
  intro v hv
  simp only [jointEigenspace, Submodule.mem_iInf] at hv ⊢
  exact fun j ↦ hv j

/-- Extending scalars preserves the dimension of the joint eigenspace for the full
operator family. One finite subfamily can be used to compute both dimensions. -/
theorem finrank_jointEigenspace_map [Algebra K L] (A : J → Matrix ι ι K) (a : J → K) :
    Module.finrank L (jointEigenspace (fun j ↦ (A j).map (algebraMap K L))
      (fun j ↦ algebraMap K L (a j))) = Module.finrank K (jointEigenspace A a) := by
  classical
  let A' (j : J) := (A j).map (algebraMap K L)
  let a' (j : J) := algebraMap K L (a j)
  obtain ⟨s, hs⟩ := exists_finset_jointEigenspace_eq A a
  obtain ⟨t, ht⟩ := exists_finset_jointEigenspace_eq A' a'
  change Module.finrank L (jointEigenspace A' a') = Module.finrank K (jointEigenspace A a)
  rw [← jointEigenspace_eq_of_subset A' a' ht (Finset.subset_union_right (s₁ := s)),
    ← jointEigenspace_eq_of_subset A a hs (Finset.subset_union_left (s₂ := t))]
  exact finrank_jointEigenspace_map_finite (fun j : ↥(s ∪ t) ↦ A j) (fun j ↦ a j)

/-- Two realizations of the same matrix system and eigenvalues over coefficient fields
have the same joint eigenspace dimension. The two field embeddings are explicit. -/
theorem finrank_jointEigenspace_eq_of_common_field {F : Type*} [Field F]
    (e : K →+* L) (f : K →+* F) (A : J → Matrix ι ι K) (a : J → K) :
    Module.finrank L (jointEigenspace (fun j ↦ (A j).map e) (fun j ↦ e (a j))) =
      Module.finrank F (jointEigenspace (fun j ↦ (A j).map f) (fun j ↦ f (a j))) := by
  let : Algebra K L := e.toAlgebra
  have he := finrank_jointEigenspace_map (L := L) A a
  let : Algebra K F := f.toAlgebra
  have hf := finrank_jointEigenspace_map (L := F) A a
  exact he.trans hf.symm

private theorem finrank_jointEigenspace_eq_of_intertwiner [DecidableEq ι]
    (A B : J → Matrix ι ι K) (a : J → K) (P : Matrix ι ι K) (hP : IsUnit P)
    (h : ∀ j, P * A j = B j * P) :
    Module.finrank K (jointEigenspace A a) = Module.finrank K (jointEigenspace B a) := by
  let e := LinearEquiv.ofBijective P.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hP, Matrix.mulVec_surjective_iff_isUnit.mpr hP⟩
  have he (j : J) (v : ι → K) : e ((A j).mulVec v) = (B j).mulVec (e v) := by
    change P.mulVec ((A j).mulVec v) = (B j).mulVec (P.mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
  have hmap : (jointEigenspace A a).map e.toLinearMap = jointEigenspace B a := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    simp only [jointEigenspace, Submodule.mem_iInf, mem_eigenspace_iff, Matrix.mulVecLin_apply,
      ← he, ← map_smul e, e.injective.eq_iff]
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- The common eigenbasis gives the same multiplicities for the transposed matrices,
using the transpose of the basis matrix to intertwine the dual action. -/
theorem finrank_jointEigenspace_transpose_eq [DecidableEq ι] (A : J → Matrix ι ι K) (a : J → K)
    (P : Matrix ι ι K) (hP : IsUnit P) (d : J → ι → K)
    (h : ∀ j, A j * P = P * Matrix.diagonal (d j)) :
    Module.finrank K (jointEigenspace (fun j ↦ (A j)ᵀ) a) =
      Module.finrank K (jointEigenspace A a) := by
  have hdual (j : J) : Pᵀ * (A j)ᵀ = Matrix.diagonal (d j) * Pᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose] using congrArg Matrix.transpose (h j)
  have hPt : IsUnit Pᵀ := by simpa using hP
  exact (finrank_jointEigenspace_eq_of_intertwiner (fun j ↦ (A j)ᵀ)
    (fun j ↦ Matrix.diagonal (d j)) a Pᵀ hPt hdual).trans
      (finrank_jointEigenspace_eq_of_intertwiner (fun j ↦ Matrix.diagonal (d j)) A a P hP
        (fun j ↦ (h j).symm))

/-- The form of the comparison needed for §3. The period action and its transposed
Tate action can be computed over different fields. Only the period side needs a
simultaneous diagonalization. -/
theorem finrank_jointEigenspace_transpose_eq_of_common_field [DecidableEq ι]
    {F : Type*} [Field F] (e : K →+* L) (f : K →+* F) (A : J → Matrix ι ι K) (a : J → K)
    (P : Matrix ι ι L) (hP : IsUnit P) (d : J → ι → L)
    (h : ∀ j, (A j).map e * P = P * Matrix.diagonal (d j)) :
    Module.finrank F (jointEigenspace (fun j ↦ ((A j).map f)ᵀ) (fun j ↦ f (a j))) =
      Module.finrank L (jointEigenspace (fun j ↦ (A j).map e) (fun j ↦ e (a j))) := by
  calc
    _ = Module.finrank L (jointEigenspace (fun j ↦ ((A j).map e)ᵀ) (fun j ↦ e (a j))) :=
      finrank_jointEigenspace_eq_of_common_field f e (fun j ↦ (A j)ᵀ) a
    _ = _ := finrank_jointEigenspace_transpose_eq _ _ P hP d h

private theorem finrank_jointEigenspace_diagonal [DecidableEq ι] (d : J → ι → K) (a : J → K) :
    Module.finrank K (jointEigenspace (fun j ↦ Matrix.diagonal (d j)) a) =
      Nat.card {i // ∀ j, d j i = a j} := by
  classical
  let E := jointEigenspace (fun j ↦ Matrix.diagonal (d j)) a
  let S := {i // ∀ j, d j i = a j}
  let restrict : E →ₗ[K] (S → K) :=
    { toFun := fun v i ↦ v.val i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsupport (v : ι → K) : v ∈ E ↔ ∀ i, (¬ ∀ j, d j i = a j) → v i = 0 := by
    simp only [E, jointEigenspace, Submodule.mem_iInf, mem_eigenspace_iff,
      Matrix.mulVecLin_apply, funext_iff, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h i hi
      by_contra hv
      exact hi fun j ↦ mul_right_cancel₀ hv (h j i)
    · intro h j i
      by_cases hi : ∀ q, d q i = a q
      · rw [hi j]
      · rw [h i hi, mul_zero, mul_zero]
  have hrestrict : Function.Bijective restrict := by
    constructor
    · intro v w h
      apply Subtype.ext
      funext i
      by_cases hi : ∀ j, d j i = a j
      · exact congrFun h (⟨i, hi⟩ : S)
      · rw [(hsupport v).mp v.property i hi, (hsupport w).mp w.property i hi]
    · intro v
      let w (i : ι) := if hi : ∀ j, d j i = a j then v ⟨i, hi⟩ else 0
      refine ⟨⟨w, (hsupport w).mpr (fun i hi ↦ dite_eq_right hi)⟩, ?_⟩
      funext i
      exact dite_eq_left i.property
  let : Fintype S := Fintype.ofFinite S
  exact (LinearEquiv.ofBijective restrict hrestrict).finrank_eq.trans (by
    rw [Module.finrank_pi, Nat.card_eq_fintype_card])

/-- The arithmetic multiplicity equals the number of basis vectors on the period side
with the prescribed packet. Repeated packets are counted with their multiplicity. -/
theorem finrank_jointEigenspace_transpose_eq_card [DecidableEq ι]
    {F : Type*} [Field F] (e : K →+* L) (f : K →+* F) (A : J → Matrix ι ι K) (a : J → K)
    (P : Matrix ι ι L) (hP : IsUnit P) (d : J → ι → L)
    (h : ∀ j, (A j).map e * P = P * Matrix.diagonal (d j)) :
    Module.finrank F (jointEigenspace (fun j ↦ ((A j).map f)ᵀ) (fun j ↦ f (a j))) =
      Nat.card {i // ∀ j, d j i = e (a j)} := by
  rw [finrank_jointEigenspace_transpose_eq_of_common_field e f A a P hP d h,
    ← finrank_jointEigenspace_eq_of_intertwiner (fun j ↦ Matrix.diagonal (d j))
      (fun j ↦ (A j).map e) (fun j ↦ e (a j)) P hP (fun j ↦ (h j).symm),
    finrank_jointEigenspace_diagonal]

omit [Field L] in
/-- A packet which singles out one primitive form in a doubled degeneracy basis
has two occurrences for each degeneracy index of that form. -/
theorem card_twice_oldforms {I : Type*} (D : I → Type*)
    (packet : J → I → L) (a : J → L) (g : I)
    (hg : ∀ i, (∀ j, packet j i = a j) ↔ i = g) :
    Nat.card {x : Fin 2 × (Σ i, D i) // ∀ j, packet j x.2.1 = a j} =
      2 * Nat.card (D g) := by
  let indices := {x : Fin 2 × (Σ i, D i) // ∀ j, packet j x.2.1 = a j}
  let equiv : indices ≃ Fin 2 × D g :=
    { toFun := fun x ↦ (x.val.1, (hg x.val.2.1).mp x.property ▸ x.val.2.2)
      invFun := fun x ↦ ⟨(x.1, ⟨g, x.2⟩), (hg g).mpr rfl⟩
      left_inv := by
        rintro ⟨⟨b, i, d⟩, hi⟩
        have hig := (hg i).mp hi
        subst i
        rfl
      right_inv := by
        rintro ⟨b, d⟩
        rfl }
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fin]

/-- If the period basis consists of two copies of the oldform basis, and the prescribed
packet selects exactly one primitive form, the Tate eigenspace has twice the number
of its degeneracy indices. For oldforms these indices are the divisors of the level ratio. -/
theorem finrank_jointEigenspace_transpose_eq_twice_oldforms {F I : Type*} [Field F] [Fintype I]
    (D : I → Type*) [∀ i, Fintype (D i)] [DecidableEq I] [∀ i, DecidableEq (D i)]
    (e : K →+* L) (f : K →+* F)
    (A : J → Matrix (Fin 2 × (Σ i, D i)) (Fin 2 × (Σ i, D i)) K) (a : J → K)
    (P : Matrix (Fin 2 × (Σ i, D i)) (Fin 2 × (Σ i, D i)) L) (hP : IsUnit P)
    (packet : J → I → L) (g : I)
    (h : ∀ j, (A j).map e * P = P * Matrix.diagonal (fun x ↦ packet j x.2.1))
    (hg : ∀ i, (∀ j, packet j i = e (a j)) ↔ i = g) :
    Module.finrank F (jointEigenspace (fun j ↦ ((A j).map f)ᵀ) (fun j ↦ f (a j))) =
      2 * Nat.card (D g) := by
  rw [finrank_jointEigenspace_transpose_eq_card e f A a P hP _ h]
  exact card_twice_oldforms D packet (fun j ↦ e (a j)) g hg

/-- The arithmetic and complex matrix systems may be defined over a common domain,
such as the ring generated by a primitive form's good eigenvalues. -/
theorem finrank_jointEigenspace_transpose_eq_card_of_domain [DecidableEq ι]
    {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    (e : R →+* L) (f : R →+* F) (he_inj : Function.Injective e) (hf_inj : Function.Injective f)
    (A : J → Matrix ι ι R) (a : J → R)
    (P : Matrix ι ι L) (hP : IsUnit P) (d : J → ι → L)
    (h : ∀ j, (A j).map e * P = P * Matrix.diagonal (d j)) :
    Module.finrank F (jointEigenspace (fun j ↦ ((A j).map f)ᵀ) (fun j ↦ f (a j))) =
      Nat.card {i // ∀ j, d j i = e (a j)} := by
  let e' : FractionRing R →+* L := IsFractionRing.lift he_inj
  let f' : FractionRing R →+* F := IsFractionRing.lift hf_inj
  have he (r : R) : e' (algebraMap R (FractionRing R) r) = e r :=
    IsFractionRing.lift_algebraMap he_inj r
  have hf (r : R) : f' (algebraMap R (FractionRing R) r) = f r :=
    IsFractionRing.lift_algebraMap hf_inj r
  have hmap (j : J) : ((A j).map (algebraMap R (FractionRing R))).map e' = (A j).map e := by
    ext i k
    exact he (A j i k)
  have hmap' (j : J) : ((A j).map (algebraMap R (FractionRing R))).map f' = (A j).map f := by
    ext i k
    exact hf (A j i k)
  have hA' : (fun j ↦ (((A j).map (algebraMap R (FractionRing R))).map f')ᵀ) =
      (fun j ↦ ((A j).map f)ᵀ) := funext fun j ↦ congrArg Matrix.transpose (hmap' j)
  have ha' : (fun j ↦ f' (algebraMap R (FractionRing R) (a j))) = (fun j ↦ f (a j)) :=
    funext fun j ↦ hf (a j)
  have hh (j : J) : ((A j).map (algebraMap R (FractionRing R))).map e' * P =
      P * Matrix.diagonal (d j) := by rw [hmap]; exact h j
  have hm := finrank_jointEigenspace_transpose_eq_card e' f'
    (fun j ↦ (A j).map (algebraMap R (FractionRing R))) (fun j ↦ algebraMap R _ (a j))
    P hP d hh
  rw [hA', ha'] at hm
  have haC : (fun j ↦ e' (algebraMap R (FractionRing R) (a j))) = (fun j ↦ e (a j)) :=
    funext fun j ↦ he (a j)
  change _ = Nat.card {i // ∀ j, d j i = (fun j ↦ e' (algebraMap R (FractionRing R) (a j))) j} at hm
  rw [haC] at hm
  exact hm

/-- The basis of complex eigenvectors can use its own index type, independently of
how integral period coordinates are indexed. -/
theorem finrank_jointEigenspace_transpose_eq_card_of_basis [DecidableEq ι]
    {R F σ : Type*} [CommRing R] [IsDomain R] [Field F] [Fintype σ]
    (e : R →+* L) (f : R →+* F) (he_inj : Function.Injective e) (hf_inj : Function.Injective f)
    (A : J → Matrix ι ι R) (a : J → R) (b : Module.Basis σ L (ι → L)) (d : J → σ → L)
    (h : ∀ j i, ((A j).map e).mulVec (b i) = d j i • b i) :
    Module.finrank F (jointEigenspace (fun j ↦ ((A j).map f)ᵀ) (fun j ↦ f (a j))) =
      Nat.card {i // ∀ j, d j i = e (a j)} := by
  let std := Pi.basisFun L ι
  let index := b.indexEquiv std
  let b' := b.reindex index
  let P := std.toMatrix b'
  have : Invertible P := std.invertibleToMatrix b'
  have hP (i i' : ι) : P i i' = b (index.symm i') i := by
    simp [P, std, b', Module.Basis.toMatrix_apply]
  have hdiag (j : J) : (A j).map e * P = P * Matrix.diagonal (fun i ↦ d j (index.symm i)) := by
    ext i i'
    rw [Matrix.mul_diagonal, hP]
    simp only [Matrix.mul_apply, hP]
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrFun (h j (index.symm i')) i
  rw [finrank_jointEigenspace_transpose_eq_card_of_domain e f he_inj hf_inj A a P
    (isUnit_of_invertible P) _ hdiag]
  exact Nat.card_congr (index.symm.subtypeEquiv (fun _ ↦ Iff.rfl))

/-- A nonzero simultaneous eigenvector has a nonzero coordinate in a basis vector
with the same eigenvalues. -/
theorem exists_basis_index_of_eigenvector {V σ : Type*}
    [AddCommGroup V] [Module K V] (b : Module.Basis σ K V)
    (A : J → Module.End K V) (d : J → σ → K)
    (h : ∀ j i, A j (b i) = d j i • b i)
    {v : V} (hv : v ≠ 0) (a : J → K) (ha : ∀ j, A j v = a j • v) :
    ∃ i, ∀ j, d j i = a j := by
  classical
  have hr : b.repr v ≠ 0 := by
    intro he
    apply hv
    exact b.repr.injective (he.trans b.repr.map_zero.symm)
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra! hzero
    exact hr (Finsupp.ext (fun i ↦ by simpa only [Finsupp.zero_apply] using hzero i))
  refine ⟨i, fun j ↦ ?_⟩
  have hc : (b.coord i).comp (A j) = d j i • b.coord i := by
    apply b.ext
    intro i'
    rw [LinearMap.comp_apply, h, map_smul]
    obtain rfl | hne := eq_or_ne i' i
    · rfl
    · simp [hne]
  have he := LinearMap.congr_fun hc v
  rw [LinearMap.comp_apply, ha j, map_smul, LinearMap.smul_apply] at he
  exact mul_right_cancel₀ hi he.symm

/-- The same count starts from a common coefficient ring. In the Hecke application,
the period matrices are integral and the eigenvalues lie in the ring of the selected
primitive form's packet. Both embeddings extend to its fraction field. -/
theorem finrank_jointEigenspace_transpose_eq_twice_oldforms_of_domain
    {R F I : Type*} [CommRing R] [IsDomain R] [Field F] [Fintype I]
    (D : I → Type*) [∀ i, Fintype (D i)] [DecidableEq I] [∀ i, DecidableEq (D i)]
    (e : R →+* L) (f : R →+* F) (he_inj : Function.Injective e) (hf_inj : Function.Injective f)
    (A : J → Matrix (Fin 2 × (Σ i, D i)) (Fin 2 × (Σ i, D i)) R) (a : J → R)
    (P : Matrix (Fin 2 × (Σ i, D i)) (Fin 2 × (Σ i, D i)) L) (hP : IsUnit P)
    (packet : J → I → L) (g : I)
    (h : ∀ j, (A j).map e * P = P * Matrix.diagonal (fun x ↦ packet j x.2.1))
    (hg : ∀ i, (∀ j, packet j i = e (a j)) ↔ i = g) :
    Module.finrank F (jointEigenspace (fun j ↦ ((A j).map f)ᵀ) (fun j ↦ f (a j))) =
      2 * Nat.card (D g) := by
  rw [finrank_jointEigenspace_transpose_eq_card_of_domain e f he_inj hf_inj A a P hP _ h]
  exact card_twice_oldforms D packet (fun j ↦ e (a j)) g hg

end Paper60.OldformMultiplicity
