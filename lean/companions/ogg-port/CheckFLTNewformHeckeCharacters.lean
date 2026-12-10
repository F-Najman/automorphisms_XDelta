import Theorems.Thm_CuspForm_exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
import Theorems.Thm_CuspForm_heckeTLinH_heckeULinH_diamondLinH_comm
import Theorems.Thm_ModularCurve_nonempty_basis_fin_two_rationalTateModule_jH

set_option autoImplicit false

namespace Paper60.OggHecke

private theorem exists_factor_through_packet
    {R C K I : Type*} [CommRing R] [CommRing C] [Field K] [Fintype I]
    (χ : R →+* K) (φ : I → R →+* C)
    (hrel : ∀ x : R, (∀ i, φ i x = 0) → χ x = 0) :
    ∃ (i : I) (ι : (φ i).range →+* K), ι.comp (φ i).rangeRestrict = χ := by
  classical
  suffices h : ∃ i, RingHom.ker (φ i).rangeRestrict ≤ RingHom.ker χ by
    obtain ⟨i, hi⟩ := h
    let ev := (φ i).rangeRestrict
    exact ⟨i, ev.liftOfSurjective (φ i).rangeRestrict_surjective ⟨χ, hi⟩,
      ev.liftOfSurjective_comp (φ i).rangeRestrict_surjective ⟨χ, hi⟩⟩
  by_contra h
  have hw (i : I) : ∃ x : R, φ i x = 0 ∧ χ x ≠ 0 := by
    by_contra! hn
    apply h
    refine ⟨i, fun x hx => RingHom.mem_ker.mpr (hn x ?_)⟩
    exact congrArg Subtype.val (RingHom.mem_ker.mp hx)
  choose x hx hx' using hw
  have hzero : χ (∏ i, x i) = 0 := hrel _ fun i => by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hx i)
  rw [map_prod] at hzero
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => hx' i) hzero

private theorem eval_smul_of_apply_X
    {J K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (F : MvPolynomial J ℤ →+* Module.End K V) (a : J → K) (v : V)
    (hX : ∀ j, F (MvPolynomial.X j) v = a j • v) (f : MvPolynomial J ℤ) :
    F f v = MvPolynomial.eval₂Hom (Int.castRingHom K) a f • v := by
  induction f using MvPolynomial.induction_on with
  | C n =>
    rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast, map_intCast,
      intCast_apply_eq_smul, Int.cast_smul_eq_zsmul]
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply, hf, hg, map_add, add_smul]
  | mul_X f j hf =>
    rw [map_mul, mul_apply_eq_comp, hX, map_smul, hf, map_mul, MvPolynomial.eval₂Hom_X', smul_smul,
      mul_comm]

open scoped IsMulCommutative in
private noncomputable def evalOperators {J A : Type*} [Ring A]
    (op : J → A) (hcomm : ∀ i j, Commute (op i) (op j)) : MvPolynomial J ℤ →+* A := by
  let B := Algebra.adjoin ℤ (Set.range op)
  haveI : IsMulCommutative B := Algebra.isMulCommutative_adjoin ℤ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hcomm i j)
  let g (j : J) : B := ⟨op j, Algebra.subset_adjoin (Set.mem_range_self j)⟩
  exact B.val.toRingHom.comp (MvPolynomial.aeval g).toRingHom

@[simp]
private theorem evalOperators_X {J A : Type*} [Ring A]
    (op : J → A) (hcomm : ∀ i j, Commute (op i) (op j)) (j : J) :
    evalOperators op hcomm (MvPolynomial.X j) = op j := by
  unfold evalOperators
  simp

private theorem polynomial_comp_eq_of_X {J A : Type*} [Ring A]
    {f g : MvPolynomial J ℤ →+* A}
    (hX : ∀ j, f (MvPolynomial.X j) = g (MvPolynomial.X j)) : f = g := by
  apply MvPolynomial.ringHom_ext _ hX
  intro n
  rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast, map_intCast]

private theorem polynomial_intertwines {J R S V W : Type*} [Semiring R] [Semiring S]
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module S W]
    (F : MvPolynomial J ℤ →+* Module.End R V)
    (G : MvPolynomial J ℤ →+* Module.End S W)
    (e : V →+ W)
    (hX : ∀ j v, e (F (MvPolynomial.X j) v) = G (MvPolynomial.X j) (e v))
    (f : MvPolynomial J ℤ) (v : V) : e (F f v) = G f (e v) := by
  induction f using MvPolynomial.induction_on generalizing v with
  | C n =>
    rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast, map_intCast,
      intCast_apply_eq_smul, intCast_apply_eq_smul, map_zsmul]
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply, map_add, hf, hg, map_add, LinearMap.add_apply]
  | mul_X f j hf =>
    rw [map_mul, mul_apply_eq_comp, hf, hX, map_mul, mul_apply_eq_comp]

private theorem map_aeval_int {A B : Type*} [Ring A] [Ring B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (a : A) (q : Polynomial ℤ) :
    f (Polynomial.aeval a q) = Polynomial.aeval (f a) q := by
  let f' : A →ₐ[ℤ] B := { f with
    commutes' := fun n => by
      change f (algebraMap ℤ A n) = algebraMap ℤ B n
      rw [eq_intCast, eq_intCast, map_intCast] }
  exact (Polynomial.aeval_algHom_apply f' a q).symm

open ModularFormClass

/-- The good-prime Hecke and unit diamond operators with primes in `S` omitted. -/
abbrev GoodHeckeGen (M : ℕ) (S : Set ℕ) :=
  {ℓ : ℕ // ℓ.Prime ∧ ¬ ℓ ∣ M ∧ ℓ ∉ S} ⊕ (ZMod M)ˣ

noncomputable section

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)

def cuspHeckeGenerator : GoodHeckeGen M S → Module.End ℂ (CuspForm (CohCarrier.GammaH M H) 2)
  | .inl ℓ =>
    letI : NeZero ℓ.val := ⟨ℓ.property.1.ne_zero⟩
    CuspForm.heckeTLinH 2 ℓ.property.1 ℓ.property.2.1
  | .inr d => CuspForm.diamondLinH 2 d

/-- Evaluate an integral polynomial in the classical good-prime and diamond operators. -/
def cuspHeckeEval : MvPolynomial (GoodHeckeGen M S) ℤ →+*
    Module.End ℂ (CuspForm (CohCarrier.GammaH M H) 2) := by
  have hcomm := CuspForm.heckeTLinH_heckeULinH_diamondLinH_comm M H 2
  refine evalOperators (cuspHeckeGenerator M H S) (fun a b => ?_)
  apply LinearMap.ext
  intro f
  rcases a with ⟨ℓ, hℓ, hℓM, hℓS⟩ | a <;>
    rcases b with ⟨q, hq, hqM, hqS⟩ | b
  · exact hcomm.1 ℓ q hℓ hℓM hq hqM f
  · exact hcomm.2.2.1 ℓ hℓ hℓM b f
  · exact (hcomm.2.2.1 q hq hqM a f).symm
  · exact hcomm.2.2.2.2 a b f

@[simp]
theorem cuspHeckeEval_X (j : GoodHeckeGen M S) :
    cuspHeckeEval M H S (MvPolynomial.X j) = cuspHeckeGenerator M H S j := by
  unfold cuspHeckeEval
  exact evalOperators_X _ _ j

/-- The classical eigenvalues at the marked good primes and diamond units. -/
def primitivePacket {L : ℕ} (hL : L ∣ M) (ε : DirichletCharacter ℂ L)
    (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2) : GoodHeckeGen M S → ℂ
  | .inl ℓ => qCoeff g ℓ
  | .inr u => DirichletCharacter.changeLevel hL ε (u : ZMod M)

/-- A character respecting all the relations on cusp forms factors through the
coefficient ring of a normalized primitive form of level dividing `M`. -/
theorem exists_primitiveForm_of_heckeCharacter {K : Type*} [Field K]
    (χ : MvPolynomial (GoodHeckeGen M S) ℤ →+* K)
    (hrel : ∀ f, cuspHeckeEval M H S f = 0 → χ f = 0) :
    ∃ (L : ℕ) (hL : L ∣ M) (ε : DirichletCharacter ℂ L)
      (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2),
      CuspForm.IsPrimitiveForm ε g ∧
      (∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1) ∧
      let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)
      ∃ ι : ev.range →+* K, ι.comp ev.rangeRestrict = χ := by
  classical
  obtain ⟨n, L, hL, ε, g, G, hprim, hsep, htriv, hdeg, hli, hspan, hT, hD, hU⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply M H 2
  let ev (i : Fin n) := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (hL i) (ε i) (g i))
  obtain ⟨i, ι, hι⟩ := exists_factor_through_packet χ ev (by
    intro f hf
    apply hrel f
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨⟨i, d⟩, rfl⟩
    have hd := (Nat.mem_divisors.mp d.property).1
    have he := eval_smul_of_apply_X (cuspHeckeEval M H S)
      (primitivePacket M S (hL i) (ε i) (g i)) (G i d) (by
        intro j
        rw [cuspHeckeEval_X]
        rcases j with ℓ | u
        · exact hT ℓ ℓ.property.1 ℓ.property.2.1 i d hd
        · exact hD u i d hd) f
    change cuspHeckeEval M H S f (G i d) = 0
    rw [he, show MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
      (primitivePacket M S (hL i) (ε i) (g i)) f = 0 from hf i, zero_smul])
  exact ⟨L i, hL i, ε i, g i, hprim i, htriv i, ι, hι⟩

namespace TateComparison

open CohCarrier ModularCurve
open P2MW.S_ModularCurve_nonempty_basis_fin_two_rationalTateModule_jH.RTJH
open scoped TensorProduct

/-- Regard a good Hecke or diamond generator as a generator of FLT's full algebra. -/
def toGen : GoodHeckeGen M S → CohCarrier.Gen M S
  | .inl ℓ => .T ℓ ℓ.property.1 ℓ.property.2.2 ℓ.property.2.1
  | .inr u => .dia u

variable (p : ℕ) [Fact p.Prime]

/-- The full rational Hecke algebra acting on the Tate module of `JH M H`. -/
abbrev TateHeckeAlgebra := Algebra.adjoin ℚ_[p]
  (Set.range fun g : CohCarrier.Gen M S => (tateGenOpH M H S p g).baseChange ℚ_[p])

/-- The class of a good Hecke or diamond operator in the full rational Tate algebra. -/
def tateHeckeGenerator (j : GoodHeckeGen M S) : TateHeckeAlgebra M H S p :=
  ⟨(tateGenOpH M H S p (toGen M S j)).baseChange ℚ_[p],
    Algebra.subset_adjoin (Set.mem_range_self (toGen M S j))⟩

private theorem exists_tateHeckeEval_and_annihilators (hin : HeckeDiamondInputsHAll M H) :
    ∃ F : MvPolynomial (GoodHeckeGen M S) ℤ →+* TateHeckeAlgebra M H S p,
      (∀ j, F (MvPolynomial.X j) = tateHeckeGenerator M H S p j) ∧
      (∀ f, F f = 0 ↔ cuspHeckeEval M H S f = 0) ∧
      ∀ j, ∃ q : Polynomial ℤ, q.Monic ∧
        Polynomial.aeval (tateHeckeGenerator M H S p j) q = 0 ∧
        Polynomial.aeval (cuspHeckeGenerator M H S j) q = 0 := by
  classical
  let := finiteIndex_GammaH M H
  let V := TateModule p (JH M H)
  let : Module.Finite ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  let : Module.Free ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH M p H).2
  obtain ⟨n, b, hb⟩ := Period.exists_basis_parabolicHoms_of_isAddTorsionFree (GammaH M H)
  obtain ⟨bp, hbp⟩ := hb ℤ_[p]
  obtain ⟨bc, hbc⟩ := hb ℂ
  obtain ⟨φ, hφ, hφsurj, hφinj⟩ := exists_heckeEquivariant_parabolicHoms_to_dual_tateModule_jH M p H S hin
  let Eₚ := E M H p V φ hφsurj hφinj bp
  let index (j : GoodHeckeGen M S) := idx M S (toGen M S j)
  let mat (j : GoodHeckeGen M S) := Mint b S (index j)
  let Fℤ := evalOperators mat (fun i j => Mint_comm b S (index i) (index j))
  let Fpar := evalOperators (fun j => TparI M H S ℂ (index j))
    (fun i j => by
      change _ * _ = _ * _
      exact TparI_comm M H ℂ S (index i) (index j))
  have hC : (LinearMap.toMatrixAlgEquiv bc).toRingEquiv.toRingHom.comp Fpar =
      (Int.castRingHom ℂ).mapMatrix.comp Fℤ := by
    apply polynomial_comp_eq_of_X
    intro j
    rw [RingHom.comp_apply, RingHom.comp_apply,
      show Fpar (MvPolynomial.X j) = TparI M H S ℂ (index j) from evalOperators_X _ _ j,
      show Fℤ (MvPolynomial.X j) = mat j from evalOperators_X _ _ j]
    exact toMatrix_TparI b bc hbc S (index j)
  obtain ⟨J, ES, hJ, hES, hinj, hrange, hT, hU, hD⟩ := CohCarrier.exists_eichlerShimura_H1_gammaH M H
  let ec₀ : (CuspForm (GammaH M H) 2 × CuspForm (GammaH M H) 2) →ₗ[ℂ] ↥(parR M H ℂ) :=
    ES.codRestrict _ (fun x => by
      change ES x ∈ Period.parabolicHoms ℂ (GammaH M H) ℂ
      rw [← hrange]
      exact LinearMap.mem_range_self ES x)
  have ec_inj : Function.Injective ec₀ := fun x y h => hinj (congrArg Subtype.val h)
  have ec_surj : Function.Surjective ec₀ := by
    intro x
    have hx : (x : CohCarrier.H1 M H ℂ) ∈ LinearMap.range ES := hrange.symm ▸ x.property
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩
  let diag : Module.End ℂ (CuspForm (GammaH M H) 2) →+*
      Module.End ℂ (CuspForm (GammaH M H) 2 × CuspForm (GammaH M H) 2) := {
    toFun := fun f => LinearMap.prodMap f f
    map_zero' := by apply LinearMap.ext; intro x; rfl
    map_one' := by apply LinearMap.ext; intro x; rfl
    map_add' := fun f g => by apply LinearMap.ext; intro x; rfl
    map_mul' := fun f g => by apply LinearMap.ext; intro x; rfl }
  have hintertwine (f : MvPolynomial (GoodHeckeGen M S) ℤ)
      (x : CuspForm (GammaH M H) 2 × CuspForm (GammaH M H) 2) :
      ec₀ (diag (cuspHeckeEval M H S f) x) = Fpar f (ec₀ x) :=
    polynomial_intertwines (diag.comp (cuspHeckeEval M H S)) Fpar ec₀.toAddMonoidHom (by
      intro j x
      simp only [RingHom.comp_apply, cuspHeckeEval_X, Fpar, evalOperators_X]
      apply Subtype.ext
      rcases j with ℓ | u
      · have : NeZero ℓ.val := ⟨ℓ.property.1.ne_zero⟩
        exact hT ℓ ℓ.property.1 ℓ.property.2.1 x.1 x.2
      · exact hD u x.1 x.2) f x
  have hpar (f : MvPolynomial (GoodHeckeGen M S) ℤ) : Fpar f = 0 ↔ cuspHeckeEval M H S f = 0 := by
    constructor
    · intro hz
      apply LinearMap.ext
      intro x
      have hx := hintertwine f (x, x)
      rw [hz, LinearMap.zero_apply, ← map_zero ec₀] at hx
      exact congrArg Prod.fst (ec_inj hx)
    · intro hz
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := ec_surj y
      rw [← hintertwine, hz, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  let Fℤop := Fℤ.toOpposite (fun x y => by
    change Fℤ x * Fℤ y = Fℤ y * Fℤ x
    rw [← map_mul, ← map_mul, mul_comm])
  let Fₚmat := (Int.castRingHom ℚ_[p]).mapMatrix.comp
    ((Matrix.transposeRingEquiv (Fin n) ℤ).symm.toRingHom.comp Fℤop)
  let Fₚ := Eₚ.conjRingEquiv.symm.toRingHom.comp
    (Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp Fₚmat)
  have hFp (j : GoodHeckeGen M S) : Fₚ (MvPolynomial.X j) =
      (tateGenOpH M H S p (toGen M S j)).baseChange ℚ_[p] := by
    apply Eₚ.conjRingEquiv.injective
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := Eₚ.surjective v
    have he := E_equivariant M H S p V (tateGenOpH M H S p) φ hφ hφsurj hφinj b bp hbp
      (toGen M S j) v
    have hconj : Eₚ.conjRingEquiv (Fₚ (MvPolynomial.X j)) =
        Matrix.toLinAlgEquiv' (Fₚmat (MvPolynomial.X j)) := Eₚ.conjRingEquiv.apply_symm_apply _
    rw [hconj]
    change (Fₚmat (MvPolynomial.X j)).mulVec (Eₚ v) =
      Eₚ (((tateGenOpH M H S p (toGen M S j)).baseChange ℚ_[p]) (Eₚ.symm (Eₚ v)))
    rw [LinearEquiv.symm_apply_apply]
    rw [he]
    congr 1
    change ((Fℤ (MvPolynomial.X j)).transpose).map (Int.cast : ℤ → ℚ_[p]) =
      ((mat j).transpose).map (Int.cast : ℤ → ℚ_[p])
    rw [show Fℤ (MvPolynomial.X j) = mat j from evalOperators_X _ _ _]
  have hmem (f : MvPolynomial (GoodHeckeGen M S) ℤ) : Fₚ f ∈ TateHeckeAlgebra M H S p := by
    induction f using MvPolynomial.induction_on with
    | C n =>
      rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast]
      exact (TateHeckeAlgebra M H S p).intCast_mem n
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f j hf =>
      rw [map_mul, hFp]
      exact mul_mem hf (tateHeckeGenerator M H S p j).property
  let F : MvPolynomial (GoodHeckeGen M S) ℤ →+* TateHeckeAlgebra M H S p := {
    toFun := fun f => ⟨Fₚ f, hmem f⟩
    map_zero' := Subtype.ext (map_zero Fₚ)
    map_one' := Subtype.ext (map_one Fₚ)
    map_add' := fun f g => Subtype.ext (map_add Fₚ f g)
    map_mul' := fun f g => Subtype.ext (map_mul Fₚ f g) }
  have hF (j : GoodHeckeGen M S) : F (MvPolynomial.X j) = tateHeckeGenerator M H S p j :=
    Subtype.ext (hFp j)
  have hcastC : Function.Injective ((Int.castRingHom ℂ).mapMatrix : Matrix (Fin n) (Fin n) ℤ →+* _) :=
    Matrix.map_injective Int.cast_injective
  have hcastP : Function.Injective ((Int.castRingHom ℚ_[p]).mapMatrix : Matrix (Fin n) (Fin n) ℤ →+* _) :=
    Matrix.map_injective Int.cast_injective
  have hc (f : MvPolynomial (GoodHeckeGen M S) ℤ) : Fpar f = 0 ↔ Fℤ f = 0 := by
    rw [← (LinearMap.toMatrixAlgEquiv bc).injective.eq_iff, map_zero]
    change ((LinearMap.toMatrixAlgEquiv bc).toRingEquiv.toRingHom.comp Fpar) f = 0 ↔ _
    rw [hC, RingHom.comp_apply, ← map_zero ((Int.castRingHom ℂ).mapMatrix), hcastC.eq_iff]
  have hzero (f : MvPolynomial (GoodHeckeGen M S) ℤ) : F f = 0 ↔ cuspHeckeEval M H S f = 0 := by
    have hℤop : Fℤop f = 0 ↔ Fℤ f = 0 := MulOpposite.op_injective.eq_iff
    have hp : Fₚmat f = 0 ↔ Fℤ f = 0 := by
      let tr := (Matrix.transposeRingEquiv (Fin n) ℤ).symm
      calc
        Fₚmat f = 0 ↔ tr (Fℤop f) = 0 := by
          simpa only [Fₚmat, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, tr, map_zero] using
            (hcastP.eq_iff (a := tr (Fℤop f)) (b := 0))
        _ ↔ Fℤop f = 0 := by
          simpa only [map_zero] using
            (tr.injective.eq_iff (a := Fℤop f) (b := 0))
        _ ↔ Fℤ f = 0 := hℤop
    rw [← (show Function.Injective (Subtype.val : ↥(TateHeckeAlgebra M H S p) → _) from
      Subtype.val_injective).eq_iff]
    change Fₚ f = 0 ↔ _
    rw [← hpar, hc, ← hp]
    change Eₚ.conjRingEquiv.symm (Matrix.toLinAlgEquiv' (Fₚmat f)) = 0 ↔ Fₚmat f = 0
    rw [← map_zero Eₚ.conjRingEquiv.symm, Eₚ.conjRingEquiv.symm.injective.eq_iff,
      ← map_zero Matrix.toLinAlgEquiv', Matrix.toLinAlgEquiv'.injective.eq_iff]
  refine ⟨F, hF, hzero, fun j => ?_⟩
  let q := (mat j).charpoly
  let f : MvPolynomial (GoodHeckeGen M S) ℤ := Polynomial.aeval (MvPolynomial.X j) q
  have hmat : Fℤ f = 0 := by
    change Fℤ (Polynomial.aeval (MvPolynomial.X j) q) = 0
    rw [map_aeval_int Fℤ (MvPolynomial.X j) q, show Fℤ (MvPolynomial.X j) = mat j from evalOperators_X _ _ j]
    exact Matrix.aeval_self_charpoly (mat j)
  have hcomplex : cuspHeckeEval M H S f = 0 := (hpar f).mp ((hc f).mpr hmat)
  refine ⟨q, Matrix.charpoly_monic (mat j), ?_, ?_⟩
  · have h := (hzero f).mpr hcomplex
    change F (Polynomial.aeval (MvPolynomial.X j) q) = 0 at h
    rwa [map_aeval_int (A := MvPolynomial (GoodHeckeGen M S) ℤ)
      (B := TateHeckeAlgebra M H S p) F (MvPolynomial.X j) q, hF] at h
  · change cuspHeckeEval M H S (Polynomial.aeval (MvPolynomial.X j) q) = 0 at hcomplex
    rwa [map_aeval_int (cuspHeckeEval M H S) (MvPolynomial.X j) q, cuspHeckeEval_X] at hcomplex

/-- The integral polynomial relations among the good Hecke and diamond operators on
`JH M H` agree with those on the complex cusp forms of `GammaH M H`. -/
theorem exists_tateHeckeEval (hin : HeckeDiamondInputsHAll M H) :
    ∃ F : MvPolynomial (GoodHeckeGen M S) ℤ →+* TateHeckeAlgebra M H S p,
      (∀ j, F (MvPolynomial.X j) = tateHeckeGenerator M H S p j) ∧
      ∀ f, F f = 0 ↔ cuspHeckeEval M H S f = 0 := by
  obtain ⟨F, hF, hzero, _⟩ := exists_tateHeckeEval_and_annihilators M H S p hin
  exact ⟨F, hF, hzero⟩

/-- Each good Hecke or diamond generator has a common monic annihilator over `ℤ`
on the rational Tate module and on the complex cusp forms. -/
theorem exists_monic_annihilating_polynomial (hin : HeckeDiamondInputsHAll M H)
    (j : GoodHeckeGen M S) : ∃ q : Polynomial ℤ, q.Monic ∧
      Polynomial.aeval (tateHeckeGenerator M H S p j) q = 0 ∧
      Polynomial.aeval (cuspHeckeGenerator M H S j) q = 0 := by
  obtain ⟨_, _, _, hann⟩ := exists_tateHeckeEval_and_annihilators M H S p hin
  exact hann j

/-- An integral polynomial annihilates a good Hecke or diamond operator on the rational
Tate module exactly when it annihilates the corresponding complex cusp operator. -/
theorem aeval_tateHeckeGenerator_eq_zero_iff (hin : HeckeDiamondInputsHAll M H)
    (j : GoodHeckeGen M S) (q : Polynomial ℤ) :
    Polynomial.aeval (tateHeckeGenerator M H S p j) q = 0 ↔
      Polynomial.aeval (cuspHeckeGenerator M H S j) q = 0 := by
  obtain ⟨F, hF, hzero⟩ := exists_tateHeckeEval M H S p hin
  have h := hzero (Polynomial.aeval (MvPolynomial.X j) q)
  rw [map_aeval_int (A := MvPolynomial (GoodHeckeGen M S) ℤ)
      (B := TateHeckeAlgebra M H S p) F (MvPolynomial.X j) q,
    map_aeval_int (cuspHeckeEval M H S) (MvPolynomial.X j) q, hF, cuspHeckeEval_X] at h
  exact h

/-- A character of the actual rational Hecke algebra of `JH M H` has the
away-from-level Hecke and diamond values of a normalized primitive cusp form,
transported to its target field by a map of coefficient rings. -/
theorem exists_primitiveForm_of_tateHeckeCharacter {K : Type*} [Field K]
    (hin : HeckeDiamondInputsHAll M H) (χ : TateHeckeAlgebra M H S p →+* K) :
    ∃ (L : ℕ) (hL : L ∣ M) (ε : DirichletCharacter ℂ L)
      (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2),
      CuspForm.IsPrimitiveForm ε g ∧
      (∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1) ∧
      let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)
      ∃ ι : ev.range →+* K,
        ∀ j : GoodHeckeGen M S,
          ι (ev.rangeRestrict (MvPolynomial.X j)) = χ (tateHeckeGenerator M H S p j) := by
  obtain ⟨F, hF, hzero⟩ := exists_tateHeckeEval M H S p hin
  obtain ⟨L, hL, ε, g, hg, hε, ι, hι⟩ :=
    exists_primitiveForm_of_heckeCharacter M H S (χ.comp F)
      (fun f hf => by rw [RingHom.comp_apply, (hzero f).mpr hf, map_zero])
  refine ⟨L, hL, ε, g, hg, hε, ι, fun j => ?_⟩
  exact (RingHom.congr_fun hι (MvPolynomial.X j)).trans (congrArg χ (hF j))

/-- A nonzero simultaneous eigenvector for the good Hecke and diamond operators on
the scalar extension of the rational Tate module has a normalized primitive packet. -/
theorem exists_primitiveForm_of_tateEigenvector {K : Type*} [Field K] [Algebra ℚ_[p] K]
    (hin : HeckeDiamondInputsHAll M H)
    (v : K ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] TateModule p (JH M H))) (hv : v ≠ 0)
    (a : GoodHeckeGen M S → K)
    (ha : ∀ j, (((tateGenOpH M H S p (toGen M S j)).baseChange ℚ_[p]).baseChange K) v = a j • v) :
    ∃ (L : ℕ) (hL : L ∣ M) (ε : DirichletCharacter ℂ L)
      (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2),
      CuspForm.IsPrimitiveForm ε g ∧
      (∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1) ∧
      let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)
      ∃ ι : ev.range →+* K,
        ∀ j : GoodHeckeGen M S, ι (ev.rangeRestrict (MvPolynomial.X j)) = a j := by
  obtain ⟨F, hF, hzero⟩ := exists_tateHeckeEval M H S p hin
  let β := (Module.End.baseChangeHom ℚ_[p] K
    (ℚ_[p] ⊗[ℤ_[p]] TateModule p (JH M H))).toRingHom.comp
    (TateHeckeAlgebra M H S p).val.toRingHom
  let χ := MvPolynomial.eval₂Hom (Int.castRingHom K) a
  have hrel (f : MvPolynomial (GoodHeckeGen M S) ℤ) (hf : cuspHeckeEval M H S f = 0) :
      χ f = 0 := by
    have he := eval_smul_of_apply_X (β.comp F) a v (fun j => by
      rw [RingHom.comp_apply, hF]
      exact ha j) f
    rw [RingHom.comp_apply, (hzero f).mpr hf, map_zero, LinearMap.zero_apply] at he
    exact (smul_eq_zero.mp he.symm).resolve_right hv
  obtain ⟨L, hL, ε, g, hg, hε, ι, hι⟩ := exists_primitiveForm_of_heckeCharacter M H S χ hrel
  refine ⟨L, hL, ε, g, hg, hε, ι, fun j => ?_⟩
  exact (RingHom.congr_fun hι (MvPolynomial.X j)).trans (MvPolynomial.eval₂Hom_X' _ _ _)

end TateComparison

#print axioms exists_primitiveForm_of_heckeCharacter
#print axioms TateComparison.exists_tateHeckeEval
#print axioms TateComparison.exists_monic_annihilating_polynomial
#print axioms TateComparison.aeval_tateHeckeGenerator_eq_zero_iff
#print axioms TateComparison.exists_primitiveForm_of_tateHeckeCharacter
#print axioms TateComparison.exists_primitiveForm_of_tateEigenvector

end
end Paper60.OggHecke
