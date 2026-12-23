import Level
import CheckCyclotomicDiamondTwist

/-!
# The marked bijection with arithmetic equivariance

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), after Codex's
`Paper60-Level-Review/Claude-next.md`.

`marked_bijection` states in one theorem that the classes `±H·P` of points of exact order `M`
correspond bijectively to the embeddings of `F_H = xHFunctionFieldBar M H` over `j`, through the
marked Weber family at the root `κ (levelCyclotomicRoot M)`, and that this bijection turns
`σ ∈ Aut(Ω/k₀)` on points into the companion's field action
`cyclotomicDiamondGalois M H κ (restr σ)`. The classes are FLT's `XH` and `orb` (natural-diamond
P2M solution). `generic_marked_bijection` specializes it to the generic curve over `ℚ(X)`, with
`ℚ(X)` taken inside `ℚbar(X)` as in Codex's `MarkedCompanion.lean` (whose construction of
`rationalJ`, `BaseJ`, `jVariable`, `genericCurve` and `generic_j` is copied here, as are its
`IsCyclotomicExtension` instance and the root `hζ`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH mem_orb_self orb_eq_of_mem image_orb exists_of_mem_Hpm val_mul_nsmul val_neg_one_nsmul
    nsmul_of_addOrderOf_eq mem_Hpm_of_mem neg_one_mem_Hpm nsmul_val_nsmul_eq_zero)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

universe v

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

local instance : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
  CyclotomicField.isCyclotomicExtension M ℚ

/-- **Bijection with arithmetic equivariance.** For `E₀/k₀` with transcendental `j`, the marked
embeddings give a bijection `Φ` from the classes `±H·P` of points of exact order `M` to the
embeddings of `F_H` over `j`. `Φ (±H·P)` is the restriction of the marked `Γ₁(M)` embedding
`ψ₁ P`, whose value on the Weber generator of label `t` is the Weber value of `t P`, the Weber
expansion being taken at `κ (levelCyclotomicRoot M)`. For `σ ∈ Aut(Ω/k₀)`,
`Φ (σ s) ∘ cyclotomicDiamondGalois (restr σ) = σ ∘ Φ s`, where `restr σ` is the action of `σ` on
the constants. -/
theorem marked_bijection (hM2 : 2 ≤ M)
    (k₀ k Ω : Type v) [Field k₀] [Field k] [Field Ω] [DecidableEq Ω] [Algebra ℚbar k]
    [Algebra ℚbar Ω] [Algebra k Ω] [IsScalarTower ℚbar k Ω] [IsAlgClosure k Ω] [Algebra k₀ k]
    [Algebra k₀ Ω] [IsScalarTower k₀ k Ω] (E₀ : WeierstrassCurve k₀) [E₀.IsElliptic]
    (hE : Transcendental ℚbar (algebraMap k₀ k E₀.j))
    (hgen : IntermediateField.adjoin ℚbar ({algebraMap k₀ k E₀.j} : Set k) = ⊤) :
    ∃ (restr : (Ω ≃ₐ[k₀] Ω) → Gal)
      (ψ₁ : (E₀.baseChange Ω).toAffine.Point →
        (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ω))
      (Φ : XH (E₀.baseChange Ω).toAffine.Point M H ≃
        {φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ω // ∀ y : xHFunctionFieldBar M H,
          (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap k₀ Ω E₀.j}),
      (∀ (σ : Ω ≃ₐ[k₀] Ω) (r : ℚbar), σ (algebraMap ℚbar Ω r) = algebraMap ℚbar Ω (restr σ r)) ∧
      (∀ P, addOrderOf P = M → ∀ (t : (ZMod M)ˣ) (y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) t →
        ∃ (a b : Ω) (h : (E₀.baseChange Ω).toAffine.Nonsingular a b),
          (t : ZMod M).val • P = .some a b h ∧
          (E₀.baseChange Ω).c₄ * (12 * a + (E₀.baseChange Ω).b₂) =
            (E₀.baseChange Ω).c₆ * ψ₁ P y) ∧
      (∀ φ φ' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ω,
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap k₀ Ω E₀.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = jqModC ℚbar → φ' y = algebraMap k₀ Ω E₀.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) 1 → φ y = φ' y) → φ = φ') ∧
      (∀ (P) (hP : addOrderOf P = M) (y : xHFunctionFieldBar M H)
        (y' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) = y' → (Φ ⟨orb H P, P, hP, rfl⟩).1 y = ψ₁ P y') ∧
      (∀ (σ : Ω ≃ₐ[k₀] Ω) (s s' : XH (E₀.baseChange Ω).toAffine.Point M H),
        s'.1 = Point.map (σ : Ω →ₐ[k₀] Ω) '' s.1 → ∀ f : xHFunctionFieldBar M H,
          (Φ s').1 (SemilinearAut.toRingAut (cyclotomicDiamondGalois M H κ (restr σ)) f) =
            σ ((Φ s).1 f)) := by
  classical
  have hζ : IsPrimitiveRoot (κ (levelCyclotomicRoot M)) M :=
    (IsCyclotomicExtension.zeta_spec M ℚ (CyclotomicField M ℚ)).map_of_injective κ.injective
  obtain ⟨restr, ψ₁, ψ, hr, hweb, hsep, hres, hj, -, ha, hexh, hiff⟩ :=
    marked_descent M H hM2 _ hζ k₀ k Ω E₀ hE hgen
  -- Same class iff same embedding.
  have hcls : ∀ P Q : (E₀.baseChange Ω).toAffine.Point, addOrderOf P = M → addOrderOf Q = M →
      (orb H P = orb H Q ↔ ψ P = ψ Q) := by
    intro P Q hP hQ
    have hP0 := nsmul_of_addOrderOf_eq hP
    rw [hiff P Q hP hQ]
    constructor
    · intro horb
      have hQmem : Q ∈ orb H P := horb ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ)
      obtain ⟨u, hu, hQu⟩ := hQmem
      obtain ⟨h, hh, hu' | hu'⟩ := exists_of_mem_Hpm H hu
      · rw [hu'] at hQu
        exact ⟨h, hh, Or.inl hQu⟩
      · refine ⟨h, hh, Or.inr ?_⟩
        rw [hQu, hu', Units.val_mul, mul_comm, val_mul_nsmul hP0, Units.val_neg, Units.val_one,
          val_neg_one_nsmul (nsmul_val_nsmul_eq_zero hP0 _)]
    · rintro ⟨h, hh, hQh | hQh⟩
      · refine (orb_eq_of_mem H hP0 ⟨h, mem_Hpm_of_mem H hh, hQh⟩).symm
      · refine (orb_eq_of_mem H hP0 ⟨h * (-1), Subgroup.mul_mem _ (mem_Hpm_of_mem H hh)
          (neg_one_mem_Hpm H), ?_⟩).symm
        rw [hQh, Units.val_mul, mul_comm, val_mul_nsmul hP0, Units.val_neg, Units.val_one,
          val_neg_one_nsmul (nsmul_val_nsmul_eq_zero hP0 _)]
  let emb : XH (E₀.baseChange Ω).toAffine.Point M H →
      {φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ω // ∀ y : xHFunctionFieldBar M H,
        (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap k₀ Ω E₀.j} :=
    fun s => ⟨ψ s.2.choose, hj _ s.2.choose_spec.1⟩
  have hemb : ∀ (s : XH (E₀.baseChange Ω).toAffine.Point M H) (P) (hP : addOrderOf P = M),
      s.1 = orb H P → (emb s).1 = ψ P := by
    intro s P hP hs
    exact (hcls _ _ s.2.choose_spec.1 hP).1 (s.2.choose_spec.2.symm.trans hs)
  have hinj : Function.Injective emb := by
    intro s s' hss'
    apply Subtype.ext
    rw [s.2.choose_spec.2, s'.2.choose_spec.2]
    exact (hcls _ _ s.2.choose_spec.1 s'.2.choose_spec.1).2 (congrArg Subtype.val hss')
  have hsurj : Function.Surjective emb := by
    rintro ⟨φ, hφ⟩
    obtain ⟨P, hP, rfl⟩ := hexh φ hφ
    exact ⟨⟨orb H P, P, hP, rfl⟩, Subtype.ext (hemb _ P hP rfl)⟩
  refine ⟨restr, ψ₁, Equiv.ofBijective emb ⟨hinj, hsurj⟩, hr, hweb, hsep, ?_, ?_⟩
  · intro P hP y y' hyy'
    show (emb _).1 y = _
    rw [hemb _ P hP rfl]
    exact hres P y y' hyy'
  · intro σ s s' hs' f
    show (emb s').1 _ = σ ((emb s).1 f)
    set P := s.2.choose with hPdef
    have hP : addOrderOf P = M := s.2.choose_spec.1
    have hσP : addOrderOf (Point.map (σ : Ω →ₐ[k₀] Ω) P) = M := by
      rw [addOrderOf_injective _ (Point.map_injective _), hP]
    have hs'σ : s'.1 = orb H (Point.map (σ : Ω →ₐ[k₀] Ω) P) := by
      rw [hs', s.2.choose_spec.2, image_orb]
    rw [hemb s' _ hσP hs'σ]
    exact ha P hP σ f


local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

/-- `ℚ(X)` inside `ℚbar(X)` (copied from Codex's `MarkedCompanion.lean`). -/
abbrev rationalJ := IntermediateField.adjoin ℚ ({RatFunc.X} : Set Kgen)
abbrev BaseJ : Type := ↥rationalJ

open scoped Classical in
def jVariable : BaseJ := ⟨RatFunc.X, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

open scoped Classical in
abbrev genericCurve : WeierstrassCurve BaseJ := WeierstrassCurve.ofJ jVariable

open scoped Classical in
theorem generic_j : algebraMap BaseJ Kgen genericCurve.j = RatFunc.X :=
  congrArg (algebraMap BaseJ Kgen) (WeierstrassCurve.ofJ_j jVariable)

open scoped Classical in
/-- **The generic marked bijection.** `marked_bijection` for the curve `ofJ X` over `ℚ(X)`,
`k = ℚbar(X)` and `Ω` an algebraic closure of `k`. The only data are the level `M ≥ 2`, the
subgroup `H` and the cyclotomic embedding `κ`. -/
theorem generic_marked_bijection (hM2 : 2 ≤ M) :
    ∃ (restr : (Ogen ≃ₐ[BaseJ] Ogen) → Gal)
      (ψ₁ : (genericCurve.baseChange Ogen).toAffine.Point →
        (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ogen))
      (Φ : XH (genericCurve.baseChange Ogen).toAffine.Point M H ≃
        {φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ogen // ∀ y : xHFunctionFieldBar M H,
          (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap BaseJ Ogen genericCurve.j}),
      (∀ (σ : Ogen ≃ₐ[BaseJ] Ogen) (r : ℚbar), σ (algebraMap ℚbar Ogen r) = algebraMap ℚbar Ogen (restr σ r)) ∧
      (∀ P, addOrderOf P = M → ∀ (t : (ZMod M)ˣ) (y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) t →
        ∃ (a b : Ogen) (h : (genericCurve.baseChange Ogen).toAffine.Nonsingular a b),
          (t : ZMod M).val • P = .some a b h ∧
          (genericCurve.baseChange Ogen).c₄ * (12 * a + (genericCurve.baseChange Ogen).b₂) =
            (genericCurve.baseChange Ogen).c₆ * ψ₁ P y) ∧
      (∀ φ φ' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ogen,
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap BaseJ Ogen genericCurve.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = jqModC ℚbar → φ' y = algebraMap BaseJ Ogen genericCurve.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥), (y : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) 1 → φ y = φ' y) → φ = φ') ∧
      (∀ (P) (hP : addOrderOf P = M) (y : xHFunctionFieldBar M H)
        (y' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) = y' → (Φ ⟨orb H P, P, hP, rfl⟩).1 y = ψ₁ P y') ∧
      (∀ (σ : Ogen ≃ₐ[BaseJ] Ogen) (s s' : XH (genericCurve.baseChange Ogen).toAffine.Point M H),
        s'.1 = Point.map (σ : Ogen →ₐ[BaseJ] Ogen) '' s.1 → ∀ f : xHFunctionFieldBar M H,
          (Φ s').1 (SemilinearAut.toRingAut (cyclotomicDiamondGalois M H κ (restr σ)) f) =
            σ ((Φ s).1 f)) :=
  marked_bijection M H κ hM2 BaseJ Kgen Ogen genericCurve (by rw [generic_j]; exact RatFunc.transcendental_X)
    (by rw [generic_j]; exact RatFunc.adjoin_X)

end Paper60.Descent

#print axioms Paper60.Descent.marked_bijection
#print axioms Paper60.Descent.generic_marked_bijection
