import Paper60.OpusBases.Branch
import Paper60.OpusBases.Lift
import Paper60.X0Batch.Basic
import Paper60.Exceptional37Work.BaseModelDegree

/-! # Even-degree hyperelliptic models on `X₀(N)`

General steps for a hyperelliptic `X₀(N)` of genus `g ≥ 2` with an explicit model:

* `ratioMF`: the ratio of two modular forms of equal weight on `Γ₀(N)`, the denominator
  nonvanishing on `ℍ`, as a meromorphic function on the compact curve (`ratioMF_apply`);
* `adjoin_eq_top_of_genus`: in a function field of genus `g ≥ 2` over `ℂ`, a squarefree model
  `y² = p(x)` of genus `g` generates the whole field (Riemann–Hurwitz for the inclusion);
* `card_fieldAut_le_of_model`: if `y² = P(x)` with `P ∈ ℤ[X]` monic of degree `2g + 2` that
  splits into distinct linear factors modulo a prime `p`, then the function field of `X₀(N)`
  has at most `2 · stabCount` automorphisms, `stabCount` counting the Möbius permutations of
  the roots modulo `p` (`Lift`, `Branch`). -/

namespace Paper60.OpusBases.Hyper

open TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient UpperHalfPlane Polynomial
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open Paper60.IndependentWork.QuadraticMobius (Model)
open Paper60.X0Batch (X0 K0)
open scoped IntermediateField Manifold MatrixGroups ModularForm UpperHalfPlane

noncomputable section

variable {N : ℕ} [NeZero N]

/-- `Γ₀(N)` in `GL₂(ℝ)`. -/
abbrev GN (N : ℕ) [NeZero N] : Subgroup (GL (Fin 2) ℝ) := (gammaDelta N ⊤).map (mapGL ℝ)

private theorem weakRatioMF {k : ℤ} (f g : ModularForm (GN N) k) (hg : ∀ τ, g τ ≠ 0) :
    IsWeakForm (gammaDelta N ⊤) 0 ((f : ℍ → ℂ) / (g : ℍ → ℂ)) := by
  have hsl (s : SL(2, ℤ)) : ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s =
      ((f : ℍ → ℂ) ∣[k] s) / ((g : ℍ → ℂ) ∣[k] s) := by
    simpa only [sub_self] using _root_.ModularForm.div_slash_SL2 k k s (f : ℍ → ℂ) (g : ℍ → ℂ)
  have hins : ∀ s ∈ gammaDelta N ⊤,
      ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s = (f : ℍ → ℂ) / (g : ℍ → ℂ) := by
    intro s hs
    rw [hsl, (ModularFormClass.isWeakForm (Γ := gammaDelta N ⊤) f).slash_eq _ hs,
      (ModularFormClass.isWeakForm (Γ := gammaDelta N ⊤) g).slash_eq _ hs]
  refine TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨(ModularFormClass.holo f).div (ModularFormClass.holo g) hg, hins, ?_⟩
  intro s
  refine ⟨(gammaDelta N ⊤).strictLevel, (gammaDelta N ⊤).strictLevel_pos,
    TauCeti.periodic_slash_comp_ofComplex hins s, ?_⟩
  rw [hsl]
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := gammaDelta N ⊤) f s).meromorphicAt
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := gammaDelta N ⊤) g s).meromorphicAt

/-- The descended ratio `f / g` on `X₀(N)`. -/
def ratioMF {k : ℤ} (f g : ModularForm (GN N) k) (hg : ∀ τ, g τ ≠ 0) : K0 N :=
  (Analytic.exists_meromorphicFunction_of_weakForm (weakRatioMF f g hg)).choose

/-- The image of `τ ∈ ℍ` in `X₀(N)`. -/
abbrev pt (N : ℕ) [NeZero N] (τ : ℍ) : X0 N := ofQuotient (Quotient.mk _ τ)

theorem ratioMF_apply {k : ℤ} (f g : ModularForm (GN N) k) (hg : ∀ τ, g τ ≠ 0) (τ : ℍ) :
    ratioMF f g hg (pt N τ) = ((f τ / g τ : ℂ) : OnePoint ℂ) :=
  (Analytic.exists_meromorphicFunction_of_weakForm (weakRatioMF f g hg)).choose_spec τ

theorem ext_onInterior {F G : K0 N} (he : ∀ τ : ℍ, F (pt N τ) = G (pt N τ)) : F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

theorem alg_apply (c : ℂ) (z : X0 N) : algebraMap ℂ (K0 N) c z = (c : OnePoint ℂ) :=
  congrFun (MeromorphicFunction.coe_algebraMap c) z

/-- Evaluation of a polynomial in a meromorphic function at a point with a finite value. -/
theorem aeval_apply_of_eq_coe (P : ℂ[X]) {s : K0 N} {z : X0 N} {v : ℂ} (hs : s z = v) :
    (aeval s P) z = ((P.eval v : ℂ) : OnePoint ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, eval_add]
    exact MeromorphicFunction.add_apply_of_eq_coe hp hq
  | monomial n a =>
    rw [aeval_monomial, eval_monomial]
    exact MeromorphicFunction.mul_apply_of_eq_coe (alg_apply a z)
      (MeromorphicFunction.pow_apply_of_eq_coe hs n)

/-- **In a function field of genus `g ≥ 2`, a squarefree model of genus `g` generates.** -/
theorem adjoin_eq_top_of_genus {F : Type*} [Field F] [Algebra ℂ F] (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) {g : ℕ} (hg : genus ℂ F = g) (h2 : 2 ≤ g) {p : ℂ[X]}
    (hp : Squarefree p) (hdeg : (p.natDegree - 1) / 2 = g) {x y : F} (hx : Transcendental ℂ x)
    (hy : y ^ 2 = aeval x p) : ℂ⟮x, y⟯ = ⊤ := by
  set L : IntermediateField ℂ F := ℂ⟮x, y⟯ with hL
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℂ _ (by simp)
  let x' : L := ⟨x, hxL⟩
  let y' : L := ⟨y, hyL⟩
  have hx' : Transcendental ℂ x' := fun h ↦ hx (h.algHom L.val)
  have hgen' : ℂ⟮x', y'⟯ = ⊤ := by
    rw [eq_top_iff]
    intro t _
    have hmap : (ℂ⟮x', y'⟯).map L.val = L := by
      rw [IntermediateField.adjoin_map]
      change _ = ℂ⟮x, y⟯
      congr 1
      simp [Set.image_insert_eq, x', y']
    have ht : (t : F) ∈ (ℂ⟮x', y'⟯).map L.val := by rw [hmap]; exact t.2
    rw [IntermediateField.mem_map] at ht
    obtain ⟨s, hs, hst⟩ := ht
    have : s = t := Subtype.ext hst
    rwa [← this]
  have hy' : y' ^ 2 = aeval x' p := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, x', y']
    rw [hy]
    exact Polynomial.aeval_algHom_apply L.val x' p
  have m : Model p x' y' := ⟨hx', hy', hgen'⟩
  have hpos : 0 < p.natDegree := by omega
  have hgL : genus ℂ L = g := by
    rw [m.genus hp hpos, hdeg]
  have h2' := m.finrank hp hpos
  have hFL : IsFunctionField ℂ L := by
    have : FiniteDimensional ℂ⟮x'⟯ L := FiniteDimensional.of_finrank_pos (by omega)
    exact IsFunctionField.of_finiteDimensional_adjoin hx'
  have hexL : IsIntegrallyClosedIn ℂ L := isIntegrallyClosedIn_of_isAlgClosed
  have hfinx : FiniteDimensional ℂ⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hle : ℂ⟮x⟯ ≤ L := by
    rw [hL, IntermediateField.adjoin_simple_le_iff]; exact hxL
  letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ⟮x⟯ L F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℂ⟮x⟯ L F
  have h := hurwitz_genus_formula (k := ℂ) (k' := ℂ) (F := L) (F' := F) hFL hF hexL hex
  rw [hgL, hg, Module.finrank_self] at h
  have hd := Divisor.degree_different_nonneg ℂ F hFL
  have hpos' : 0 < Module.finrank L F := Module.finrank_pos
  have hg2 : (2 : ℤ) ≤ g := by exact_mod_cast h2
  have h1 : Module.finrank L F = 1 := by
    push_cast at h
    nlinarith
  exact IntermediateField.eq_of_le_of_finrank_eq' (le_top : L ≤ ⊤) (by rw [h1]; simp)

/-- **The automorphism bound from a monic integral model split modulo `p`.** -/
theorem card_fieldAut_le_of_model {g : ℕ} (hgen : Analytic.genus (gammaDelta N ⊤) = g)
    (h2 : 2 ≤ g) (P : ℤ[X]) (hmon : P.Monic) (hdeg : P.natDegree = 2 * g + 2) (p : ℕ)
    [Fact p.Prime] (s₁ s₂ s₃ : ZMod p) (rest : List (ZMod p))
    (hS : (s₁ :: s₂ :: s₃ :: rest).Nodup)
    (hlen : (s₁ :: s₂ :: s₃ :: rest).length = P.natDegree)
    (hroots : ∀ s ∈ s₁ :: s₂ :: s₃ :: rest, (P.map (Int.castRingHom (ZMod p))).IsRoot s)
    (x y : K0 N) (hx : Transcendental ℂ x) (hy : y ^ 2 = aeval x (P.map (Int.castRingHom ℂ))) :
    Nat.card (K0 N ≃ₐ[ℂ] K0 N) ≤ 2 * OpusFour.Mobius.stabCountF (s₁ :: s₂ :: s₃ :: rest) := by
  obtain ⟨R, hRnd, hRiff, hrnd, h3, hcount⟩ :=
    Lift.ncard_images_le_of_split P p hmon s₁ s₂ s₃ rest hS hlen hroots
  set Pc := P.map (Int.castRingHom ℂ)
  have hdegC : Pc.natDegree = 2 * g + 2 := by rw [hmon.natDegree_map, hdeg]
  have hne : Pc ≠ 0 := (hmon.map (Int.castRingHom ℂ)).ne_zero
  have hsq : Squarefree Pc :=
    ((nodup_roots_iff_of_splits hne (IsAlgClosed.splits Pc)).mp hrnd).squarefree
  have hgen' := adjoin_eq_top_of_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (X0Batch.k_genus hgen) h2 hsq (by omega) hx hy
  have m : Model Pc x y := ⟨hx, hy, hgen'⟩
  have h := Branch.card_algEquiv_le m hsq (by omega) (by rw [hdegC]; exact ⟨g + 1, by ring⟩)
    R hRnd hRiff h3
  omega

/-- **Full group of a hyperelliptic `X₀(N)` from a monic model.** If the bound `2 · stabCount`
is below twice the modular count `m`, then `X₀(N)` has exactly `m` automorphisms, all modular. -/
theorem full_of_model {g m : ℕ} (hgen : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g)
    (hmod : Nat.card {u : Analytic.Aut (gammaDelta N ⊤) // Analytic.IsModular u} = m)
    (P : ℤ[X]) (hmon : P.Monic) (hdeg : P.natDegree = 2 * g + 2) (p : ℕ)
    [Fact p.Prime] (s₁ s₂ s₃ : ZMod p) (rest : List (ZMod p))
    (hS : (s₁ :: s₂ :: s₃ :: rest).Nodup)
    (hlen : (s₁ :: s₂ :: s₃ :: rest).length = P.natDegree)
    (hroots : ∀ s ∈ s₁ :: s₂ :: s₃ :: rest, (P.map (Int.castRingHom (ZMod p))).IsRoot s)
    (hB : 2 * OpusFour.Mobius.stabCountF (s₁ :: s₂ :: s₃ :: rest) < 2 * m)
    (x y : K0 N) (hx : Transcendental ℂ x) (hy : y ^ 2 = aeval x (P.map (Int.castRingHom ℂ))) :
    X0Batch.Full N g m := by
  refine X0Batch.full_of_le hgen h2 hmod ?_ hB
  rw [X0Batch.card_aut_eq_card_fieldAut]
  exact card_fieldAut_le_of_model hgen h2 P hmon hdeg p s₁ s₂ s₃ rest hS hlen hroots x y hx hy

end

end Paper60.OpusBases.Hyper

#print axioms Paper60.OpusBases.Hyper.adjoin_eq_top_of_genus
#print axioms Paper60.OpusBases.Hyper.card_fieldAut_le_of_model
#print axioms Paper60.OpusBases.Hyper.full_of_model
