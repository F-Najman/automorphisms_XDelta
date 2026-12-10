import Paper60.CompactCurve
import Paper60.Congruence
import Paper60.ExceptionalLevels
import Paper60.Gamma0ThirtySeven
import Mathlib.GroupTheory.IndexNormal
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Fiber
import TauCeti.Analysis.Complex.Fuchsian.Compactification.UnramifiedFiber
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus

/-! The degree-three diamond cover `X_Δ₃₇(37) → X₀(37)`, indices and normality. -/

namespace Paper60
namespace Level37

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

theorem gammaDelta_subgroupOf (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    (gammaDelta N Δ).subgroupOf (Gamma0 N) = Δ.comap (gamma0UnitMap N) := by
  ext g
  change (g : SL(2, ℤ)) ∈ gammaDelta N Δ ↔ gamma0UnitMap N g ∈ Δ
  rw [mem_gammaDelta_iff]
  constructor
  · rintro ⟨_, u, hu, he⟩
    rwa [show gamma0UnitMap N g = u from Units.ext he.symm]
  · intro hg
    exact ⟨g.property, gamma0UnitMap N g, hg, rfl⟩

theorem conj_mem_gammaDelta {N : ℕ} {Δ : Subgroup (ZMod N)ˣ} {γ η : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (hη : η ∈ gammaDelta N Δ) : γ * η * γ⁻¹ ∈ gammaDelta N Δ := by
  obtain ⟨hη0, u, hu, he⟩ := mem_gammaDelta_iff.mp hη
  refine mem_gammaDelta_iff.mpr ⟨mul_mem (mul_mem hγ hη0) (inv_mem hγ), u, hu, ?_⟩
  let x : Gamma0 N := ⟨γ, hγ⟩
  let y : Gamma0 N := ⟨η, hη0⟩
  have h1 : gamma0UnitMap N (x * y * x⁻¹) = gamma0UnitMap N y := by
    rw [map_mul, map_mul, map_inv, mul_comm (gamma0UnitMap N x) (gamma0UnitMap N y),
      mul_assoc, mul_inv_cancel, mul_one]
  have h2 : ((γ * η * γ⁻¹ : SL(2, ℤ)) 1 1 : ZMod N) = (η 1 1 : ZMod N) := by
    have h3 : (gamma0UnitMap N (x * y * x⁻¹) : ZMod N) =
        (((γ * η * γ⁻¹ : SL(2, ℤ)) 1 1 : ℤ) : ZMod N) := rfl
    rw [← h3, h1]
    rfl
  rw [h2]
  exact he

theorem map_le_normalizer (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    (Gamma0 N).map sl2zToPSL2R ≤
      Subgroup.normalizer (((gammaDelta N Δ).map sl2zToPSL2R : Subgroup PSL(2, ℝ)) :
        Set PSL(2, ℝ)) := by
  have key : ∀ g ∈ (Gamma0 N).map sl2zToPSL2R, ∀ h ∈ (gammaDelta N Δ).map sl2zToPSL2R,
      g * h * g⁻¹ ∈ (gammaDelta N Δ).map sl2zToPSL2R := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨η, hη, rfl⟩
    exact ⟨γ * η * γ⁻¹, conj_mem_gammaDelta hγ hη, by simp [map_mul, map_inv]⟩
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => key g hg h hh, fun hh => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ hh
  simpa [mul_assoc] using this

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 37 delta37
/-- The base group, written as `Γ_⊤(37)` to match `X37`. -/
noncomputable abbrev G : Subgroup SL(2, ℤ) := gammaDelta 37 ⊤

theorem G_eq : G = Gamma0 37 := by
  show gammaDelta 37 ⊤ = Gamma0 37
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem relIndex_H : H.relIndex G = 3 := by
  rw [G_eq, Subgroup.relIndex, gammaDelta_subgroupOf,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 37) from
      Gamma0Map_toHomUnits_surjective (N := 37)),
    delta37_index]

theorem G_index : G.index = 38 := by
  rw [G_eq]
  rw [Gamma0_prime_index 37 (by decide)]

theorem H_le_G : H ≤ G := by
  rw [G_eq]; exact gammaDelta_le_gamma0 37 delta37

theorem H_index : H.index = 114 := by
  rw [← Subgroup.relIndex_mul_index H_le_G, relIndex_H, G_index]

theorem H_withCenter : H.withCenter = H :=
  Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff 37 delta37).mpr neg_one_mem_delta37))

theorem G_withCenter : G.withCenter = G := by
  rw [G_eq]
  exact Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    (CongruenceSubgroup.neg_one_mem_Gamma0 (N := 37)))

noncomputable abbrev HR : Subgroup PSL(2, ℝ) := H.map sl2zToPSL2R
noncomputable abbrev GR : Subgroup PSL(2, ℝ) := G.map sl2zToPSL2R

theorem cover_le : HR ≤ GR := Subgroup.map_mono H_le_G

theorem projectiveRelIndex : HR.relIndex GR = 3 := by
  have hh := H.relIndex_map_sl2zToPSL2R
  rw [H_withCenter, H_index] at hh
  have hg := G.relIndex_map_sl2zToPSL2R
  rw [G_withCenter, G_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex HR GR psl2zToPSL2R.range
    cover_le G.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hg, hh] at hm
  omega

theorem GR_le_normalizer : GR ≤ Subgroup.normalizer (HR : Set PSL(2, ℝ)) := by
  have := map_le_normalizer 37 delta37
  rwa [← G_eq] at this

instance : (HR.subgroupOf GR).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer cover_le).mpr GR_le_normalizer

theorem pow_twelve_mem_delta37 (u : (ZMod 37)ˣ) (h : u ^ 12 = 1) : u ∈ delta37 := by
  have key : ∀ u : (ZMod 37)ˣ, u ^ 12 = 1 → ∃ k : Fin 12, u = unitEight37 ^ (k : ℕ) := by
    decide +kernel
  obtain ⟨k, rfl⟩ := key u h
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

theorem stabilizer_pow_six (z : ℍ) (s : stabilizer GR z) : s ^ 6 = 1 := by
  classical
  have hc : Nat.card (stabilizer GR z) = 1 ∨ Nat.card (stabilizer GR z) = 2 ∨
      Nat.card (stabilizer GR z) = 3 := by
    by_cases h1 : Nat.card (stabilizer GR z) = 1
    · exact Or.inl h1
    · rcases G.exists_smul_eq_of_card_stabilizer_ne_one h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hfin : Finite (stabilizer GR z) :=
    Nat.finite_of_card_ne_zero (by rcases hc with h | h | h <;> omega)
  have h := pow_card_eq_one' (G := stabilizer GR z) (x := s)
  rcases hc with hc | hc | hc <;> rw [hc] at h
  · rw [show 6 = 1 * 6 by rfl, pow_mul, h, one_pow]
  · rw [show 6 = 2 * 3 by rfl, pow_mul, h, one_pow]
  · rw [show 6 = 3 * 2 by rfl, pow_mul, h, one_pow]

theorem stabilizer_le_H (z : ℍ) : stabilizer GR z ≤ (HR.subgroupOf GR).normalCore := by
  rw [Subgroup.normalCore_eq_self]
  intro s hs
  have h6 := stabilizer_pow_six z ⟨s, hs⟩
  have h6' : (s : PSL(2, ℝ)) ^ 6 = 1 := by
    have := congrArg (fun t : stabilizer GR z => ((t : GR) : PSL(2, ℝ))) h6
    simpa using this
  obtain ⟨γ, hγ, hγs⟩ := Subgroup.mem_map.mp s.property
  have hγG : γ ∈ Gamma0 37 := G_eq ▸ hγ
  have hker : γ ^ 6 ∈ (sl2zToPSL2R).ker := by
    rw [MonoidHom.mem_ker, map_pow, hγs]
    exact h6'
  rw [sl2zToPSL2R_ker, mem_center_iff_eq_one_or_eq_neg_one] at hker
  have h12 : γ ^ 12 = 1 := by
    rw [show 12 = 6 * 2 by rfl, pow_mul]
    rcases hker with h | h <;> rw [h] <;> simp
  let x : Gamma0 37 := ⟨γ, hγG⟩
  have hd : gamma0UnitMap 37 x ^ 12 = 1 := by
    rw [← map_pow]
    have : x ^ 12 = 1 := Subtype.ext (by simpa [x] using h12)
    rw [this, map_one]
  have hmem : γ ∈ H := mem_gammaDelta_iff.mpr ⟨hγG, gamma0UnitMap 37 x,
    pow_twelve_mem_delta37 _ hd, rfl⟩
  show (s : PSL(2, ℝ)) ∈ HR
  rw [← hγs]
  exact Subgroup.mem_map_of_mem _ hmem

/-! ### Cusps -/

theorem cuspGenerator_mem (γ : SL(2, ℤ)) : (cuspGeneratorGamma0 37 γ : SL(2, ℤ)) ∈ H := by
  let g := cuspGeneratorGamma0 37 γ
  let u := gamma0UnitMap 37 g
  apply mem_gammaDelta_iff.mpr
  refine ⟨g.property, u, ?_, rfl⟩
  let w : ℤ := cuspWidthGamma0 37 γ
  let c : ℤ := γ 1 0
  have hd : (37 : ℤ) ∣ w * c ^ 2 := natCast_dvd_cuspWidthGamma0_mul_sq 37 γ
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mpr hd
  push_cast at he
  have check : ∀ a b : ZMod 37, a * b ^ 2 = 0 → a * b = 0 := by decide
  have hwc := check _ _ he
  have hu1 : u = 1 := by
    apply Units.ext
    change Gamma0Map 37 g = 1
    rw [Gamma0Map_cuspGeneratorGamma0]
    change ((1 + w * γ 0 0 * c : ℤ) : ZMod 37) = 1
    push_cast
    rw [mul_right_comm, hwc, zero_mul, add_zero]
  rw [hu1]
  exact one_mem _

noncomputable abbrev G0R : Subgroup PSL(2, ℝ) := (Gamma0 37).map sl2zToPSL2R

theorem cover_le0 : HR ≤ G0R := Subgroup.map_mono (gammaDelta_le_gamma0 37 delta37)

theorem projectiveRelIndex0 : HR.relIndex G0R = 3 := by
  have := projectiveRelIndex
  rwa [show GR = G0R by rw [GR, G_eq]] at this

instance : HR.IsFiniteRelIndex G0R := ⟨by rw [projectiveRelIndex0]; decide⟩

instance : (HR.subgroupOf G0R).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer cover_le0).mpr (by
    have := map_le_normalizer 37 delta37
    exact this)

theorem cusp_stabilizer_le (γ : SL(2, ℤ)) :
    stabilizer G0R (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) ≤ HR.subgroupOf G0R := by
  let D := cuspDatumGamma0 37 γ
  change stabilizer G0R D.cusp ≤ HR.subgroupOf G0R
  rw [← D.zpowers_generator, Subgroup.zpowers_le]
  change ((D.generator : G0R) : PSL(2, ℝ)) ∈ HR
  rw [cuspDatumGamma0_generator]
  exact Subgroup.mem_map_of_mem _ (cuspGenerator_mem γ)

theorem cuspFiber_card0 (C : G0R.CuspOrbit) :
    Nat.card {D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le0 D = C} = 3 := by
  obtain ⟨γ, rfl⟩ := (Gamma0 37).cuspOrbitOfSL2Z_surjective C
  let x : OnePoint ℝ := sl2zToPSL2R γ • ∞
  let K := HR.subgroupOf G0R
  have e := Subgroup.cuspOrbitFiberEquivBoundaryOrbitFiber cover_le0
    ((Gamma0 37).cuspOrbitOfSL2Z γ)
  have eqBoundary : ((Gamma0 37).cuspOrbitOfSL2Z γ : G0R.BoundaryOrbit) = Quotient.mk'' x :=
    (Gamma0 37).cuspOrbitOfSL2Z_val γ
  rw [Nat.card_congr e, eqBoundary,
    ← Nat.card_congr (stabilizerOrbitRelQuotientEquivOrbitRelMapFiber cover_le0 x)]
  have htriv (g : stabilizer G0R x) (q : G0R ⧸ K) : g • q = q := by
    have hg : (g : G0R) ∈ K := cusp_stabilizer_le γ g.property
    induction q using QuotientGroup.induction_on with
    | H a =>
      change (QuotientGroup.mk ((g : G0R) * a) : G0R ⧸ K) = QuotientGroup.mk a
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hg, one_mul]
  have hi : Function.Injective (Quotient.mk'' :
      G0R ⧸ K → orbitRel.Quotient (stabilizer G0R x) (G0R ⧸ K)) := by
    intro a b hab
    obtain ⟨g, hg⟩ := Quotient.exact hab
    exact hg.symm.trans (htriv g b)
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hi, Quotient.mk''_surjective⟩)]
  exact projectiveRelIndex0

theorem cuspFiber_card (C : GR.CuspOrbit) :
    Nat.card {D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C} = 3 := by
  have key : ∀ (K : Subgroup SL(2, ℤ)) (hK : K = Gamma0 37)
      (hle : HR ≤ K.map sl2zToPSL2R) (C : (K.map sl2zToPSL2R).CuspOrbit),
      Nat.card {D : HR.CuspOrbit // Subgroup.cuspOrbitMap hle D = C} = 3 := by
    intro K hK
    subst hK
    exact fun hle C => cuspFiber_card0 C
  exact key G G_eq cover_le C

/-! ### The forgetful map and its fibres -/

open TauCeti.RiemannSurface Subgroup.CompactifiedQuotient

instance : HR.IsFiniteRelIndex GR := ⟨by rw [projectiveRelIndex]; decide⟩

/-- The canonical forgetful map `X_Δ₃₇(37) → X₀(37)`. -/
noncomputable def forgetful :
    FiniteHolomorphicMap (Analytic.Curve H) (Analytic.Curve G) :=
  Fuchsian.compactifiedQuotientFiniteHolomorphicMap cover_le

theorem forgetful_degree : degree forgetful = 3 := by
  change degree (Subgroup.compactifiedQuotientMap cover_le) = 3
  rw [Subgroup.degree_compactifiedQuotientMap]
  exact projectiveRelIndex

theorem fiber_ofCusp_card (C : GR.CuspOrbit) :
    Nat.card {x : Analytic.Curve H // Subgroup.compactifiedQuotientMap cover_le x = .ofCusp C} =
      Nat.card {D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C} := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun D => ⟨.ofCusp D.1, by
    rw [Subgroup.compactifiedQuotientMap_ofCusp, D.2]⟩) ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    simpa using congrArg Subtype.val h
  · rintro ⟨y, hy⟩
    cases y with
    | ofQuotient q => simp [Subgroup.compactifiedQuotientMap_ofQuotient] at hy
    | ofCusp D =>
      refine ⟨⟨D, ?_⟩, rfl⟩
      simpa [Subgroup.compactifiedQuotientMap_ofCusp] using hy

theorem forgetful_card_fiber (y : Analytic.Curve G) :
    Nat.card {x // forgetful x = y} = 3 := by
  cases y with
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | _ z =>
      have h := Subgroup.card_fiber_compactifiedQuotientMap_of_stabilizer_le_normalCore
        cover_le z (stabilizer_le_H z)
      exact h.trans projectiveRelIndex
  | ofCusp C =>
    have h := fiber_ofCusp_card C
    rw [cuspFiber_card C] at h
    exact h

theorem forgetful_unramified (x : Analytic.Curve H) : localMultiplicity forgetful x = 1 := by
  let _ := (gammaDelta 37 delta37).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have h3 := forgetful_card_fiber (forgetful x)
  have hfib : (forgetful.finite_fiber (forgetful x)).toFinset.card = degree forgetful := by
    rw [forgetful_degree, ← h3]
    change _ = Nat.card ↥(forgetful ⁻¹' ({forgetful x} : Set (Analytic.Curve G)))
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (forgetful.finite_fiber _)]
  exact (forgetful.notMem_branchValues_iff _).mp
    ((forgetful.card_fiber_eq_degree_iff _).mp hfib) x rfl

theorem forgetful_isCoveringMap : IsCoveringMap forgetful := by
  let _ := (gammaDelta 37 delta37).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact forgetful.isCoveringMap_iff_ramificationDegree_eq_zero.mpr
    ((ramificationDegree_eq_zero_iff forgetful).mpr forgetful_unramified)

#print axioms forgetful_unramified
#print axioms forgetful_isCoveringMap

end Level37
end Paper60
