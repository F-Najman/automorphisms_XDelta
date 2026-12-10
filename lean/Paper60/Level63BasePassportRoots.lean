import Paper60.Level63BasePassport
import Paper60.Level63PassportCharts

/-! From labeled fibers of the actual pencil to polynomial root multiplicities.

Codex's `Level63PassportRoots` transported verbatim to the pencil of `X₀(63)`: `CoverField`,
`pencilField`, `fullMeromorphicFixedField` are replaced by `BaseField`, `basePencilField`,
`baseFixedField` (namespace `Paper60.Level63.Base`). -/

namespace Paper60.Level63.Base

open TauCeti TauCeti.AlgebraicGeometry Polynomial Passport
open scoped Paper60.Level63 Classical Polynomial Manifold

noncomputable section

local instance : CompactSpace BaseCurve :=
  (CongruenceSubgroup.Gamma0 63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

set_option linter.concreteInstances false
variable [IsGalois basePencilField BaseField]

private theorem fieldE : IsFunctionField ℂ basePencilField :=
  (show IsFunctionField ℂ BaseField from
    TauCeti.RiemannSurface.MeromorphicFunction.isFunctionField).of_isAlgebraic_top

omit [IsGalois basePencilField BaseField] in
private theorem fieldB : IsFunctionField ℂ baseFixedField :=
  (show IsFunctionField ℂ BaseField from
    TauCeti.RiemannSurface.MeromorphicFunction.isFunctionField).of_isAlgebraic_top

omit [IsGalois basePencilField BaseField] in
private theorem genusE : genus ℂ basePencilField = 0 := genus_adjoin_simple_eq_zero

private theorem genusB : genus ℂ baseFixedField = 0 :=
  Nat.eq_zero_of_le_zero ((genus_le_genus fieldB fieldE isIntegrallyClosedIn_of_isAlgClosed
    isIntegrallyClosedIn_of_isAlgClosed).trans_eq genusE)

omit [IsGalois basePencilField BaseField] in
private theorem degreeB (P : Place ℂ baseFixedField) : P.degree = 1 :=
  P.degree_eq_one_of_isAlgClosed_of_isFunctionField fieldB

private theorem degreeE (Q : Place ℂ basePencilField) : Q.degree = 1 :=
  Q.degree_eq_one_of_isAlgClosed_of_isFunctionField fieldE

/-- Write a finite source place in a specified chart. -/
theorem exists_coordinate_of_not_infty (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ)
    (Q : Place ℂ basePencilField) (h : Q.map e ≠ Place.infty ℂ) :
    ∃ a : ℂ, Q.map e = Passport.finitePlace a :=
  (Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
    ((Q.degree_map e).trans (degreeE Q))).resolve_left h

/-- Normalize the intermediate map between lines when the last labeled
target has one preimage, and put the two chosen finite source places at 0 and 1. -/
theorem polynomial_chart_from_named_fibers
    {f₁ f₀ fInf : Passport.Fiber}
    (b₁ : NamedPencilFiber f₁) (b₀ : NamedPencilFiber f₀) (bInf : NamedPencilFiber fInf)
    (h10 : f₁.downstairs ≠ f₀.downstairs) (h0Inf : f₀.downstairs ≠ fInf.downstairs)
    (h1Inf : f₁.downstairs ≠ fInf.downstairs)
    (hm : PencilBranchSignature) (hInf : fInf.points = 1)
    (j : Fin 3) (i : Fin (fInf.count j)) (Q₀ Q₁ : Place ℂ basePencilField)
    (h01 : Q₀ ≠ Q₁) (h0p : Q₀ ≠ bInf.source j i) (h1p : Q₁ ≠ bInf.source j i) :
    ∃ (d : baseFixedField ≃ₐ[ℂ] RatFunc ℂ) (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ)
      (p : Polynomial ℂ),
      bInf.target.map d = Place.infty ℂ ∧ b₀.target.map d = Passport.finitePlace 0 ∧
      b₁.target.map d = Passport.finitePlace 1 ∧
      (bInf.source j i).map e = Place.infty ℂ ∧ Q₀.map e = Passport.finitePlace 0 ∧
      Q₁.map e = Passport.finitePlace 1 ∧ p.natDegree = fInf.downstairs / (j.val+1) ∧
      ∀ a c : ℂ, (p-C c).rootMultiplicity a =
        if Passport.targetPlace d e (Passport.finitePlace a) = Passport.finitePlace c then
          Place.ramificationIdx baseFixedField ((Passport.finitePlace a).map e.symm)
        else 0 := by
  obtain ⟨d,hdInf,hd₀,hd₁⟩ := Passport.exists_chart_at_three_places fieldB genusB
    bInf.target b₀.target b₁.target (degreeB _) (degreeB _) (degreeB _)
    (NamedPencilFiber.distinct_targets h0Inf) (NamedPencilFiber.distinct_targets h1Inf)
    (NamedPencilFiber.distinct_targets h10.symm)
  obtain ⟨e,heInf,he₀,he₁⟩ := Passport.exists_chart_at_three_places fieldE genusE
    (bInf.source j i) Q₀ Q₁ (degreeE _) (degreeE _) (degreeE _) h0p h1p h01
  have heinv : (Place.infty ℂ).map e.symm = bInf.source j i := by
    rw [← heInf, Place.map_map]
    simp
  have hpole (T : Place ℂ (RatFunc ℂ)) :
      Passport.targetPlace d e T = Place.infty ℂ ↔ T = Place.infty ℂ := by
    constructor
    · intro h
      have hR : (T.map e.symm).restrict ℂ baseFixedField = bInf.target :=
        (Place.mapEquiv d).injective (h.trans hdInf.symm)
      have hh := bInf.only_source hm hInf j i _ hR
      rw [← heinv] at hh
      exact (Place.mapEquiv e.symm).injective hh
    · rintro rfl
      rw [Passport.targetPlace, heinv, bInf.source_restrict, hdInf]
  obtain ⟨p,_,hdeg,hroots⟩ := Passport.polynomial_of_unique_pole d e hpole
  rw [heinv, bInf.source_localDegree] at hdeg
  exact ⟨d,e,p,hdInf,hd₀,hd₁,heInf,he₀,he₁,hdeg,hroots⟩

/-- The order at a labeled preimage gives the corresponding root multiplicity. -/
theorem rootMultiplicity_of_named_source
    {f : Passport.Fiber} (b : NamedPencilFiber f)
    (d : baseFixedField ≃ₐ[ℂ] RatFunc ℂ) (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ)
    (p : Polynomial ℂ) (c a : ℂ)
    (hroots : ∀ a c : ℂ, (p-C c).rootMultiplicity a =
        if Passport.targetPlace d e (Passport.finitePlace a) = Passport.finitePlace c then
          Place.ramificationIdx baseFixedField ((Passport.finitePlace a).map e.symm)
        else 0)
    (hB : b.target.map d = Passport.finitePlace c) (j : Fin 3) (i : Fin (f.count j))
    (hE : (b.source j i).map e = Passport.finitePlace a) :
    (p-C c).rootMultiplicity a = f.downstairs / (j.val+1) := by
  have hEinv : (Passport.finitePlace a).map e.symm = b.source j i := by
    rw [← hE, Place.map_map]
    simp
  have ht : Passport.targetPlace d e (Passport.finitePlace a) = Passport.finitePlace c := by
    rw [Passport.targetPlace, hEinv, b.source_restrict, hB]
  rw [hroots, ite_eq_left ht, hEinv, b.source_localDegree]

section WeightedRoots
omit [IsGalois basePencilField BaseField]

/-- Expand a list of distinct roots with multiplicities into its root multiset. -/
def weightedRoots : List (ℂ × ℕ) → Multiset ℂ
  | [] => 0
  | (x,n) :: l => Multiset.replicate n x + weightedRoots l

private theorem weightedRoots_card (l : List (ℂ × ℕ)) :
    (weightedRoots l).card = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [weightedRoots]
  | cons a l ih => simp [weightedRoots, ih]

private theorem weightedRoots_count_eq_zero {l : List (ℂ × ℕ)} {x : ℂ}
    (h : x ∉ l.map Prod.fst) : (weightedRoots l).count x = 0 := by
  classical
  induction l with
  | nil => simp [weightedRoots]
  | cons a l ih =>
      have hs : x ≠ a.1 ∧ x ∉ l.map Prod.fst := by simpa using h
      rw [weightedRoots, Multiset.count_add, ih hs.2, add_zero]
      exact Multiset.count_eq_zero.mpr (fun hm ↦ hs.1 (Multiset.eq_of_mem_replicate hm))

private theorem weightedRoots_count_le (p : Polynomial ℂ) (l : List (ℂ × ℕ))
    (hnd : (l.map Prod.fst).Nodup) (hm : ∀ a ∈ l, a.2 ≤ p.rootMultiplicity a.1)
    (x : ℂ) : (weightedRoots l).count x ≤ p.roots.count x := by
  classical
  induction l with
  | nil => simp [weightedRoots]
  | cons a l ih =>
      obtain ⟨hn,hn'⟩ := List.nodup_cons.mp hnd
      rw [weightedRoots, Multiset.count_add]
      by_cases h : x = a.1
      · subst x
        rw [weightedRoots_count_eq_zero hn, add_zero, Multiset.count_replicate_self,
          Polynomial.count_roots]
        exact hm a (by simp)
      · have hz : (Multiset.replicate a.2 a.1).count x = 0 := Multiset.count_eq_zero.mpr (fun hx ↦ h (Multiset.eq_of_mem_replicate hx))
        rw [hz, zero_add]
        exact ih hn' (fun y hy ↦ hm y (by simp [hy]))

/-- Distinct prescribed roots with multiplicities that reach the degree account
for the whole polynomial root multiset. -/
theorem roots_eq_weightedRoots (p : Polynomial ℂ) (l : List (ℂ × ℕ))
    (hnd : (l.map Prod.fst).Nodup) (hm : ∀ a ∈ l, a.2 ≤ p.rootMultiplicity a.1)
    (hd : (l.map Prod.snd).sum = p.natDegree) :
    p.roots = weightedRoots l := by
  classical
  have hle : weightedRoots l ≤ p.roots :=
    Multiset.le_iff_count.mpr (weightedRoots_count_le p l hnd hm)
  have hc : p.roots.card ≤ (weightedRoots l).card := by
    rw [weightedRoots_card, hd]
    exact Polynomial.card_roots' p
  exact (Multiset.eq_of_le_of_card_le hle hc).symm

end WeightedRoots

/-- An affine chart value, used only for places proved to be finite in that chart. -/
def chartValue (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (Q : Place ℂ basePencilField) : ℂ :=
  if h : ∃ a : ℂ, Q.map e = Passport.finitePlace a then h.choose else 0

theorem chartValue_spec (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (Q : Place ℂ basePencilField)
    (h : Q.map e ≠ Place.infty ℂ) : Q.map e = Passport.finitePlace (chartValue e Q) := by
  have hex := exists_coordinate_of_not_infty e Q h
  unfold chartValue
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem chartValue_eq_of_map (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (Q : Place ℂ basePencilField)
    (a : ℂ) (h : Q.map e = Passport.finitePlace a) : chartValue e Q = a := by
  have hn : Q.map e ≠ Place.infty ℂ := by
    rw [h]
    exact Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C a)
  have he := (chartValue_spec e Q hn).symm.trans h
  apply pencilAffinePlace_injective
  exact congrArg (fun P : Place ℂ (RatFunc ℂ) ↦ P.map pencilRatFuncEquiv) he

/-- Two source places over different target places are distinct. -/
theorem namedSources_ne_of_different_targets
    {f f' : Passport.Fiber} (b : NamedPencilFiber f) (b' : NamedPencilFiber f')
    (h : f.downstairs ≠ f'.downstairs) (j j' : Fin 3)
    (i : Fin (f.count j)) (i' : Fin (f'.count j')) :
    b.source j i ≠ b'.source j' i' := by
  intro he
  apply NamedPencilFiber.distinct_targets h
  rw [← b.source_restrict j i, ← b'.source_restrict j' i', he]

/-- Passing all named preimages through the source chart determines the
entire root multiset when their local degrees reach the degree of the map. -/
theorem roots_eq_chartValues
    (d : baseFixedField ≃ₐ[ℂ] RatFunc ℂ) (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ)
    (p : Polynomial ℂ) (T : Place ℂ baseFixedField) (c : ℂ)
    (hT : T.map d = Passport.finitePlace c)
    (hroots : ∀ a c : ℂ, (p-C c).rootMultiplicity a =
        if Passport.targetPlace d e (Passport.finitePlace a) = Passport.finitePlace c then
          Place.ramificationIdx baseFixedField ((Passport.finitePlace a).map e.symm)
        else 0)
    (l : List (Place ℂ basePencilField × ℕ))
    (hnd : (l.map Prod.fst).Nodup)
    (hl : ∀ x ∈ l, x.1.restrict ℂ baseFixedField = T ∧
      x.1.map e ≠ Place.infty ℂ ∧ x.1.ramificationIdx baseFixedField = x.2)
    (hd : (l.map Prod.snd).sum = p.natDegree) :
    (p-C c).roots = weightedRoots (l.map (fun x ↦ (chartValue e x.1,x.2))) := by
  apply roots_eq_weightedRoots
  · rw [List.map_map]
    change (l.map (chartValue e ∘ Prod.fst)).Nodup
    rw [← List.map_map]
    apply List.Nodup.map_on (l := l.map Prod.fst) (f := chartValue e) ?_ hnd
    intro P hP Q hQ he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hP
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hQ
    apply (Place.mapEquiv e).injective
    rw [Place.mapEquiv_apply, Place.mapEquiv_apply, chartValue_spec e _ (hl _ hx).2.1,
      chartValue_spec e _ (hl _ hy).2.1, he]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hR,hfinite,hlocal⟩ := hl x hx
    have hc := chartValue_spec e x.1 hfinite
    have hinv : (Passport.finitePlace (chartValue e x.1)).map e.symm = x.1 := by
      rw [← hc, Place.map_map]
      simp
    have htc : Passport.targetPlace d e (Passport.finitePlace (chartValue e x.1)) =
        Passport.finitePlace c := by rw [Passport.targetPlace, hinv, hR, hT]
    simp only [hroots, ite_eq_left htc, hinv, hlocal, le_refl]
  · simpa only [List.map_map, Function.comp_def, Polynomial.natDegree_sub_C] using hd

/-- The value of a place in a specified projective chart. -/
def markedValue (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (Q : Place ℂ basePencilField) : Option ℂ :=
  if Q.map e = Place.infty ℂ then none else some (chartValue e Q)

omit [IsGalois basePencilField BaseField] in
theorem markedValue_of_map_eq_infty (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ)
    (Q : Place ℂ basePencilField) (h : Q.map e = Place.infty ℂ) :
    markedValue e Q = none := by simp [markedValue, h]

theorem markedValue_of_map_eq_finite (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ)
    (Q : Place ℂ basePencilField) (a : ℂ) (h : Q.map e = Passport.finitePlace a) :
    markedValue e Q = some a := by
  simp only [markedValue, h, Place.adicOfIrreducible_ne_infty, ite_false, chartValue_eq_of_map e Q a h]

theorem chartValue_ne_of_place_ne (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ)
    {P Q : Place ℂ basePencilField} (hne : P ≠ Q)
    (hP : P.map e ≠ Place.infty ℂ) (hQ : Q.map e ≠ Place.infty ℂ) :
    chartValue e P ≠ chartValue e Q := by
  intro he
  apply hne
  apply (Place.mapEquiv e).injective
  rw [Place.mapEquiv_apply, Place.mapEquiv_apply, chartValue_spec e P hP,
    chartValue_spec e Q hQ, he]

/-- Four distinct named ramified places account for the entire branch support. -/
theorem mem_named_marks (hm : PencilBranchSignature) (l : List (Place ℂ basePencilField))
    (hnd : l.Nodup) (hlen : l.length = 4)
    (hmark : ∀ Q ∈ l, 1 < Q.ramificationIdxIn BaseField)
    (Q : Place ℂ basePencilField) (hQ : 1 < Q.ramificationIdxIn BaseField) : Q ∈ l := by
  let B := Passport.branchPlaces fieldE
    (show IsFunctionField ℂ BaseField from TauCeti.RiemannSurface.MeromorphicFunction.isFunctionField)
  have hc : B.card = 4 := hm.branchPlaces_card
  have hb : l.toFinset = B := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc, List.toFinset_card_of_nodup hnd, hlen])
    intro P hP
    exact (Passport.mem_branchPlaces _ _ _).mpr (hmark P (List.mem_toFinset.mp hP))
  apply List.mem_toFinset.mp
  rw [hb]
  exact (Passport.mem_branchPlaces _ _ _).mpr hQ

end
end Paper60.Level63.Base
