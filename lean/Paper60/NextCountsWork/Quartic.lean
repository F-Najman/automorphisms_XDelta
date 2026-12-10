import Paper60.NextCountsWork.PolyOrder

/-! # The quartic invariant of an index-four overgroup

Let `S ≤ K` be finite groups of automorphisms of the function field `F` of `X_Δ₃₇(37)` with
`#S = 6`, `#K = 24`, and `F^S = ℂ(t)`.  Suppose `t` has a pole at a place `P₀` with trivial
`S`-stabilizer, and the `K`-orbit of `P₀` is its `S`-orbit.  Then the coset product
`φ = ∏_{kS ∈ K/S} k(t)` is `K`-invariant and is a polynomial of degree exactly four in `t`
(`exists_quartic`).  No Lüroth theorem and no identification of `F^K` is needed.
-/

namespace Paper60.Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction IntermediateField Polynomial
open scoped IntermediateField

local notation "Gal" => CoverField ≃ₐ[ℂ] CoverField

theorem place_map_mul (P : Place ℂ CoverField) (g h : Gal) :
    P.map (g * h) = (P.map h).map g := by
  rw [Place.map_map]; rfl

theorem ord_apply_eq (P : Place ℂ CoverField) (g : Gal) (x : CoverField) :
    P.ord (g x) = (P.map g.symm).ord x := by
  rw [Place.ord_map, AlgEquiv.symm_symm]

section

variable (S K : Subgroup Gal) (t : CoverField)

/-- The coset product `∏_{kS ∈ K/S} k(t)`. -/
noncomputable def cosetProd : CoverField :=
  ∏ᶠ q : K ⧸ S.subgroupOf K, ((q.out : K) : Gal) t

variable {S K t}

theorem cosetVal_mk (htS : ∀ s : S, (s : Gal) t = t) (k : K) :
    ((((k : K ⧸ S.subgroupOf K)).out : K) : Gal) t = (k : Gal) t := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (S.subgroupOf K) k
  rw [hh, Subgroup.coe_mul, AlgEquiv.mul_apply,
    htS ⟨_, Subgroup.mem_subgroupOf.mp h.2⟩]

theorem cosetProd_invariant [Finite K] (htS : ∀ s : S, (s : Gal) t = t) (g : K) :
    (g : Gal) (cosetProd S K t) = cosetProd S K t := by
  classical
  haveI := Fintype.ofFinite (K ⧸ S.subgroupOf K)
  simp only [cosetProd, finprod_eq_prod_of_fintype, map_prod]
  have h1 : ∀ q : K ⧸ S.subgroupOf K,
      (g : Gal) (((q.out : K) : Gal) t) = (((g • q).out : K) : Gal) t := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H k =>
      rw [cosetVal_mk htS, MulAction.Quotient.smul_mk, cosetVal_mk htS, smul_eq_mul,
        Subgroup.coe_mul, AlgEquiv.mul_apply]
  simp only [h1]
  exact Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun _ ↦ rfl)

theorem ord_cosetProd [Fintype (K ⧸ S.subgroupOf K)] (ht0 : t ≠ 0) (P : Place ℂ CoverField) :
    P.ord (cosetProd S K t) =
      ∑ q : K ⧸ S.subgroupOf K, P.ord (((q.out : K) : Gal) t) := by
  rw [cosetProd, finprod_eq_prod_of_fintype, Place.ord_prod]
  intro q _
  exact (map_ne_zero_iff _ (AlgEquiv.injective _)).mpr ht0

theorem card_quotient_eq_four [Finite K] (hSK : S ≤ K) (hS : Nat.card S = 6)
    (hK : Nat.card K = 24) : Nat.card (K ⧸ S.subgroupOf K) = 4 := by
  have h1 := Subgroup.index_mul_card (S.subgroupOf K)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSK).toEquiv, hS, hK] at h1
  rw [← Subgroup.index]
  omega

/-- **The quartic invariant.** -/
theorem exists_quartic [Finite S] [Finite K] (hSK : S ≤ K) (hS : Nat.card S = 6)
    (hK : Nat.card K = 24) (ht : Transcendental ℂ t) (hE : fixedField S = ℂ⟮t⟯)
    (P₀ : Place ℂ CoverField) (hP₀ : P₀.ord t < 0)
    (htriv : ∀ s : S, P₀.map (s : Gal) = P₀ → s = 1)
    (horbit : ∀ k : K, ∃ s : S, P₀.map (k : Gal) = P₀.map (s : Gal)) :
    ∃ p : ℂ[X], p.natDegree = 4 ∧ ∀ k : K, (k : Gal) (aeval t p) = aeval t p := by
  classical
  haveI := Fintype.ofFinite (K ⧸ S.subgroupOf K)
  have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have htS : ∀ s : S, (s : Gal) t = t := fun s ↦
    (mem_fixedField_iff S t).mp (hE ▸ mem_adjoin_simple_self ℂ t) s s.2
  -- the `S`-stabilizer of `P₀` is trivial
  have hstab : Nat.card {s : S // P₀.map (s : Gal) = P₀} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨1, Place.map_refl P₀⟩, fun x ↦ Subtype.ext ?_⟩
    exact htriv x.1 x.2
  obtain ⟨hord₀, hres₀⟩ := ord_eq_neg_card S ht hE P₀ hP₀
  rw [hstab] at hord₀
  -- poles of `t` form the `S`-orbit of `P₀`
  have hpoles : ∀ P : Place ℂ CoverField, P.ord t < 0 → ∃ s : S, P = P₀.map (s : Gal) := by
    intro P hP
    obtain ⟨-, hres⟩ := ord_eq_neg_card S ht hE P hP
    obtain ⟨s, hs⟩ := exists_conj_of_restrict_eq S (hres₀.trans hres.symm)
    exact ⟨s, hs⟩
  have hordS : ∀ s : S, (P₀.map (s : Gal)).ord t = P₀.ord t := by
    intro s
    rw [Place.ord_map, ← AlgEquiv.aut_inv, ← Subgroup.coe_inv, htS]
  -- each factor has a simple pole at `P₀`
  have hfac : ∀ k : K, P₀.ord ((k : Gal) t) = -1 := by
    intro k
    rw [ord_apply_eq, ← AlgEquiv.aut_inv, ← Subgroup.coe_inv]
    obtain ⟨s, hs⟩ := horbit k⁻¹
    rw [hs, hordS, hord₀]
    simp
  set φ := cosetProd S K t
  have hinv : ∀ k : K, (k : Gal) φ = φ := cosetProd_invariant htS
  have hmem : φ ∈ fixedField S :=
    (mem_fixedField_iff S φ).mpr fun s hs ↦ hinv ⟨s, hSK hs⟩
  have hpole : ∀ P : Place ℂ CoverField, P.ord φ < 0 → P.ord t < 0 := by
    intro P hP
    rw [ord_cosetProd ht0 P] at hP
    obtain ⟨q, -, hq⟩ : ∃ q ∈ (Finset.univ : Finset (K ⧸ S.subgroupOf K)),
        P.ord (((q.out : K) : Gal) t) < 0 := by
      by_contra hcon
      push_neg at hcon
      exact absurd (Finset.sum_nonneg hcon) (not_le.mpr hP)
    set k : K := q.out
    rw [ord_apply_eq] at hq
    obtain ⟨s, hs⟩ := hpoles _ hq
    have hP' : P = P₀.map (((k * ⟨s, hSK s.2⟩ : K)) : Gal) := by
      rw [Subgroup.coe_mul, place_map_mul, ← hs, Place.map_map_symm]
    obtain ⟨s', hs'⟩ := horbit (k * ⟨s, hSK s.2⟩)
    rw [hP', hs', hordS]
    exact hP₀
  obtain ⟨p, hp⟩ := exists_poly S ht hE φ hmem hpole
  refine ⟨p, ?_, fun k ↦ hp ▸ hinv k⟩
  have h1 := ord_aeval_infty S ht hE P₀ hres₀ p
  rw [hstab, ← hp] at h1
  rw [ord_cosetProd ht0 P₀] at h1
  simp only [hfac, Finset.sum_const, Finset.card_univ] at h1
  rw [← Nat.card_eq_fintype_card, card_quotient_eq_four hSK hS hK] at h1
  rw [nsmul_eq_mul] at h1
  push_cast at h1
  omega

end

end Paper60.Level37

#print axioms Paper60.Level37.cosetProd_invariant
#print axioms Paper60.Level37.exists_quartic
